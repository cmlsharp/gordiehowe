// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The MLX implementation of the device backend (gpu_backend.h). Every MLX
// type stays in this file. One mutex serializes the device: MLX's graph
// evaluation is not reentrant, and the provers' domains may commit from
// different threads of the fork-join pool.

#include "gpu/gpu_backend.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include <openssl/sha.h>

#include "gpu/field_metal.h"
#include "gpu/sha2_metal.h"
#include "mlx/mlx.h"

namespace proofs::gpu {
namespace {

namespace mx = mlx::core;
using Clock = std::chrono::steady_clock;

double ms_since(Clock::time_point t) {
  return std::chrono::duration<double, std::milli>(Clock::now() - t).count();
}

// Levels of at most this many nodes are hashed by the host: a dispatch
// costs about as much as a few hundred hardware SHA compressions.
constexpr size_t kHostLevel = 512;

std::mutex& device_mutex() {
  static std::mutex m;
  return m;
}

struct Counters {
  std::mutex m;
  Stats s;
};
Counters& counters() {
  static Counters c;
  return c;
}
void add_stats(uint64_t bytes_in, uint64_t bytes_hashed, double host_ms,
               double device_ms) {
  auto& c = counters();
  std::lock_guard<std::mutex> lock(c.m);
  ++c.s.calls;
  c.s.bytes_in += bytes_in;
  c.s.bytes_hashed += bytes_hashed;
  c.s.host_ms += host_ms;
  c.s.device_ms += device_ms;
}

struct HashKernels {
  mx::fast::CustomKernelFunction leaf, node;
  int words;  // 32-bit state words of one digest
};

struct FieldKernels {
  mx::fast::CustomKernelFunction gl_mul, bin_mul4, bin_mul8;
  mx::fast::CustomKernelFunction fill, gather, stage, stage4, twist, scatter;
};

struct Device {
  HashKernels sha256, sha384;
  FieldKernels field;
  Device() {
    const std::string fh = metal::field_header();
    field = {
        mx::fast::metal_kernel("gh_gl_mul", {"a", "b"}, {"out"},
                               metal::goldilocks_mul_source(), fh),
        mx::fast::metal_kernel("gh_bin_mul4", {"a", "b"}, {"out"},
                               metal::binary_mul_source(4), fh),
        mx::fast::metal_kernel("gh_bin_mul8", {"a", "b"}, {"out"},
                               metal::binary_mul_source(8), fh),
        mx::fast::metal_kernel("gh_gl_fill", {"a", "pts", "lastinv", "prm"},
                               {"out"}, metal::fill_source(), fh),
        mx::fast::metal_kernel("gh_gl_gather", {"a", "fill", "prm"}, {"out"},
                               metal::gather_source(), fh),
        mx::fast::metal_kernel("gh_gl_stage", {"a", "w", "prm"}, {"out"},
                               metal::stage_source(), fh),
        mx::fast::metal_kernel("gh_gl_stage4", {"a", "w", "prm"}, {"out"},
                               metal::stage4_source(), fh),
        mx::fast::metal_kernel("gh_gl_twist", {"a", "twist", "prm"}, {"out"},
                               metal::twist_source(), fh),
        mx::fast::metal_kernel("gh_gl_scatter", {"a", "prm"}, {"out"},
                               metal::scatter_source(), fh)};
    const std::string header = metal::sha2_header();
    sha256 = {mx::fast::metal_kernel("gh_sha256_leaf", {"tab", "pre", "prm"},
                                     {"out"}, metal::leaf_source(false),
                                     header),
              mx::fast::metal_kernel("gh_sha256_node", {"a", "b", "prm"},
                                     {"out"}, metal::node_source(false),
                                     header),
              8};
    sha384 = {mx::fast::metal_kernel("gh_sha384_leaf", {"tab", "pre", "prm"},
                                     {"out"}, metal::leaf_source(true),
                                     header),
              mx::fast::metal_kernel("gh_sha384_node", {"a", "b", "prm"},
                                     {"out"}, metal::node_source(true),
                                     header),
              12};
  }
  const HashKernels& hash(HashAlg alg) const {
    return alg == HashAlg::kSha256 ? sha256 : sha384;
  }
};
Device& device() {
  static Device d;
  return d;
}

mx::array run(const mx::fast::CustomKernelFunction& kernel,
              const std::vector<mx::array>& inputs, size_t n, int words) {
  const int grid = static_cast<int>(n);
  return kernel(inputs, {mx::Shape{grid, words}}, {mx::uint32},
                {grid, 1, 1}, {grid < 256 ? grid : 256, 1, 1}, {},
                std::nullopt, false, mx::Device::gpu)[0];
}

// One kernel over a flat grid of N threads, with one output of N * PER
// values of DTYPE.
mx::array run_flat(const mx::fast::CustomKernelFunction& kernel,
                   const std::vector<mx::array>& inputs, size_t threads,
                   size_t out_values, mx::Dtype dtype) {
  if (threads == 0 || threads > static_cast<size_t>(INT32_MAX) ||
      out_values > static_cast<size_t>(INT32_MAX))
    throw DeviceError("gpu: a kernel grid exceeds 2^31");
  const int grid = static_cast<int>(threads);
  return kernel(inputs, {mx::Shape{static_cast<int>(out_values)}}, {dtype},
                {grid, 1, 1}, {grid < 256 ? grid : 256, 1, 1}, {},
                std::nullopt, false, mx::Device::gpu)[0];
}

mx::array params(std::initializer_list<size_t> values) {
  std::vector<uint32_t> v;
  for (size_t x : values) {
    if (x > UINT32_MAX) throw DeviceError("gpu: a table dimension exceeds 32 bits");
    v.push_back(static_cast<uint32_t>(x));
  }
  return mx::array(v.data(), mx::Shape{static_cast<int>(v.size())}, mx::uint32);
}

inline uint32_t bswap32(uint32_t x) { return __builtin_bswap32(x); }

// State words to digest bytes, and back.
void words_to_bytes(const uint32_t* w, size_t nwords, uint8_t* out) {
  for (size_t i = 0; i < nwords; ++i) {
    const uint32_t x = bswap32(w[i]);
    std::memcpy(out + 4 * i, &x, 4);
  }
}
void bytes_to_words(const uint8_t* in, size_t nwords, uint32_t* w) {
  for (size_t i = 0; i < nwords; ++i) {
    uint32_t x;
    std::memcpy(&x, in + 4 * i, 4);
    w[i] = bswap32(x);
  }
}

void host_hash2(HashAlg alg, const uint8_t* l, const uint8_t* r, uint8_t* out) {
  const size_t k = digest_bytes(alg);
  uint8_t buf[1 + 2 * 48];
  buf[0] = 0x02;
  std::memcpy(buf + 1, l, k);
  std::memcpy(buf + 1 + k, r, k);
  if (alg == HashAlg::kSha256) {
    SHA256(buf, 1 + 2 * k, out);
  } else {
    SHA384(buf, 1 + 2 * k, out);
  }
}

// A new device array of N uint32 words, filled by FILL(uint32_t*).
template <class Fill>
mx::array make_words(size_t n, Fill fill) {
  if (n > static_cast<size_t>(INT32_MAX))
    throw DeviceError("gpu: a table exceeds 2^31 words");
  auto data = mx::allocator::malloc(n * sizeof(uint32_t));
  if (data.buffer().ptr() == nullptr)
    throw DeviceError("gpu: the device refused an allocation");
  fill(static_cast<uint32_t*>(data.buffer().raw_ptr()));
  return mx::array(std::move(data), mx::Shape{static_cast<int>(n)}, mx::uint32);
}

// A new device array of N values of T (uint64_t), filled by FILL(T*).
template <class T, class Fill>
mx::array make_array(size_t n, mx::Dtype dtype, Fill fill) {
  if (n == 0 || n > static_cast<size_t>(INT32_MAX))
    throw DeviceError("gpu: an array is empty or exceeds 2^31 values");
  auto data = mx::allocator::malloc(n * sizeof(T));
  if (data.buffer().ptr() == nullptr)
    throw DeviceError("gpu: the device refused an allocation");
  fill(static_cast<T*>(data.buffer().raw_ptr()));
  return mx::array(std::move(data), mx::Shape{static_cast<int>(n)}, dtype);
}

// ---- host Goldilocks arithmetic, for the transform tables ----
constexpr uint64_t kGlP = 0xffffffff00000001ull;
inline uint64_t gl_mul(uint64_t a, uint64_t b) {
  return static_cast<uint64_t>((static_cast<unsigned __int128>(a) * b) % kGlP);
}
inline uint64_t gl_pow(uint64_t b, uint64_t e) {
  uint64_t r = 1;
  for (; e; e >>= 1, b = gl_mul(b, b))
    if (e & 1) r = gl_mul(r, b);
  return r;
}
inline uint64_t gl_inv(uint64_t a) { return gl_pow(a, kGlP - 2); }
inline size_t bitrev(size_t x, unsigned bits) {
  size_t r = 0;
  for (unsigned i = 0; i < bits; ++i, x >>= 1) r = (r << 1) | (x & 1);
  return r;
}

// The device tables of one code (GoldilocksCode), built once.
struct CodeTables {
  mx::array pts, lastinv, w_inv, w_fwd, twist;
};
const CodeTables& code_tables(const GoldilocksCode& c) {
  using Key = std::tuple<size_t, size_t, unsigned, unsigned, uint64_t>;
  static std::map<Key, CodeTables> cache;
  const Key key{c.n, c.m, c.log_n, c.K, c.g};
  if (auto it = cache.find(key); it != cache.end()) return it->second;
  const size_t N = size_t{1} << c.log_n;
  uint64_t omega = c.g;
  for (unsigned s = c.log_n; s < c.K; ++s) omega = gl_mul(omega, omega);
  const uint64_t omega_inv = gl_inv(omega);
  std::vector<uint64_t> pow(N), ipow(N);
  pow[0] = ipow[0] = 1;
  for (size_t e = 1; e < N; ++e) {
    pow[e] = gl_mul(pow[e - 1], omega);
    ipow[e] = gl_mul(ipow[e - 1], omega_inv);
  }
  const size_t half = std::max<size_t>(1, N / 2);
  const size_t ncoset = (c.m + N - 1) / N;
  const size_t nk = ncoset > 1 ? ncoset - 1 : 0;
  const uint64_t ninv = gl_inv(N % kGlP);
  CodeTables t{
      make_array<uint64_t>(N, mx::uint64, [&](uint64_t* d) {
        for (size_t i = 0; i < N; ++i) d[i] = pow[bitrev(i, c.log_n)];
      }),
      make_array<uint64_t>(1, mx::uint64, [&](uint64_t* d) {
        d[0] = gl_inv(pow[bitrev(N - 1, c.log_n)]);
      }),
      make_array<uint64_t>(half, mx::uint64, [&](uint64_t* d) {
        for (size_t i = 0; i < half; ++i) d[i] = ipow[i];
      }),
      make_array<uint64_t>(half, mx::uint64, [&](uint64_t* d) {
        for (size_t i = 0; i < half; ++i) d[i] = pow[i];
      }),
      make_array<uint64_t>(std::max<size_t>(1, nk * N), mx::uint64,
                           [&](uint64_t* d) {
        d[0] = 0;
        for (size_t k = 1; k <= nk; ++k) {
          const uint64_t shift = gl_pow(c.g, bitrev(k * N, c.K));
          uint64_t ci = ninv;  // the inverse transform's 1 / N
          for (size_t i = 0; i < N; ++i) {
            d[(k - 1) * N + i] = ci;
            ci = gl_mul(ci, shift);
          }
        }
      })};
  mx::eval({t.pts, t.lastinv, t.w_inv, t.w_fwd, t.twist});
  return cache.emplace(key, std::move(t)).first->second;
}

// The LOG_N radix-2 stages of one transform over every lane of A, two per
// pass. mode 0: bit-reversed input to natural output, half-sizes ascending;
// mode 1: natural input to bit-reversed output, descending.
mx::array transform(const FieldKernels& k, mx::array a, const mx::array& w,
                    size_t lanes, unsigned log_n, unsigned mode) {
  const size_t N = size_t{1} << log_n;
  unsigned done = 0;
  while (done < log_n) {
    const unsigned left = log_n - done;
    if (left >= 2) {
      // Half-sizes q and 2q: q = 2^done ascending, 2^(left - 2) descending.
      const unsigned logq = mode == 0 ? done : left - 2;
      a = run_flat(k.stage4,
                   {a, w, params({log_n, logq, N >> (logq + 1), mode})},
                   lanes * (N / 4), lanes * N, mx::uint64);
      done += 2;
    } else {
      const unsigned logh = mode == 0 ? done : 0;
      a = run_flat(k.stage,
                   {a, w, params({log_n, logh, N >> (logh + 1), mode})},
                   lanes * (N / 2), lanes * N, mx::uint64);
      done += 1;
    }
  }
  return a;
}

// The inner levels above the leaf digests LEAVES ([n, words] state words on
// the device), into HEAP; the caller holds the device mutex. Returns the
// device time.
double tree_levels(HashAlg alg, const mx::array& leaves, size_t n,
                   uint8_t* heap) {
  const HashKernels& k = device().hash(alg);
  const size_t dig = digest_bytes(alg);
  std::memset(heap, 0, dig);
  struct Level {
    size_t lo, count;
    mx::array nodes;
  };
  std::vector<Level> levels;
  size_t top = 1;
  while (2 * top < n) top *= 2;
  // The deepest inner level [top, n): its children are the leaves
  // [2 top - n, n). Then [top / 2, top), whose children are that level
  // followed by the leaves [0, 2 top - n); every level above is whole.
  // A level is the device's while its lo exceeds kHostLevel, so the device
  // hashes the wide levels and the host the narrow top of the tree.
  size_t lo = top;
  std::optional<mx::array> below;
  for (; lo > kHostLevel; lo /= 2) {
    const size_t count = lo == top ? n - top : lo;
    mx::array nodes = lo == top
        ? run(k.node, {leaves, leaves, params({2 * top - n, 2 * count, 0})},
              count, k.words)
        : run(k.node,
              {*below, leaves,
               params({0, 2 * lo == top ? n - top : 2 * count, 0})},
              count, k.words);
    levels.push_back({lo, count, nodes});
    below = nodes;
  }
  const auto t0 = Clock::now();
  std::vector<mx::array> outs{leaves};
  for (const auto& l : levels) outs.push_back(l.nodes);
  mx::eval(outs);
  const double device_ms = ms_since(t0);
  words_to_bytes(leaves.data<uint32_t>(), n * k.words, heap + n * dig);
  for (const auto& l : levels)
    words_to_bytes(l.nodes.data<uint32_t>(), l.count * k.words,
                   heap + l.lo * dig);
  for (; lo >= 1; lo /= 2) {
    const size_t hi = std::min(2 * lo, n);
    for (size_t i = lo; i < hi; ++i)
      host_hash2(alg, heap + 2 * i * dig, heap + (2 * i + 1) * dig,
                 heap + i * dig);
  }
  return device_ms;
}

// ---- mode ----
std::atomic<int> g_mode{-1};  // -1: GH_GPU not read yet
thread_local bool t_cpu_only = false;

// Runs FN with the device held. A failure turns the device off for the rest
// of the process, on every thread, before it reaches the caller: the retry
// that follows runs on the CPU, and no later proof trusts a device that has
// failed once.
template <class Fn>
auto guarded(Fn fn) {
  try {
    std::lock_guard<std::mutex> lock(device_mutex());
    return fn();
  } catch (const std::exception& e) {
    g_mode.store(static_cast<int>(Mode::kOff), std::memory_order_release);
    std::fprintf(stderr, "gpu: device failure, continuing on the CPU: %s\n",
                 e.what());
    if (dynamic_cast<const DeviceError*>(&e) != nullptr) throw;
    throw DeviceError(std::string("gpu: ") + e.what());
  }
}

Mode env_mode() {
  const char* e = std::getenv("GH_GPU");
  if (e == nullptr) return Mode::kOff;
  const std::string v(e);
  if (v == "1" || v == "on" || v == "auto") return Mode::kAuto;
  if (v == "force") return Mode::kForce;
  return Mode::kOff;
}

// One leaf and one tree through each hash, against OpenSSL: a device whose
// kernels do not compile or whose output differs is not used.
bool self_test() {
  try {
    for (HashAlg alg : {HashAlg::kSha256, HashAlg::kSha384}) {
      const size_t dig = digest_bytes(alg);
      constexpr size_t n = 5, nrow = 3, L = 4;
      std::vector<uint32_t> tab(n * nrow * L);
      for (size_t i = 0; i < tab.size(); ++i)
        tab[i] = static_cast<uint32_t>(0x9e3779b9u * (i + 1));
      std::vector<uint8_t> prefix(n * 3);
      for (size_t i = 0; i < prefix.size(); ++i)
        prefix[i] = static_cast<uint8_t>(i % 3 == 0 ? 0x01 : 7 * i);
      std::vector<uint8_t> heap(2 * n * dig), want(2 * n * dig, 0);
      const TableView view{tab.data(), nrow, n, L, n * L, L};
      commit_columns(alg, view, prefix.data(), 3, 3, heap.data());
      for (size_t j = 0; j < n; ++j) {
        std::vector<uint8_t> msg(prefix.begin() + 3 * j,
                                 prefix.begin() + 3 * j + 3);
        for (size_t i = 0; i < nrow; ++i) {
          const auto* p =
              reinterpret_cast<const uint8_t*>(&tab[(i * n + j) * L]);
          msg.insert(msg.end(), p, p + 4 * L);
        }
        if (alg == HashAlg::kSha256)
          SHA256(msg.data(), msg.size(), &want[(n + j) * dig]);
        else
          SHA384(msg.data(), msg.size(), &want[(n + j) * dig]);
      }
      for (size_t i = n; i-- > 1;)
        host_hash2(alg, &want[2 * i * dig], &want[(2 * i + 1) * dig],
                   &want[i * dig]);
      if (heap != want) {
        std::fputs("gpu: a hash kernel's output differs from OpenSSL's\n",
                   stderr);
        return false;
      }
    }
    return true;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "%s\n", e.what());
    return false;
  }
}

}  // namespace

bool compiled() { return true; }

Mode mode() {
  if (t_cpu_only) return Mode::kOff;
  int m = g_mode.load(std::memory_order_acquire);
  if (m < 0) {
    static std::once_flag once;
    std::call_once(once, [] {
      if (g_mode.load() >= 0) return;
      Mode want = env_mode();
      if (want != Mode::kOff) {
        if (!self_test()) {
          std::fputs("gpu: the device failed its self-test; using the CPU\n",
                     stderr);
          want = Mode::kOff;
        }
      }
      g_mode.store(static_cast<int>(want), std::memory_order_release);
    });
    m = g_mode.load(std::memory_order_acquire);
  }
  return static_cast<Mode>(m);
}

void set_mode(Mode m) {
  if (m != Mode::kOff && !self_test())
    throw DeviceError("gpu: the device failed its self-test");
  g_mode.store(static_cast<int>(m), std::memory_order_release);
}

std::string description() {
  try {
    const auto info = mx::device_info(mx::Device::gpu);
    std::string name = "unknown";
    if (auto it = info.find("device_name"); it != info.end())
      if (auto* s = std::get_if<std::string>(&it->second)) name = *s;
    return name + ", MLX " + mx::version();
  } catch (const std::exception&) {
    return "MLX (device information unavailable)";
  }
}

ScopedCpuOnly::ScopedCpuOnly() : previous_(t_cpu_only) { t_cpu_only = true; }
ScopedCpuOnly::~ScopedCpuOnly() { t_cpu_only = previous_; }

Stats stats() {
  auto& c = counters();
  std::lock_guard<std::mutex> lock(c.m);
  return c.s;
}
void reset_stats() {
  auto& c = counters();
  std::lock_guard<std::mutex> lock(c.m);
  c.s = Stats{};
}

void extend_rows(const GoldilocksCode& c, uint64_t* rows, size_t nrows,
                 size_t row_stride) {
  guarded([&] {
    const auto t0 = Clock::now();
    const FieldKernels& k = device().field;
    const size_t N = size_t{1} << c.log_n, comps = c.comps;
    if (nrows == 0 || c.log_n > 30 || c.K > 32 || c.log_n > c.K ||
        !(c.n == N || c.n + 1 == N) || c.m < c.n || c.n == 0 ||
        (comps != 1 && comps != 2 && comps != 4) ||
        c.m > (uint64_t{1} << c.K))
      throw DeviceError("gpu: a malformed Goldilocks code");
    if (c.m == c.n) return 0;
    const CodeTables& t = code_tables(c);
    const size_t lanes = nrows * comps;
    const size_t ncoset = (c.m + N - 1) / N;
    const size_t nk = ncoset > 1 ? ncoset - 1 : 0;
    const size_t ext = c.m > N ? c.m - N : 0;  // positions [N, m)
    if (lanes * std::max<size_t>(1, nk) * N > UINT32_MAX)
      throw DeviceError("gpu: a row batch exceeds 2^32 residues");
    mx::array in = make_array<uint64_t>(
        nrows * c.n * comps, mx::uint64, [&](uint64_t* d) {
          for (size_t r = 0; r < nrows; ++r)
            std::memcpy(d + r * c.n * comps, rows + r * row_stride * comps,
                        c.n * comps * sizeof(uint64_t));
        });
    const bool has_fill = c.n < N;
    mx::array fill = has_fill
        ? run_flat(k.fill, {in, t.pts, t.lastinv, params({c.n, comps})},
                   lanes, lanes, mx::uint64)
        : t.lastinv;
    std::vector<mx::array> outs;
    if (has_fill) outs.push_back(fill);
    std::optional<mx::array> extension;
    if (nk > 0) {
      mx::array a = run_flat(k.gather, {in, fill, params({c.n, N, comps})},
                             lanes * N, lanes * N, mx::uint64);
      a = transform(k, a, t.w_inv, lanes, c.log_n, 0);
      a = run_flat(k.twist, {a, t.twist, params({c.log_n, nk})},
                   lanes * nk * N, lanes * nk * N, mx::uint64);
      a = transform(k, a, t.w_fwd, lanes * nk, c.log_n, 1);
      extension = run_flat(k.scatter, {a, params({c.log_n, nk, comps, ext})},
                           nrows * ext * comps, nrows * ext * comps,
                           mx::uint64);
      outs.push_back(*extension);
    }
    const auto t1 = Clock::now();
    mx::eval(outs);
    const double device_ms = ms_since(t1);
    if (has_fill) {
      const uint64_t* f = fill.data<uint64_t>();
      for (size_t r = 0; r < nrows; ++r)
        std::memcpy(rows + (r * row_stride + N - 1) * comps, f + r * comps,
                    comps * sizeof(uint64_t));
    }
    if (extension) {
      const uint64_t* e = extension->data<uint64_t>();
      for (size_t r = 0; r < nrows; ++r)
        std::memcpy(rows + (r * row_stride + N) * comps, e + r * ext * comps,
                    ext * comps * sizeof(uint64_t));
    }
    add_stats(nrows * c.n * comps * 8, 0, ms_since(t0) - device_ms, device_ms);
    return 0;
  });
}

void goldilocks_mul(const uint64_t* a, const uint64_t* b, size_t n,
                    uint64_t* out) {
  guarded([&] {
    const auto copy = [&](const uint64_t* src) {
      return make_array<uint64_t>(n, mx::uint64, [&](uint64_t* d) {
        std::memcpy(d, src, n * sizeof(uint64_t));
      });
    };
    mx::array r = run_flat(device().field.gl_mul, {copy(a), copy(b)}, n, n,
                           mx::uint64);
    const auto t0 = Clock::now();
    mx::eval(r);
    add_stats(16 * n, 0, 0, ms_since(t0));
    std::memcpy(out, r.data<uint64_t>(), n * sizeof(uint64_t));
    return 0;
  });
}

void binary_mul(size_t limbs, const uint32_t* a, const uint32_t* b, size_t n,
                uint32_t* out) {
  guarded([&] {
    if (limbs != 4 && limbs != 8)
      throw DeviceError("gpu: binary_mul takes 4 or 8 limbs");
    const auto copy = [&](const uint32_t* src) {
      return make_words(n * limbs, [&](uint32_t* d) {
        std::memcpy(d, src, n * limbs * sizeof(uint32_t));
      });
    };
    const FieldKernels& k = device().field;
    mx::array r = run_flat(limbs == 4 ? k.bin_mul4 : k.bin_mul8,
                           {copy(a), copy(b)}, n, n * limbs, mx::uint32);
    const auto t0 = Clock::now();
    mx::eval(r);
    add_stats(8 * limbs * n, 0, 0, ms_since(t0));
    std::memcpy(out, r.data<uint32_t>(), n * limbs * sizeof(uint32_t));
    return 0;
  });
}

Crossover crossover(bool threaded) {
  // Overridden by GH_GPU_MIN_BYTES and GH_GPU_MIN_LEAVES, for the sweeps.
  static const size_t env_bytes = [] {
    const char* e = std::getenv("GH_GPU_MIN_BYTES");
    return e ? std::strtoull(e, nullptr, 10) : 0ull;
  }();
  static const size_t env_leaves = [] {
    const char* e = std::getenv("GH_GPU_MIN_LEAVES");
    return e ? std::strtoull(e, nullptr, 10) : 0ull;
  }();
  Crossover c = threaded
      ? Crossover{size_t{8} << 20, size_t{1} << 16, size_t{1} << 21}
      : Crossover{size_t{1} << 20, size_t{1} << 13, size_t{1} << 18};
  if (env_bytes) c.commit_bytes = env_bytes;
  if (env_leaves) c.tree_leaves = env_leaves;
  return c;
}

void commit_columns(HashAlg alg, const TableView& t, const uint8_t* prefix,
                    size_t prefix_len, size_t prefix_stride, uint8_t* heap) {
  guarded([&] {
    const auto t0 = Clock::now();
    const HashKernels& k = device().hash(alg);
    const size_t n = t.ncol, L = t.elt_words;
    if (n == 0 || t.nrow == 0 || L == 0)
      throw DeviceError("gpu: an empty table");
    const size_t words = t.nrow * n * L;
    // The device's copy keeps the caller's orientation: rows of a
    // row-major region are gathered into consecutive rows.
    const bool column_major = t.row_stride == L;
    mx::array tab = make_words(words, [&](uint32_t* dst) {
      if (column_major && t.col_stride == t.nrow * L) {
        std::memcpy(dst, t.words, words * sizeof(uint32_t));
      } else if (column_major) {
        for (size_t j = 0; j < n; ++j)
          std::memcpy(dst + j * t.nrow * L, t.words + j * t.col_stride,
                      t.nrow * L * sizeof(uint32_t));
      } else if (t.col_stride == L) {
        for (size_t i = 0; i < t.nrow; ++i)
          std::memcpy(dst + i * n * L, t.words + i * t.row_stride,
                      n * L * sizeof(uint32_t));
      } else {
        throw DeviceError("gpu: an unsupported table layout");
      }
    });
    const size_t rs = column_major ? L : n * L;
    const size_t cs = column_major ? t.nrow * L : L;
    const size_t pw = std::max<size_t>(1, (prefix_len + 3) / 4);
    mx::array pre = make_words(n * pw, [&](uint32_t* dst) {
      std::vector<uint8_t> padded(4 * pw, 0);
      for (size_t j = 0; j < n; ++j) {
        if (prefix_len)
          std::memcpy(padded.data(), prefix + j * prefix_stride, prefix_len);
        bytes_to_words(padded.data(), pw, dst + j * pw);
      }
    });
    const size_t data_bytes = t.nrow * L * 4;
    mx::array leaves =
        run(k.leaf,
            {tab, pre,
             params({t.nrow, L, rs, cs, prefix_len, pw, data_bytes})},
            n, k.words);
    const double device_ms = tree_levels(alg, leaves, n, heap);
    add_stats(words * 4, n * (prefix_len + data_bytes),
              ms_since(t0) - device_ms, device_ms);
    return 0;
  });
}

void merkle_tree(HashAlg alg, uint8_t* heap, size_t n) {
  guarded([&] {
    const auto t0 = Clock::now();
    const HashKernels& k = device().hash(alg);
    const size_t dig = digest_bytes(alg);
    if (n == 0) throw DeviceError("gpu: an empty tree");
    mx::array leaves = make_words(n * k.words, [&](uint32_t* dst) {
      bytes_to_words(heap + n * dig, n * k.words, dst);
    });
    const double device_ms = tree_levels(alg, leaves, n, heap);
    add_stats(n * dig, 0, ms_since(t0) - device_ms, device_ms);
    return 0;
  });
}

void hash_messages(HashAlg alg, const uint8_t* msgs, size_t msg_len,
                   size_t msg_stride, size_t n, uint8_t* digests) {
  guarded([&] {
    const auto t0 = Clock::now();
    const HashKernels& k = device().hash(alg);
    if (n == 0 || msg_len == 0 || msg_stride % 4 != 0 || msg_stride < msg_len)
      throw DeviceError("gpu: a malformed message batch");
    const size_t L = msg_stride / 4;
    mx::array tab = make_words(n * L, [&](uint32_t* dst) {
      std::memcpy(dst, msgs, n * msg_stride);
    });
    mx::array pre = make_words(n, [&](uint32_t* dst) {
      std::memset(dst, 0, n * sizeof(uint32_t));
    });
    mx::array out =
        run(k.leaf, {tab, pre, params({1, L, L, L, 0, 1, msg_len})}, n,
            k.words);
    const auto t1 = Clock::now();
    mx::eval(out);
    const double device_ms = ms_since(t1);
    words_to_bytes(out.data<uint32_t>(), n * k.words, digests);
    add_stats(n * msg_stride, n * msg_len, ms_since(t0) - device_ms,
              device_ms);
    return 0;
  });
}

}  // namespace proofs::gpu
