// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The MLX implementation of the device backend (gpu_backend.h): the
// pipelines (pipelines.h) over an executor that builds MLX's lazy graph of
// custom kernels. Built against MLX's Metal backend it compiles the kernels
// (kernel_source.h) as Metal Shading Language; with GORDIEHOWE_MLX_CUDA
// defined, against MLX's CUDA backend, as CUDA C++ (not yet run on a CUDA
// device; see docs/gpu-prover.md). Every MLX type stays in this file. One
// mutex serializes the device: MLX's graph evaluation is not reentrant, and
// the provers' domains may commit from different threads of the fork-join
// pool.

#include "gpu/gpu_backend.h"
#include "gpu/gpu_sumcheck.h"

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
#include <utility>
#include <vector>

#include "gpu/kernel_source.h"
#include "gpu/pipelines.h"
#include "mlx/mlx.h"

namespace proofs::gpu {
namespace {

namespace mx = mlx::core;
using Clock = std::chrono::steady_clock;
using kernels::Dialect;
using kernels::Ty;

#if defined(GORDIEHOWE_MLX_CUDA)
constexpr Dialect kDialect = Dialect::kCuda;
#else
constexpr Dialect kDialect = Dialect::kMetal;
#endif

double ms_since(Clock::time_point t) {
  return std::chrono::duration<double, std::milli>(Clock::now() - t).count();
}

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

// The executor of the pipelines: kernels compiled once per process, arrays
// in the device's (unified) memory.
class MlxExec {
 public:
  using Arr = mx::array;

  MlxExec() : specs_(kernels::kernel_specs()) {
    const std::string pre = kernels::prelude(kDialect);
    const std::string sha = pre + kernels::sha2_header();
    const std::string field = pre + kernels::field_header();
    for (const auto& s : specs_) {
      std::vector<std::string> in;
      for (const auto& p : s.inputs) in.push_back(p.name);
      if (kernels::has_limit(kDialect)) in.push_back("lim");
      const std::string body = kernels::body_for(kDialect, s.body);
      const std::string& header = s.field ? field : sha;
#if defined(GORDIEHOWE_MLX_CUDA)
      fns_.push_back(mx::fast::cuda_kernel(s.name, in, {"out"}, body, header));
#else
      fns_.push_back(mx::fast::metal_kernel(s.name, in, {"out"}, body, header));
#endif
    }
  }

  template <class Fill>
  Arr alloc32(size_t n, Fill fill) {
    return alloc<uint32_t>(n, mx::uint32, fill);
  }
  template <class Fill>
  Arr alloc64(size_t n, Fill fill) {
    return alloc<uint64_t>(n, mx::uint64, fill);
  }

  // The caller's words. A table of 16 MiB or more is mapped where it lies
  // (MLX maps page-aligned host memory without a copy, and copies anything
  // else): in a prover the alternative is a fresh device buffer of the same
  // size, whose first touch and copy cost more than the mapping (113 to
  // 141 ms against 70 to 76 ms for the two-wallet aggregate's 512 MiB
  // table). A smaller table is copied, as MLX's cached buffers are then
  // warm. GH_GPU_WRAP=0 always copies and GH_GPU_WRAP=1 always maps, for
  // the measurement.
  Arr wrap32(const uint32_t* p, size_t n) {
    static const int mode = [] {
      const char* e = std::getenv("GH_GPU_WRAP");
      return e == nullptr ? -1 : (e[0] == '1' ? 1 : 0);
    }();
    if (n == 0 || n > static_cast<size_t>(INT32_MAX))
      throw DeviceError("gpu: an array is empty or exceeds 2^31 values");
    const bool map = mode < 0 ? n * sizeof(uint32_t) >= (size_t{16} << 20)
                              : mode == 1;
    if (!map)
      return alloc32(n, [&](uint32_t* d) {
        std::memcpy(d, p, n * sizeof(uint32_t));
      });
    return mx::array(const_cast<void*>(static_cast<const void*>(p)),
                     mx::Shape{static_cast<int>(n)}, mx::uint32, [](void*) {});
  }

  Arr run(kernels::Kernel k, std::vector<Arr> inputs, size_t threads,
          size_t out_values) {
    if (threads == 0 || threads > static_cast<size_t>(INT32_MAX) ||
        out_values > static_cast<size_t>(INT32_MAX))
      throw DeviceError("gpu: a kernel grid is empty or exceeds 2^31");
    if (kernels::has_limit(kDialect))
      inputs.push_back(alloc32(1, [&](uint32_t* d) {
        *d = static_cast<uint32_t>(threads);
      }));
    const int grid = static_cast<int>(threads);
    return fns_[k](inputs, {mx::Shape{static_cast<int>(out_values)}},
                   {specs_[k].output == Ty::kU32 ? mx::uint32 : mx::uint64},
                   {grid, 1, 1}, {grid < 256 ? grid : 256, 1, 1}, {},
                   std::nullopt, false, mx::Device::gpu)[0];
  }

  double eval(std::vector<Arr>& arrays) {
    const auto t0 = Clock::now();
    mx::eval(arrays);
    return ms_since(t0);
  }
  const uint32_t* data32(const Arr& a) { return a.data<uint32_t>(); }
  const uint64_t* data64(const Arr& a) { return a.data<uint64_t>(); }
  std::map<pipelines::TableKey, std::vector<Arr>>& tables() { return tables_; }

 private:
  template <class T, class Fill>
  Arr alloc(size_t n, mx::Dtype dtype, Fill fill) {
    if (n == 0 || n > static_cast<size_t>(INT32_MAX))
      throw DeviceError("gpu: an array is empty or exceeds 2^31 values");
    auto data = mx::allocator::malloc(n * sizeof(T));
    if (data.buffer().ptr() == nullptr)
      throw DeviceError("gpu: the device refused an allocation");
    fill(static_cast<T*>(data.buffer().raw_ptr()));
    return mx::array(std::move(data), mx::Shape{static_cast<int>(n)}, dtype);
  }

  std::vector<kernels::KernelSpec> specs_;
  std::vector<mx::fast::CustomKernelFunction> fns_;
  std::map<pipelines::TableKey, std::vector<Arr>> tables_;
};

MlxExec& exec() {
  static MlxExec x;
  return x;
}

// ---- mode ----
std::atomic<int> g_mode{-1};  // -1: GH_GPU not read yet
thread_local bool t_cpu_only = false;

// Runs the pipeline FN(executor) with the device held and adds its work to
// the counters. A failure turns the device off for the rest of the process,
// on every thread, before it reaches the caller: the retry that follows
// runs on the CPU, and no later proof trusts a device that has failed once.
// A test seam: with GH_GPU_FAIL_AFTER=n in the environment, the n-th device
// call after the self-test fails as a device would, so that the provers'
// restart on the CPU can be exercised (check_device_backend.py).
thread_local bool t_self_test = false;
void maybe_injected_failure() {
  static const long fail_after = [] {
    const char* e = std::getenv("GH_GPU_FAIL_AFTER");
    return e ? std::strtol(e, nullptr, 10) : 0L;
  }();
  static std::atomic<long> calls{0};
  if (fail_after > 0 && !t_self_test && ++calls == fail_after)
    throw DeviceError("gpu: injected failure (GH_GPU_FAIL_AFTER)");
}

template <class Fn>
void guarded(Fn fn) {
  try {
    std::lock_guard<std::mutex> lock(device_mutex());
    maybe_injected_failure();
    const auto t0 = Clock::now();
    const pipelines::Work w = fn(exec());
    const double total = ms_since(t0);
    auto& c = counters();
    std::lock_guard<std::mutex> stats_lock(c.m);
    ++c.s.calls;
    c.s.bytes_in += w.bytes_in;
    c.s.bytes_hashed += w.bytes_hashed;
    c.s.device_ms += w.device_ms;
    c.s.host_ms += total - w.device_ms;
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

// One commitment through each hash and one row extension, against the host:
// a device whose kernels do not compile or whose output differs is not
// used.
bool self_test() {
  t_self_test = true;
  struct Reset {
    ~Reset() { t_self_test = false; }
  } reset;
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
          ::SHA256(msg.data(), msg.size(), &want[(n + j) * dig]);
        else
          ::SHA384(msg.data(), msg.size(), &want[(n + j) * dig]);
      }
      for (size_t i = n; i-- > 1;)
        pipelines::host_hash2(alg, &want[2 * i * dig],
                              &want[(2 * i + 1) * dig], &want[i * dig]);
      if (heap != want) {
        std::fputs("gpu: a hash kernel's output differs from OpenSSL's\n",
                   stderr);
        return false;
      }
    }
    // (2^64 - 2^32)^2 = 1 mod p: a product with every carry.
    const uint64_t a = pipelines::kGlP - 1;
    uint64_t r = 0;
    goldilocks_mul(&a, &a, 1, &r);
    if (r != 1) {
      std::fputs("gpu: the Goldilocks kernel's product is wrong\n", stderr);
      return false;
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
      if (want != Mode::kOff && !self_test()) {
        std::fputs("gpu: the device failed its self-test; using the CPU\n",
                   stderr);
        want = Mode::kOff;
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
  const std::string backend =
      kDialect == Dialect::kCuda ? "CUDA" : "Metal";
  try {
    const auto& info = mx::device_info(mx::Device::gpu);
    std::string name = "unknown";
    if (auto it = info.find("device_name"); it != info.end())
      if (auto* s = std::get_if<std::string>(&it->second)) name = *s;
    return name + ", MLX " + mx::version() + " (" + backend + ")";
  } catch (const std::exception&) {
    return "MLX (" + backend + "; device information unavailable)";
  }
}

bool binary_arithmetic_pays() { return kDialect == Dialect::kCuda; }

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

Crossover crossover(bool threaded) {
  // Overridden by GH_GPU_MIN_BYTES, GH_GPU_MIN_LEAVES and
  // GH_GPU_MIN_RESIDUES, for the sweeps.
  static const auto env = [](const char* name) -> size_t {
    const char* e = std::getenv(name);
    return e ? std::strtoull(e, nullptr, 10) : 0ull;
  };
  static const size_t env_bytes = env("GH_GPU_MIN_BYTES");
  static const size_t env_leaves = env("GH_GPU_MIN_LEAVES");
  static const size_t env_residues = env("GH_GPU_MIN_RESIDUES");
  // Measured on an M2 Pro (docs/gpu-prover.md). On one thread the device
  // hashes past about 2 MB faster than the CPU, and extends Goldilocks rows
  // faster at every size in a warm loop; inside a prover a batch of 2^18
  // residues took between 2 and 7.5 ms from process to process against the
  // CPU's 4 ms, so the extension's crossover is a size above that. On the fork-join pool the eight
  // performance cores hash as fast as the device does, and a dispatch from
  // a pool thread was slower at every size measured, so hashing stays on
  // the CPU there; only large row extensions still pay. The CUDA values are
  // the single-thread ones scaled, and are not measured.
  const size_t never = SIZE_MAX / 2;
  Crossover c;
  if (!threaded) {
    c = Crossover{size_t{4} << 20, size_t{1} << 14, size_t{1} << 19,
                  size_t{1} << 16};
  } else if (kDialect == Dialect::kCuda) {
    c = Crossover{size_t{16} << 20, size_t{1} << 16, size_t{1} << 21,
                  size_t{1} << 20};
  } else {
    c = Crossover{never, never, size_t{1} << 21, size_t{1} << 20};
  }
  if (env_bytes) c.commit_bytes = env_bytes;
  if (env_leaves) c.tree_leaves = env_leaves;
  if (env_residues) c.extend_residues = env_residues;
  return c;
}

void commit_columns(HashAlg alg, const TableView& t, const uint8_t* prefix,
                    size_t prefix_len, size_t prefix_stride, uint8_t* heap) {
  guarded([&](MlxExec& x) {
    return pipelines::commit_columns(x, alg, t, prefix, prefix_len,
                                     prefix_stride, heap);
  });
}
void merkle_tree(HashAlg alg, uint8_t* heap, size_t n) {
  guarded([&](MlxExec& x) { return pipelines::merkle_tree(x, alg, heap, n); });
}
void hash_messages(HashAlg alg, const uint8_t* msgs, size_t msg_len,
                   size_t msg_stride, size_t n, uint8_t* digests) {
  guarded([&](MlxExec& x) {
    return pipelines::hash_messages(x, alg, msgs, msg_len, msg_stride, n,
                                    digests);
  });
}
void commit_messages(HashAlg alg, const uint8_t* msgs, size_t msg_len,
                     size_t msg_stride, size_t n, uint8_t* heap) {
  guarded([&](MlxExec& x) {
    return pipelines::commit_messages(x, alg, msgs, msg_len, msg_stride, n,
                                      heap);
  });
}
void extend_rows(const GoldilocksCode& c, uint64_t* rows, size_t nrows,
                 size_t row_stride) {
  guarded([&](MlxExec& x) {
    return pipelines::extend_rows(x, c, rows, nrows, row_stride);
  });
}
void goldilocks_mul(const uint64_t* a, const uint64_t* b, size_t n,
                    uint64_t* out, size_t reps) {
  guarded([&](MlxExec& x) {
    return pipelines::goldilocks_mul(x, a, b, n, out, reps);
  });
}
void binary_mul(size_t limbs, const uint32_t* a, const uint32_t* b, size_t n,
                uint32_t* out, size_t reps) {
  guarded([&](MlxExec& x) {
    return pipelines::binary_mul(x, limbs, a, b, n, out, reps);
  });
}
void binary_coset_fft(const BinaryCode& c, const uint32_t* coeffs,
                      size_t coeff_stride, size_t nrows, uint32_t* out,
                      size_t out_stride) {
  guarded([&](MlxExec& x) {
    return pipelines::binary_coset_fft(x, c, coeffs, coeff_stride, nrows, out,
                                       out_stride);
  });
}

// ---- gpu_sumcheck.h ----
struct Gl2Sumcheck::State {
  mx::array a, b;
};

Gl2Sumcheck::Gl2Sumcheck(const uint64_t* a, const uint64_t* b, size_t n)
    : n_(n) {
  if (n < 2 || (n & (n - 1)) != 0)
    throw DeviceError("gpu: a sumcheck table of a power-of-two size");
  guarded([&](MlxExec& x) {
    const auto copy = [&](const uint64_t* src) {
      return x.alloc64(2 * n, [&](uint64_t* d) {
        std::memcpy(d, src, 2 * n * sizeof(uint64_t));
      });
    };
    state_.reset(new State{copy(a), copy(b)});
    pipelines::Work w;
    w.bytes_in = 32 * n;
    return w;
  });
}
Gl2Sumcheck::~Gl2Sumcheck() {
  // MLX releases its arrays under the device's lock.
  std::lock_guard<std::mutex> lock(device_mutex());
  state_.reset();
}
void Gl2Sumcheck::round(uint64_t sums[4]) {
  guarded([&](MlxExec& x) {
    pipelines::Work w;
    w.device_ms = pipelines::gl2_round(x, state_->a, state_->b, n_, sums);
    return w;
  });
}
void Gl2Sumcheck::fold(const uint64_t r[2]) {
  guarded([&](MlxExec& x) {
    state_->a = pipelines::gl2_fold(x, state_->a, r, n_);
    state_->b = pipelines::gl2_fold(x, state_->b, r, n_);
    n_ /= 2;
    return pipelines::Work{};
  });
}
void Gl2Sumcheck::read(uint64_t* a, uint64_t* b) {
  guarded([&](MlxExec& x) {
    std::vector<mx::array> outs{state_->a, state_->b};
    pipelines::Work w;
    w.device_ms = x.eval(outs);
    std::memcpy(a, x.data64(state_->a), 2 * n_ * sizeof(uint64_t));
    std::memcpy(b, x.data64(state_->b), 2 * n_ * sizeof(uint64_t));
    return w;
  });
}

}  // namespace proofs::gpu
