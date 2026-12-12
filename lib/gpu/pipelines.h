// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The device backend's pipelines (gpu_backend.h): each entry point as a
// sequence of kernels (kernel_source.h) over an executor X. The MLX
// executor (gpu_backend_mlx.cc) builds a lazy graph on the device; the host
// executor (kernel_host_test.cc) runs each kernel's C++ rendering at once,
// one call per device thread, so the same pipelines are tested without a
// device.
//
// An executor provides:
//   X::Arr                               a handle to an array of u32 or u64
//   Arr alloc32(n, fill), alloc64(n, fill)   a new array, FILL(T*) writes it
//   Arr wrap32(p, n)                     the caller's N words at P, without
//                                        a copy where the device can map
//                                        them; P outlives the array's use
//   Arr run(kernel, inputs, threads, out_values)
//                                        the kernel over a flat grid of
//                                        THREADS, its output OUT_VALUES long
//   double eval(arrays)                  completes them; wall milliseconds
//   const uint32_t* data32(arr), const uint64_t* data64(arr)   after eval
//   std::map<TableKey, std::vector<Arr>>& tables()   cached public tables

#ifndef PRIVACY_PROOFS_ZK_LIB_GPU_PIPELINES_H_
#define PRIVACY_PROOFS_ZK_LIB_GPU_PIPELINES_H_

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <initializer_list>
#include <map>
#include <optional>
#include <tuple>
#include <vector>

#include <openssl/sha.h>

#include "gpu/gpu_backend.h"
#include "gpu/kernel_source.h"

namespace proofs::gpu::pipelines {

using kernels::Kernel;
using TableKey = std::tuple<int, size_t, size_t, unsigned, unsigned, uint64_t>;

// Levels of at most this many nodes are hashed by the host: a dispatch
// costs about as much as a few hundred hardware SHA compressions.
inline constexpr size_t kHostLevel = 512;

// What a pipeline did, for the backend's counters.
struct Work {
  uint64_t bytes_in = 0, bytes_hashed = 0;
  double device_ms = 0;
};

template <class X>
typename X::Arr params(X& x, std::initializer_list<size_t> values) {
  for (size_t v : values)
    if (v > UINT32_MAX)
      throw DeviceError("gpu: a table dimension exceeds 32 bits");
  return x.alloc32(values.size(), [&](uint32_t* d) {
    for (size_t v : values) *d++ = static_cast<uint32_t>(v);
  });
}

inline uint32_t bswap32(uint32_t v) { return __builtin_bswap32(v); }
// State words to digest bytes, and back.
inline void words_to_bytes(const uint32_t* w, size_t nwords, uint8_t* out) {
  for (size_t i = 0; i < nwords; ++i) {
    const uint32_t v = bswap32(w[i]);
    std::memcpy(out + 4 * i, &v, 4);
  }
}
inline void bytes_to_words(const uint8_t* in, size_t nwords, uint32_t* w) {
  for (size_t i = 0; i < nwords; ++i) {
    uint32_t v;
    std::memcpy(&v, in + 4 * i, 4);
    w[i] = bswap32(v);
  }
}

inline void host_hash2(HashAlg alg, const uint8_t* l, const uint8_t* r,
                       uint8_t* out) {
  const size_t k = digest_bytes(alg);
  uint8_t buf[1 + 2 * 48];
  buf[0] = 0x02;
  std::memcpy(buf + 1, l, k);
  std::memcpy(buf + 1 + k, r, k);
  if (alg == HashAlg::kSha256) {
    ::SHA256(buf, 1 + 2 * k, out);
  } else {
    ::SHA384(buf, 1 + 2 * k, out);
  }
}

struct HashKernels {
  Kernel leaf, node;
  size_t words;  // 32-bit state words of one digest
};
inline HashKernels hash_kernels(HashAlg alg) {
  return alg == HashAlg::kSha256
             ? HashKernels{kernels::kSha256Leaf, kernels::kSha256Node, 8}
             : HashKernels{kernels::kSha384Leaf, kernels::kSha384Node, 12};
}

// The inner levels above the leaf digests LEAVES (n x words state words),
// into HEAP. A level is the device's while its first node's index exceeds
// kHostLevel, so the device hashes the wide levels and the host the narrow
// top of the tree. Returns the device time.
template <class X>
double tree_levels(X& x, HashAlg alg, const typename X::Arr& leaves, size_t n,
                   uint8_t* heap) {
  using Arr = typename X::Arr;
  const HashKernels k = hash_kernels(alg);
  const size_t dig = digest_bytes(alg);
  std::memset(heap, 0, dig);
  struct Level {
    size_t lo, count;
    Arr nodes;
  };
  std::vector<Level> levels;
  size_t top = 1;
  while (2 * top < n) top *= 2;
  // The deepest inner level [top, n): its children are the leaves
  // [2 top - n, n). Then [top / 2, top), whose children are that level
  // followed by the leaves [0, 2 top - n); every level above is whole.
  size_t lo = top;
  std::optional<Arr> below;
  for (; lo > kHostLevel; lo /= 2) {
    const size_t count = lo == top ? n - top : lo;
    Arr nodes = lo == top
        ? x.run(k.node,
                {leaves, leaves, params(x, {2 * top - n, 2 * count, 0})},
                count, count * k.words)
        : x.run(k.node,
                {*below, leaves,
                 params(x, {0, 2 * lo == top ? n - top : 2 * count, 0})},
                count, count * k.words);
    levels.push_back({lo, count, nodes});
    below = nodes;
  }
  std::vector<Arr> outs{leaves};
  for (const auto& l : levels) outs.push_back(l.nodes);
  const double device_ms = x.eval(outs);
  words_to_bytes(x.data32(leaves), n * k.words, heap + n * dig);
  for (const auto& l : levels)
    words_to_bytes(x.data32(l.nodes), l.count * k.words, heap + l.lo * dig);
  for (; lo >= 1; lo /= 2) {
    const size_t hi = std::min(2 * lo, n);
    for (size_t i = lo; i < hi; ++i)
      host_hash2(alg, heap + 2 * i * dig, heap + (2 * i + 1) * dig,
                 heap + i * dig);
  }
  return device_ms;
}

template <class X>
Work commit_columns(X& x, HashAlg alg, const TableView& t,
                    const uint8_t* prefix, size_t prefix_len,
                    size_t prefix_stride, uint8_t* heap) {
  using Arr = typename X::Arr;
  const HashKernels k = hash_kernels(alg);
  const size_t n = t.ncol, L = t.elt_words;
  if (n == 0 || t.nrow == 0 || L == 0) throw DeviceError("gpu: an empty table");
  const size_t words = t.nrow * n * L;
  if (words > UINT32_MAX) throw DeviceError("gpu: a table exceeds 2^32 words");
  // The device's copy keeps the caller's orientation: the rows of a
  // row-major region are gathered into consecutive rows.
  // A contiguous column-major table (the outer provers') is read where it
  // lies: every kernel that reads it completes before this returns.
  const bool column_major = t.row_stride == L;
  const bool contiguous = column_major && t.col_stride == t.nrow * L;
  Arr tab = contiguous ? x.wrap32(t.words, words)
                       : x.alloc32(words, [&](uint32_t* dst) {
    if (column_major) {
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
  Arr pre = x.alloc32(n * pw, [&](uint32_t* dst) {
    std::vector<uint8_t> padded(4 * pw, 0);
    for (size_t j = 0; j < n; ++j) {
      if (prefix_len)
        std::memcpy(padded.data(), prefix + j * prefix_stride, prefix_len);
      bytes_to_words(padded.data(), pw, dst + j * pw);
    }
  });
  const size_t data_bytes = t.nrow * L * 4;
  Arr leaves = x.run(
      k.leaf,
      {tab, pre, params(x, {t.nrow, L, rs, cs, prefix_len, pw, data_bytes})},
      n, n * k.words);
  Work w;
  w.device_ms = tree_levels(x, alg, leaves, n, heap);
  w.bytes_in = words * 4;
  w.bytes_hashed = n * (prefix_len + data_bytes);
  return w;
}

template <class X>
Work merkle_tree(X& x, HashAlg alg, uint8_t* heap, size_t n) {
  const HashKernels k = hash_kernels(alg);
  const size_t dig = digest_bytes(alg);
  if (n == 0) throw DeviceError("gpu: an empty tree");
  auto leaves = x.alloc32(n * k.words, [&](uint32_t* dst) {
    bytes_to_words(heap + n * dig, n * k.words, dst);
  });
  Work w;
  w.device_ms = tree_levels(x, alg, leaves, n, heap);
  w.bytes_in = n * dig;
  return w;
}

// The digests of N whole messages, as state words on the device.
template <class X>
typename X::Arr message_digests(X& x, HashAlg alg, const uint8_t* msgs,
                                size_t msg_len, size_t msg_stride, size_t n) {
  const HashKernels k = hash_kernels(alg);
  if (n == 0 || msg_len == 0 || msg_stride % 4 != 0 || msg_stride < msg_len ||
      n * (msg_stride / 4) > UINT32_MAX)
    throw DeviceError("gpu: a malformed message batch");
  const size_t L = msg_stride / 4;
  auto tab = x.alloc32(n * L, [&](uint32_t* dst) {
    std::memcpy(dst, msgs, n * msg_stride);
  });
  auto pre = x.alloc32(n, [&](uint32_t* dst) {
    std::memset(dst, 0, n * sizeof(uint32_t));
  });
  return x.run(k.leaf, {tab, pre, params(x, {1, L, L, L, 0, 1, msg_len})}, n,
               n * k.words);
}

template <class X>
Work commit_messages(X& x, HashAlg alg, const uint8_t* msgs, size_t msg_len,
                     size_t msg_stride, size_t n, uint8_t* heap) {
  auto leaves = message_digests(x, alg, msgs, msg_len, msg_stride, n);
  Work w;
  w.device_ms = tree_levels(x, alg, leaves, n, heap);
  w.bytes_in = n * msg_stride;
  w.bytes_hashed = n * msg_len;
  return w;
}

template <class X>
Work hash_messages(X& x, HashAlg alg, const uint8_t* msgs, size_t msg_len,
                   size_t msg_stride, size_t n, uint8_t* digests) {
  const HashKernels k = hash_kernels(alg);
  auto out = message_digests(x, alg, msgs, msg_len, msg_stride, n);
  Work w;
  std::vector<typename X::Arr> outs{out};
  w.device_ms = x.eval(outs);
  words_to_bytes(x.data32(out), n * k.words, digests);
  w.bytes_in = n * msg_stride;
  w.bytes_hashed = n * msg_len;
  return w;
}

// ---- host Goldilocks arithmetic, for the transform tables ----
inline constexpr uint64_t kGlP = 0xffffffff00000001ull;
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
inline size_t bitrev(size_t v, unsigned bits) {
  size_t r = 0;
  for (unsigned i = 0; i < bits; ++i, v >>= 1) r = (r << 1) | (v & 1);
  return r;
}

// The tables of one Goldilocks code, built once per executor: the
// transform's points, 1 / x_{N-1}, the powers of the inverse and forward
// roots, and each coset's twist with the inverse transform's 1 / N.
template <class X>
const std::vector<typename X::Arr>& code_tables(X& x, const GoldilocksCode& c) {
  const TableKey key{0, c.n, c.m, c.log_n, c.K, c.g};
  auto& cache = x.tables();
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
  std::vector<typename X::Arr> t{
      x.alloc64(N, [&](uint64_t* d) {
        for (size_t i = 0; i < N; ++i) d[i] = pow[bitrev(i, c.log_n)];
      }),
      x.alloc64(1, [&](uint64_t* d) {
        d[0] = gl_inv(pow[bitrev(N - 1, c.log_n)]);
      }),
      x.alloc64(half, [&](uint64_t* d) {
        for (size_t i = 0; i < half; ++i) d[i] = ipow[i];
      }),
      x.alloc64(half, [&](uint64_t* d) {
        for (size_t i = 0; i < half; ++i) d[i] = pow[i];
      }),
      x.alloc64(std::max<size_t>(1, nk * N), [&](uint64_t* d) {
        d[0] = 0;
        for (size_t k = 1; k <= nk; ++k) {
          const uint64_t shift = gl_pow(c.g, bitrev(k * N, c.K));
          uint64_t ci = ninv;
          for (size_t i = 0; i < N; ++i) {
            d[(k - 1) * N + i] = ci;
            ci = gl_mul(ci, shift);
          }
        }
      })};
  x.eval(t);
  return cache.emplace(key, std::move(t)).first->second;
}

// The LOG_N radix-2 stages of one transform over every lane of A, two per
// pass. mode 0: bit-reversed input to natural output, half-sizes ascending;
// mode 1: natural input to bit-reversed output, descending.
template <class X>
typename X::Arr transform(X& x, typename X::Arr a, const typename X::Arr& w,
                          size_t lanes, unsigned log_n, unsigned mode) {
  const size_t N = size_t{1} << log_n;
  unsigned done = 0;
  while (done < log_n) {
    const unsigned left = log_n - done;
    if (left >= 2) {
      // Half-sizes q and 2q: q = 2^done ascending, 2^(left - 2) descending.
      const unsigned logq = mode == 0 ? done : left - 2;
      a = x.run(kernels::kGlStage4,
                {a, w, params(x, {log_n, logq, N >> (logq + 1), mode})},
                lanes * (N / 4), lanes * N);
      done += 2;
    } else {
      const unsigned logh = mode == 0 ? done : 0;
      a = x.run(kernels::kGlStage,
                {a, w, params(x, {log_n, logh, N >> (logh + 1), mode})},
                lanes * (N / 2), lanes * N);
      done += 1;
    }
  }
  return a;
}

// The largest array a pipeline lets one kernel write, in bytes: a batch
// whose stage arrays would be larger is split into chunks of rows, each
// completed before the next starts, so the device's working set stays a
// few arrays of this size whatever the batch.
inline constexpr size_t kStageBytes = size_t{128} << 20;

template <class X>
Work extend_rows_chunk(X& x, const GoldilocksCode& c, uint64_t* rows,
                       size_t nrows, size_t row_stride) {
  using Arr = typename X::Arr;
  const size_t N = size_t{1} << c.log_n, comps = c.comps;
  if (nrows == 0 || c.log_n > 30 || c.K > 32 || c.log_n > c.K ||
      !(c.n == N || c.n + 1 == N) || c.m < c.n || c.n == 0 ||
      (comps != 1 && comps != 2 && comps != 4) ||
      c.m > (uint64_t{1} << c.K))
    throw DeviceError("gpu: a malformed Goldilocks code");
  Work work;
  if (c.m == c.n) return work;
  const auto& t = code_tables(x, c);  // pts, lastinv, w_inv, w_fwd, twist
  const size_t lanes = nrows * comps;
  const size_t ncoset = (c.m + N - 1) / N;
  const size_t nk = ncoset > 1 ? ncoset - 1 : 0;
  const size_t ext = c.m > N ? c.m - N : 0;  // positions [N, m)
  if (lanes * std::max<size_t>(1, nk) * N > UINT32_MAX)
    throw DeviceError("gpu: a row batch exceeds 2^32 residues");
  Arr in = x.alloc64(nrows * c.n * comps, [&](uint64_t* d) {
    for (size_t r = 0; r < nrows; ++r)
      std::memcpy(d + r * c.n * comps, rows + r * row_stride * comps,
                  c.n * comps * sizeof(uint64_t));
  });
  const bool has_fill = c.n < N;
  Arr fill = has_fill
      ? x.run(kernels::kGlFill, {in, t[0], t[1], params(x, {c.n, comps})},
              lanes, lanes)
      : t[1];
  std::vector<Arr> outs;
  if (has_fill) outs.push_back(fill);
  std::optional<Arr> extension;
  if (nk > 0) {
    Arr a = x.run(kernels::kGlGather, {in, fill, params(x, {c.n, N, comps})},
                  lanes * N, lanes * N);
    a = transform(x, a, t[2], lanes, c.log_n, 0);
    a = x.run(kernels::kGlTwist, {a, t[4], params(x, {c.log_n, nk})},
              lanes * nk * N, lanes * nk * N);
    a = transform(x, a, t[3], lanes * nk, c.log_n, 1);
    extension = x.run(kernels::kGlScatter,
                      {a, params(x, {c.log_n, nk, comps, ext})},
                      nrows * ext * comps, nrows * ext * comps);
    outs.push_back(*extension);
  }
  work.device_ms = x.eval(outs);
  if (has_fill) {
    const uint64_t* f = x.data64(fill);
    for (size_t r = 0; r < nrows; ++r)
      std::memcpy(rows + (r * row_stride + N - 1) * comps, f + r * comps,
                  comps * sizeof(uint64_t));
  }
  if (extension) {
    const uint64_t* e = x.data64(*extension);
    for (size_t r = 0; r < nrows; ++r)
      std::memcpy(rows + (r * row_stride + N) * comps, e + r * ext * comps,
                  ext * comps * sizeof(uint64_t));
  }
  work.bytes_in = nrows * c.n * comps * 8;
  return work;
}

template <class X>
Work extend_rows(X& x, const GoldilocksCode& c, uint64_t* rows, size_t nrows,
                 size_t row_stride) {
  const size_t N = size_t{1} << std::min<unsigned>(c.log_n, 30);
  const size_t ncoset = (c.m + N - 1) / N;
  const size_t per_row = c.comps * std::max<size_t>(1, ncoset - 1) * N * 8;
  const size_t step = std::max<size_t>(1, kStageBytes / std::max<size_t>(1, per_row));
  Work total;
  for (size_t r = 0; r < nrows || r == 0; r += step) {
    const Work w = extend_rows_chunk(x, c, rows + r * row_stride * c.comps,
                                     std::min(step, nrows - r), row_stride);
    total.bytes_in += w.bytes_in;
    total.device_ms += w.device_ms;
    if (nrows == 0) break;
  }
  return total;
}

template <class X>
Work goldilocks_mul(X& x, const uint64_t* a, const uint64_t* b, size_t n,
                    uint64_t* out, size_t reps = 1) {
  const auto copy = [&](const uint64_t* src) {
    return x.alloc64(n, [&](uint64_t* d) {
      std::memcpy(d, src, n * sizeof(uint64_t));
    });
  };
  auto r = x.run(kernels::kGlMul, {copy(a), copy(b), params(x, {reps})}, n, n);
  std::vector<typename X::Arr> outs{r};
  Work w;
  w.device_ms = x.eval(outs);
  std::memcpy(out, x.data64(r), n * sizeof(uint64_t));
  w.bytes_in = 16 * n;
  return w;
}

// ---- sumcheck rounds over Goldilocks^2 (gpu_sumcheck.h) ----
inline uint64_t gl_add(uint64_t a, uint64_t b) {
  const uint64_t s = a + b;
  return (s < a || s >= kGlP) ? s - kGlP : s;
}

// The pairs one device thread sums in a round.
inline constexpr size_t kRoundChunk = 64;

// The round sums {s0.re, s0.im, s2.re, s2.im} of tables A and B of N
// elements each (N even).
template <class X>
double gl2_round(X& x, const typename X::Arr& a, const typename X::Arr& b,
                 size_t n, uint64_t sums[4]) {
  const size_t pairs = n / 2;
  const size_t threads = (pairs + kRoundChunk - 1) / kRoundChunk;
  auto part = x.run(kernels::kGl2Round,
                    {a, b, params(x, {kRoundChunk, pairs})}, threads,
                    4 * threads);
  std::vector<typename X::Arr> outs{part};
  const double ms = x.eval(outs);
  const uint64_t* p = x.data64(part);
  for (int j = 0; j < 4; ++j) sums[j] = 0;
  for (size_t t = 0; t < threads; ++t)
    for (int j = 0; j < 4; ++j) sums[j] = gl_add(sums[j], p[4 * t + j]);
  return ms;
}

// A table of N elements bound at r, N / 2 elements; lazily, completed by
// the next round's evaluation.
template <class X>
typename X::Arr gl2_fold(X& x, const typename X::Arr& a, const uint64_t r[2],
                         size_t n) {
  auto challenge = x.alloc64(2, [&](uint64_t* d) { d[0] = r[0]; d[1] = r[1]; });
  return x.run(kernels::kGl2Fold, {a, challenge}, n / 2, n);
}

inline uint32_t binary_low_polynomial(size_t limbs) {
  if (limbs == 4) return 0x87;
  if (limbs == 8) return 0x425;
  throw DeviceError("gpu: a binary field of 4 or 8 limbs");
}

template <class X>
Work binary_mul(X& x, size_t limbs, const uint32_t* a, const uint32_t* b,
                size_t n, uint32_t* out, size_t reps = 1) {
  const uint32_t low = binary_low_polynomial(limbs);
  const auto copy = [&](const uint32_t* src) {
    return x.alloc32(n * limbs, [&](uint32_t* d) {
      std::memcpy(d, src, n * limbs * sizeof(uint32_t));
    });
  };
  auto r = x.run(kernels::kBinMul,
                 {copy(a), copy(b), params(x, {limbs, low, reps})}, n,
                 n * limbs);
  std::vector<typename X::Arr> outs{r};
  Work w;
  w.device_ms = x.eval(outs);
  std::memcpy(out, x.data32(r), n * limbs * sizeof(uint32_t));
  w.bytes_in = 8 * limbs * n;
  return w;
}

template <class X>
Work binary_coset_fft_chunk(X& x, const BinaryCode& c, const uint32_t* coeffs,
                            size_t coeff_stride, size_t nrows, uint32_t* out,
                            size_t out_stride) {
  using Arr = typename X::Arr;
  const uint32_t low = binary_low_polynomial(c.limbs);
  const size_t F = size_t{1} << c.l, L = c.limbs;
  if (nrows == 0 || c.nc == 0 || c.l == 0 || c.l > 30 || c.bits > 63 ||
      c.bits <= c.l ||
      (static_cast<uint64_t>(c.first + c.nc) << c.l) > (uint64_t{1} << c.bits) ||
      nrows * c.nc * F * L > UINT32_MAX || c.what == nullptr)
    throw DeviceError("gpu: a malformed binary code");
  Arr what = x.alloc32(c.l * c.bits * L, [&](uint32_t* d) {
    std::memcpy(d, c.what, c.l * c.bits * L * sizeof(uint32_t));
  });
  Arr in = x.alloc32(nrows * F * L, [&](uint32_t* d) {
    for (size_t r = 0; r < nrows; ++r)
      std::memcpy(d + r * F * L, coeffs + r * coeff_stride,
                  F * L * sizeof(uint32_t));
  });
  const size_t total = nrows * c.nc * F;
  Arr a = x.run(kernels::kBinSpread, {in, params(x, {L, c.l, c.nc})}, total,
                total * L);
  for (unsigned i = c.l; i-- > 0;)
    a = x.run(kernels::kBinStage,
              {a, what, params(x, {L, low, c.l, i, c.nc, c.first, c.bits})},
              total / 2, total * L);
  std::vector<Arr> outs{a};
  Work w;
  w.device_ms = x.eval(outs);
  const uint32_t* res = x.data32(a);
  for (size_t r = 0; r < nrows; ++r)
    std::memcpy(out + r * out_stride, res + r * c.nc * F * L,
                c.nc * F * L * sizeof(uint32_t));
  w.bytes_in = nrows * F * L * 4;
  return w;
}

template <class X>
Work binary_coset_fft(X& x, const BinaryCode& c, const uint32_t* coeffs,
                      size_t coeff_stride, size_t nrows, uint32_t* out,
                      size_t out_stride) {
  const size_t per_row =
      c.nc * (size_t{1} << std::min<unsigned>(c.l, 30)) * c.limbs * 4;
  const size_t step = std::max<size_t>(1, kStageBytes / std::max<size_t>(1, per_row));
  Work total;
  for (size_t r = 0; r < nrows || r == 0; r += step) {
    const Work w = binary_coset_fft_chunk(
        x, c, coeffs + r * coeff_stride, coeff_stride,
        std::min(step, nrows - r), out + r * out_stride, out_stride);
    total.bytes_in += w.bytes_in;
    total.device_ms += w.device_ms;
    if (nrows == 0) break;
  }
  return total;
}

}  // namespace proofs::gpu::pipelines

#endif  // PRIVACY_PROOFS_ZK_LIB_GPU_PIPELINES_H_
