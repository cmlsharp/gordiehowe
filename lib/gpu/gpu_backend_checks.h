// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The differential checks of the device backend's entry points
// (gpu_backend.h) against OpenSSL, the CPU Merkle tree, the field classes
// and the Reed-Solomon encoders, on the layouts the provers use. Each check
// takes the entry points as an Api object, so the same checks run on the
// device (gpu_backend_test.cc) and on the kernels' host rendering
// (kernel_host_test.cc).

#ifndef PRIVACY_PROOFS_ZK_LIB_GPU_GPU_BACKEND_CHECKS_H_
#define PRIVACY_PROOFS_ZK_LIB_GPU_GPU_BACKEND_CHECKS_H_

#include <cstdint>
#include <cstring>
#include <random>
#include <vector>

#include <openssl/sha.h>

#include "algebra/fp_goldilocks.h"
#include "algebra/fp_goldilocks4.h"
#include "algebra/reed_solomon_fp.h"
#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gf2k/lch14.h"
#include "gpu/field_encoding.h"
#include "gpu/gpu_backend.h"
#include "gtest/gtest.h"
#include "merkle/merkle_tree.h"
#include "util/crypto.h"

namespace proofs::gpu_checks {

using gpu::HashAlg;

inline std::vector<uint8_t> host_hash(HashAlg alg,
                                      const std::vector<uint8_t>& msg) {
  std::vector<uint8_t> out(gpu::digest_bytes(alg));
  if (alg == HashAlg::kSha256)
    ::SHA256(msg.data(), msg.size(), out.data());
  else
    ::SHA384(msg.data(), msg.size(), out.data());
  return out;
}

// The heap of BasicMerkleTree over the given leaf digests.
inline std::vector<uint8_t> host_heap(
    HashAlg alg, const std::vector<std::vector<uint8_t>>& leaf) {
  const size_t n = leaf.size(), dig = gpu::digest_bytes(alg);
  std::vector<uint8_t> heap(2 * n * dig, 0);
  for (size_t j = 0; j < n; ++j)
    std::memcpy(&heap[(n + j) * dig], leaf[j].data(), dig);
  for (size_t i = n; i-- > 1;) {
    std::vector<uint8_t> msg{kMerkleNodeTag};
    msg.insert(msg.end(), &heap[2 * i * dig], &heap[(2 * i + 2) * dig]);
    const auto d = host_hash(alg, msg);
    std::memcpy(&heap[i * dig], d.data(), dig);
  }
  return heap;
}

struct Layout {
  size_t nrow, ncol, elt_words, prefix_len;
  bool column_major;
  size_t pad_cols;  // row-major: unhashed elements before each row's region
};

template <class Api>
void check_commit(const Api& api, HashAlg alg, const Layout& l, uint32_t seed) {
  std::mt19937 rng(seed);
  const size_t L = l.elt_words;
  const size_t width = l.ncol + l.pad_cols;
  std::vector<uint32_t> tab(l.column_major ? l.ncol * l.nrow * L
                                           : l.nrow * width * L);
  for (auto& x : tab) x = rng();
  const size_t stride = l.prefix_len + 3;  // a stride longer than the prefix
  std::vector<uint8_t> prefix(l.ncol * stride + 1);
  for (auto& x : prefix) x = static_cast<uint8_t>(rng());
  gpu::TableView view;
  view.nrow = l.nrow;
  view.ncol = l.ncol;
  view.elt_words = L;
  if (l.column_major) {
    view.words = tab.data();
    view.row_stride = L;
    view.col_stride = l.nrow * L;
  } else {
    view.words = tab.data() + l.pad_cols * L;
    view.row_stride = width * L;
    view.col_stride = L;
  }
  std::vector<std::vector<uint8_t>> leaf(l.ncol);
  for (size_t j = 0; j < l.ncol; ++j) {
    std::vector<uint8_t> msg(prefix.begin() + j * stride,
                             prefix.begin() + j * stride + l.prefix_len);
    for (size_t i = 0; i < l.nrow; ++i) {
      const auto* p = reinterpret_cast<const uint8_t*>(
          view.words + i * view.row_stride + j * view.col_stride);
      msg.insert(msg.end(), p, p + 4 * L);
    }
    leaf[j] = host_hash(alg, msg);
  }
  const auto want = host_heap(alg, leaf);
  std::vector<uint8_t> got(want.size(), 0xee);
  api.commit_columns(alg, view, prefix.data(), l.prefix_len, stride,
                      got.data());
  ASSERT_EQ(got, want) << "nrow=" << l.nrow << " ncol=" << l.ncol
                       << " L=" << L << " prefix=" << l.prefix_len
                       << " column_major=" << l.column_major;
}

template <class Api>
void commit_matches_host(const Api& api) {
  for (HashAlg alg : {HashAlg::kSha256, HashAlg::kSha384}) {
    uint32_t seed = 1;
    // Row-major tableau regions: the ordinary prover's salts and fields
    // (GF(2^128) and Goldilocks^2: 4 words; GF(2^256) and Goldilocks^4: 8).
    for (size_t prefix : {size_t{1}, size_t{17}, size_t{33}, size_t{65},
                          size_t{97}, size_t{2}, size_t{4}})
      for (size_t L : {size_t{2}, size_t{4}, size_t{8}})
        check_commit(api, alg, {7, 37, L, prefix, false, 5}, seed++);
    check_commit(api, alg, {56, 9142, 4, 33, false, 1904}, seed++);
    check_commit(api, alg, {32, 3072, 4, 33, false, 1568}, seed++);
    check_commit(api, alg, {1, 1, 4, 1, false, 0}, seed++);
    check_commit(api, alg, {3, 2, 4, 0, false, 0}, seed++);
    // The outer provers' column-major 16-row tables with the bare leaf tag.
    for (size_t n : {size_t{1}, size_t{2}, size_t{16}, size_t{256},
                     size_t{4096}})
      check_commit(api, alg, {16, n, 8, 1, true, 0}, seed++);
  }
}

template <class Api>
void tree_shapes(const Api& api) {
  // Every shape class of the heap: powers of two, one more, one fewer, and
  // sizes on both sides of the host and device level split.
  for (HashAlg alg : {HashAlg::kSha256, HashAlg::kSha384}) {
    const size_t dig = gpu::digest_bytes(alg);
    for (size_t n : {size_t{1}, size_t{2}, size_t{3}, size_t{5}, size_t{8},
                     size_t{511}, size_t{512}, size_t{513}, size_t{1023},
                     size_t{1024}, size_t{1025}, size_t{1500}, size_t{2047},
                     size_t{2048}, size_t{2049}, size_t{3072}, size_t{9142},
                     size_t{65536}, size_t{65539}, size_t{100001}}) {
      std::mt19937 rng(static_cast<uint32_t>(n));
      std::vector<std::vector<uint8_t>> leaf(n, std::vector<uint8_t>(dig));
      for (auto& d : leaf)
        for (auto& x : d) x = static_cast<uint8_t>(rng());
      const auto want = host_heap(alg, leaf);
      std::vector<uint8_t> got(want.size(), 0xee);
      for (size_t j = 0; j < n; ++j)
        std::memcpy(&got[(n + j) * dig], leaf[j].data(), dig);
      api.merkle_tree(alg, got.data(), n);
      ASSERT_EQ(got, want) << "n=" << n;
    }
  }
}

template <class Api>
void tree_matches_basic_merkle_tree(const Api& api) {
  for (size_t n : {size_t{6000}, size_t{8192}}) {
    BasicMerkleTree<SHA256> tree(n);
    std::mt19937 rng(7);
    std::vector<uint8_t> heap(2 * n * 32, 0);
    for (size_t j = 0; j < n; ++j) {
      BasicDigest<SHA256> d;
      for (auto& x : d.data) x = static_cast<uint8_t>(rng());
      tree.set_leaf(j, d);
      std::memcpy(&heap[(n + j) * 32], d.data, 32);
    }
    const auto root = tree.build_tree();
    api.merkle_tree(HashAlg::kSha256, heap.data(), n);
    EXPECT_EQ(0, std::memcmp(&heap[32], root.data, 32));
    for (size_t i = 1; i < 2 * n; ++i)
      ASSERT_EQ(0, std::memcmp(&heap[i * 32], tree.layers_[i].data, 32)) << i;
  }
}

template <class Api>
void messages_of_every_length_class(const Api& api) {
  for (HashAlg alg : {HashAlg::kSha256, HashAlg::kSha384}) {
    const size_t dig = gpu::digest_bytes(alg);
    std::mt19937 rng(11);
    // Lengths around the padding boundaries of both block sizes.
    for (size_t len : {size_t{1}, size_t{2}, size_t{3}, size_t{4}, size_t{5},
                       size_t{54}, size_t{55}, size_t{56}, size_t{57},
                       size_t{63}, size_t{64}, size_t{65}, size_t{110},
                       size_t{111}, size_t{112}, size_t{113}, size_t{119},
                       size_t{120}, size_t{127}, size_t{128}, size_t{129},
                       size_t{513}, size_t{1000}}) {
      const size_t stride = (len + 3) / 4 * 4 + 4, n = 33;
      std::vector<uint8_t> msgs(n * stride);
      for (auto& x : msgs) x = static_cast<uint8_t>(rng());
      std::vector<uint8_t> got(n * dig);
      api.hash_messages(alg, msgs.data(), len, stride, n, got.data());
      for (size_t j = 0; j < n; ++j) {
        const auto want = host_hash(
            alg, std::vector<uint8_t>(msgs.begin() + j * stride,
                                      msgs.begin() + j * stride + len));
        ASSERT_EQ(0, std::memcmp(&got[j * dig], want.data(), dig))
            << "len=" << len << " j=" << j;
      }
    }
  }
}

template <class Api>
void serialized_commit_matches_host(const Api& api) {
  for (HashAlg alg : {HashAlg::kSha256, HashAlg::kSha384}) {
    std::mt19937 rng(17);
    for (size_t n : {size_t{1}, size_t{3}, size_t{700}, size_t{3000}})
      for (size_t len : {size_t{34}, size_t{129}, size_t{1001}}) {
        const size_t stride = (len + 3) / 4 * 4;
        std::vector<uint8_t> msgs(n * stride);
        for (auto& v : msgs) v = static_cast<uint8_t>(rng());
        std::vector<std::vector<uint8_t>> leaf(n);
        for (size_t j = 0; j < n; ++j)
          leaf[j] = host_hash(
              alg, std::vector<uint8_t>(msgs.begin() + j * stride,
                                        msgs.begin() + j * stride + len));
        const auto want = host_heap(alg, leaf);
        std::vector<uint8_t> got(want.size(), 0xee);
        api.commit_messages(alg, msgs.data(), len, stride, n, got.data());
        ASSERT_EQ(got, want) << "n=" << n << " len=" << len;
      }
  }
}

template <class Api>
void goldilocks_products(const Api& api) {
  const Fp64G& f = goldilocks_base();
  // Limb boundaries, zero, one and the largest residues, then random ones.
  const std::vector<uint64_t> edge = {
      0, 1, 2, 0xffffffffull, 0x100000000ull, 0x100000001ull,
      0x7fffffffffffffffull, 0x8000000000000000ull, 0xfffffffeffffffffull,
      0xffffffff00000000ull, Fp64G::kP - 1, Fp64G::kP - 2,
      0xfffffffe00000001ull, 0xffffffffull << 31};
  std::vector<uint64_t> a, b;
  for (uint64_t x : edge)
    for (uint64_t y : edge) {
      a.push_back(x);
      b.push_back(y);
    }
  std::mt19937_64 rng(3);
  for (size_t i = 0; i < 5000; ++i) {
    a.push_back(rng() % Fp64G::kP);
    b.push_back(rng() % Fp64G::kP);
  }
  std::vector<uint64_t> got(a.size());
  api.goldilocks_mul(a.data(), b.data(), a.size(), got.data());
  for (size_t i = 0; i < a.size(); ++i)
    ASSERT_EQ(got[i], f.mulf(Fp64G::Elt{a[i]}, Fp64G::Elt{b[i]}).n)
        << a[i] << " * " << b[i];
}

template <class Api, class F>
void check_binary_products(const Api& api, const F& f, size_t limbs) {
  using Elt = typename F::Elt;
  std::mt19937 rng(5);
  std::vector<Elt> a, b;
  // Zero, one, x, the top coefficient alone, every coefficient set, and
  // operands whose product's high half is dense.
  std::vector<Elt> edge;
  for (int kind = 0; kind < 6; ++kind) {
    uint8_t bytes[F::kBytes] = {};
    if (kind == 1) bytes[0] = 1;
    if (kind == 2) bytes[0] = 2;
    if (kind == 3) bytes[F::kBytes - 1] = 0x80;
    if (kind == 4) std::memset(bytes, 0xff, sizeof(bytes));
    if (kind == 5) std::memset(bytes + F::kBytes / 2, 0xff, F::kBytes / 2);
    edge.push_back(*f.of_bytes_field(bytes));
  }
  for (const Elt& x : edge)
    for (const Elt& y : edge) {
      a.push_back(x);
      b.push_back(y);
    }
  for (size_t i = 0; i < 3000; ++i) {
    uint8_t x[F::kBytes], y[F::kBytes];
    for (auto& v : x) v = static_cast<uint8_t>(rng());
    for (auto& v : y) v = static_cast<uint8_t>(rng());
    a.push_back(*f.of_bytes_field(x));
    b.push_back(*f.of_bytes_field(y));
  }
  ASSERT_EQ(sizeof(Elt), limbs * 4);
  std::vector<Elt> got(a.size());
  api.binary_mul(limbs, reinterpret_cast<const uint32_t*>(a.data()),
                  reinterpret_cast<const uint32_t*>(b.data()), a.size(),
                  reinterpret_cast<uint32_t*>(got.data()));
  for (size_t i = 0; i < a.size(); ++i)
    ASSERT_TRUE(got[i] == f.mulf(a[i], b[i])) << "product " << i;
}

template <class Api>
void binary_field_products(const Api& api) {
  check_binary_products(api, GF2_128<>(), 4);
  check_binary_products(api, GF2_256<>(), 8);
}

template <class Api, class Field, class Factory>
void check_extend(const Api& api, const Field& F, const Factory& factory, size_t comps,
                  size_t n, size_t m, size_t nrows, uint32_t seed) {
  using Elt = typename Field::Elt;
  ASSERT_EQ(sizeof(Elt), 8 * comps);
  const size_t stride = m + 3;
  std::mt19937_64 rng(seed);
  std::vector<Elt> want(nrows * stride), got;
  auto* raw = reinterpret_cast<uint64_t*>(want.data());
  for (size_t i = 0; i < nrows * stride * comps; ++i)
    raw[i] = rng() % Fp64G::kP;
  got = want;
  const auto interp = factory.make(n, m);
  for (size_t r = 0; r < nrows; ++r) interp->interpolate(&want[r * stride]);
  const auto code = interp->device_code();
  ASSERT_TRUE(code.has_value());
  ASSERT_EQ(code->comps, comps);
  api.extend_rows(*code, reinterpret_cast<uint64_t*>(got.data()), nrows,
                   stride);
  // Every position: the codeword's, and the padding after it untouched.
  for (size_t i = 0; i < want.size(); ++i)
    ASSERT_TRUE(got[i] == want[i])
        << "comps=" << comps << " n=" << n << " m=" << m << " row "
        << i / stride << " position " << i % stride;
  (void)F;
}

template <class Api>
void extend_rows_matches_subgroup_reed_solomon(const Api& api) {
  const Fp64G& base = goldilocks_base();
  const SubgroupReedSolomonFactory<Fp64G> f1(goldilocks_root_2_32(), 32, base);
  const Fp64G2 ext2;
  const Fp64G2ReedSolomonFactory<SubgroupReedSolomonFactory<Fp64G>> f2(f1);
  const Fp64G4 ext4;
  const Fp64G4ReedSolomonFactory<SubgroupReedSolomonFactory<Fp64G>> f4(f1);
  uint32_t seed = 1;
  for (size_t log_n : {size_t{1}, size_t{2}, size_t{3}, size_t{4}, size_t{5},
                       size_t{6}, size_t{10}, size_t{11}}) {
    const size_t N = size_t{1} << log_n;
    for (size_t n : {N, N - 1}) {
      if (n == 0) continue;
      for (size_t m : {n, N, N + 1, 2 * N, 2 * N + 1, 3 * N + N / 2 - 1,
                       4 * N - 1, 4 * N, 5 * N + 3}) {
        // A codeword shorter than the transform (m = N - 1) is not a code
        // the provers use, and the CPU encoders write position N - 1 of
        // their scratch regardless.
        if (m < N) continue;
        const size_t nrows = 1 + seed % 4;
        check_extend(api, base, f1, 1, n, m, nrows, seed++);
        check_extend(api, ext2, f2, 2, n, m, nrows, seed++);
        check_extend(api, ext4, f4, 4, n, m, nrows, seed++);
      }
    }
  }
  // The signed payment's odd commitment: 1024-element blocks, 32 rows.
  check_extend(api, ext2, f2, 2, 1024, 4095, 32, seed++);
}

// The device's coset transforms against LCH14::FFT, for the field F with
// its transform's basis B (the field itself, or the outer provers' basis).
template <class Api, class F, class B>
void check_binary_cosets(const Api& api, const F& f, const B& basis,
                         size_t limbs, unsigned l, size_t first, size_t nc,
                         size_t nrows, uint32_t seed) {
  using Elt = typename F::Elt;
  ASSERT_EQ(sizeof(Elt), limbs * 4);
  const LCH14<B> fft(basis);
  const size_t n = size_t{1} << l;
  unsigned bits = l + 1;
  while ((uint64_t{1} << bits) < ((first + nc) << l)) ++bits;
  std::vector<Elt> what(l * bits);
  for (unsigned i = 0; i < l; ++i)
    for (unsigned j = 0; j < bits; ++j) what[i * bits + j] = fft.WHat_DEBUG(i, j);
  std::mt19937 rng(seed);
  const size_t cstride = n + 2, ostride = nc * n + 1;
  std::vector<Elt> coeffs(nrows * cstride), want(nrows * ostride),
      got(nrows * ostride);
  for (auto& e : coeffs) {
    uint8_t bytes[F::kBytes];
    for (auto& v : bytes) v = static_cast<uint8_t>(rng());
    e = *f.of_bytes_field(bytes);
  }
  for (size_t r = 0; r < nrows; ++r)
    for (size_t k = 0; k < nc; ++k) {
      Elt* block = &want[r * ostride + k * n];
      std::copy_n(&coeffs[r * cstride], n, block);
      fft.FFT(l, (first + k) << l, block);
    }
  gpu::BinaryCode code;
  code.limbs = limbs;
  code.l = l;
  code.first = first;
  code.nc = nc;
  code.bits = bits;
  code.what = reinterpret_cast<const uint32_t*>(what.data());
  api.binary_coset_fft(code, reinterpret_cast<const uint32_t*>(coeffs.data()),
                       cstride * limbs, nrows,
                       reinterpret_cast<uint32_t*>(got.data()),
                       ostride * limbs);
  for (size_t r = 0; r < nrows; ++r)
    for (size_t i = 0; i < nc * n; ++i)
      ASSERT_TRUE(got[r * ostride + i] == want[r * ostride + i])
          << "limbs=" << limbs << " l=" << l << " first=" << first
          << " row " << r << " position " << i;
}

// A basis whose points are the polynomial-basis bit patterns, as the outer
// provers' (gordiehowe/folding/switch_domain.h, OuterBinaryBasis).
template <class F>
class PatternBasis {
 public:
  using Elt = typename F::Elt;
  static constexpr bool kCharacteristicTwo = true;
  static constexpr size_t kSubFieldBits = 24;
  explicit PatternBasis(const F& f) : f_(f) {}
  Elt beta(size_t j) const { return f_.of_scalar_field(uint64_t{1} << j); }
  Elt zero() const { return f_.zero(); }
  Elt addf(Elt a, Elt b) const { return f_.addf(a, b); }
  Elt mulf(Elt a, Elt b) const { return f_.mulf(a, b); }
  Elt invertf(Elt a) const { return f_.invertf(a); }
  void add(Elt& a, Elt b) const { f_.add(a, b); }
  void sub(Elt& a, Elt b) const { f_.sub(a, b); }

 private:
  const F& f_;
};

template <class Api>
void binary_cosets_match_lch14(const Api& api) {
  const GF2_128<> f128;
  const GF2_256<> f256;
  const PatternBasis<GF2_256<>> outer(f256);
  uint32_t seed = 1;
  for (unsigned l : {1u, 2u, 3u, 5u, 8u})
    for (size_t first : {size_t{1}, size_t{2}, size_t{5}})
      for (size_t nc : {size_t{1}, size_t{3}}) {
        // The ordinary prover's subfield points, and the outer grid.
        check_binary_cosets(api, f128, f128, 4, l, first, nc, 3, seed++);
        check_binary_cosets(api, f256, f256, 8, l, first, nc, 2, seed++);
        check_binary_cosets(api, f256, outer, 8, l, first, nc, 2, seed++);
      }
  check_binary_cosets(api, f256, outer, 8, 10, 1, 3, 16, seed++);
}

// A whole product sumcheck over Goldilocks^2 against Fp64G2: every round's
// sums, and the tables after every fold. api.gl2_open(a, b, n) returns a
// session with round, fold, read and size (gpu_sumcheck.h).
template <class Api>
void gl2_sumcheck_matches_host(const Api& api) {
  const Fp64G2 f;
  std::mt19937_64 rng(23);
  const auto random = [&] {
    return Fp64G2::Elt{{rng() % Fp64G::kP}, {rng() % Fp64G::kP}};
  };
  for (size_t log_n : {size_t{1}, size_t{2}, size_t{6}, size_t{7}, size_t{13}}) {
    size_t n = size_t{1} << log_n;
    std::vector<Fp64G2::Elt> a(n), b(n);
    for (auto& e : a) e = random();
    for (auto& e : b) e = random();
    // The largest residues in the first pairs: every carry path.
    a[0] = b[0] = Fp64G2::Elt{{Fp64G::kP - 1}, {Fp64G::kP - 1}};
    static_assert(sizeof(Fp64G2::Elt) == 16);
    auto session = api.gl2_open(reinterpret_cast<const uint64_t*>(a.data()),
                                reinterpret_cast<const uint64_t*>(b.data()), n);
    while (n > 1) {
      Fp64G2::Elt s0 = f.zero(), s2 = f.zero();
      for (size_t i = 0; i < n / 2; ++i) {
        f.add(s0, f.mulf(a[2 * i], b[2 * i]));
        f.add(s2, f.mulf(f.subf(a[2 * i + 1], a[2 * i]),
                         f.subf(b[2 * i + 1], b[2 * i])));
      }
      uint64_t sums[4];
      session->round(sums);
      ASSERT_EQ(sums[0], s0.re.n) << "n=" << n;
      ASSERT_EQ(sums[1], s0.im.n) << "n=" << n;
      ASSERT_EQ(sums[2], s2.re.n) << "n=" << n;
      ASSERT_EQ(sums[3], s2.im.n) << "n=" << n;
      const Fp64G2::Elt r = random();
      for (size_t i = 0; i < n / 2; ++i) {
        a[i] = f.addf(a[2 * i], f.mulf(r, f.subf(a[2 * i + 1], a[2 * i])));
        b[i] = f.addf(b[2 * i], f.mulf(r, f.subf(b[2 * i + 1], b[2 * i])));
      }
      n /= 2;
      const uint64_t challenge[2] = {r.re.n, r.im.n};
      session->fold(challenge);
      ASSERT_EQ(session->size(), n);
      std::vector<Fp64G2::Elt> da(n), db(n);
      session->read(reinterpret_cast<uint64_t*>(da.data()),
                    reinterpret_cast<uint64_t*>(db.data()));
      for (size_t i = 0; i < n; ++i) {
        ASSERT_TRUE(da[i] == a[i]) << "a after the fold to " << n;
        ASSERT_TRUE(db[i] == b[i]) << "b after the fold to " << n;
      }
    }
  }
}

}  // namespace proofs::gpu_checks

#endif  // PRIVACY_PROOFS_ZK_LIB_GPU_GPU_BACKEND_CHECKS_H_
