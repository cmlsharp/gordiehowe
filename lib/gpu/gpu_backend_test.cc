// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Differential tests of the device backend's hash kernels (gpu_backend.h)
// against OpenSSL and the CPU Merkle tree, on the layouts the provers use.
// Without a device backend (GORDIEHOWE_MLX=OFF) every test is skipped.

#include "gpu/gpu_backend.h"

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
#include "gpu/field_encoding.h"
#include "gtest/gtest.h"
#include "merkle/merkle_tree.h"
#include "util/crypto.h"

namespace proofs {
namespace {

using gpu::HashAlg;

class GpuBackend : public testing::Test {
 protected:
  void SetUp() override {
    if (!gpu::compiled()) GTEST_SKIP() << "built without GORDIEHOWE_MLX";
    gpu::set_mode(gpu::Mode::kForce);
  }
  void TearDown() override {
    if (gpu::compiled()) gpu::set_mode(gpu::Mode::kOff);
  }
};

std::vector<uint8_t> host_hash(HashAlg alg, const std::vector<uint8_t>& msg) {
  std::vector<uint8_t> out(gpu::digest_bytes(alg));
  if (alg == HashAlg::kSha256)
    ::SHA256(msg.data(), msg.size(), out.data());
  else
    ::SHA384(msg.data(), msg.size(), out.data());
  return out;
}

// The heap of BasicMerkleTree over the given leaf digests.
std::vector<uint8_t> host_heap(HashAlg alg,
                               const std::vector<std::vector<uint8_t>>& leaf) {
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

void check_commit(HashAlg alg, const Layout& l, uint32_t seed) {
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
  gpu::commit_columns(alg, view, prefix.data(), l.prefix_len, stride,
                      got.data());
  ASSERT_EQ(got, want) << "nrow=" << l.nrow << " ncol=" << l.ncol
                       << " L=" << L << " prefix=" << l.prefix_len
                       << " column_major=" << l.column_major;
}

TEST_F(GpuBackend, CommitMatchesHostOnProverLayouts) {
  for (HashAlg alg : {HashAlg::kSha256, HashAlg::kSha384}) {
    uint32_t seed = 1;
    // Row-major tableau regions: the ordinary prover's salts and fields
    // (GF(2^128) and Goldilocks^2: 4 words; GF(2^256) and Goldilocks^4: 8).
    for (size_t prefix : {size_t{1}, size_t{17}, size_t{33}, size_t{65},
                          size_t{97}, size_t{2}, size_t{4}})
      for (size_t L : {size_t{2}, size_t{4}, size_t{8}})
        check_commit(alg, {7, 37, L, prefix, false, 5}, seed++);
    check_commit(alg, {56, 9142, 4, 33, false, 1904}, seed++);
    check_commit(alg, {32, 3072, 4, 33, false, 1568}, seed++);
    check_commit(alg, {1, 1, 4, 1, false, 0}, seed++);
    check_commit(alg, {3, 2, 4, 0, false, 0}, seed++);
    // The outer provers' column-major 16-row tables with the bare leaf tag.
    for (size_t n : {size_t{1}, size_t{2}, size_t{16}, size_t{256},
                     size_t{4096}})
      check_commit(alg, {16, n, 8, 1, true, 0}, seed++);
  }
}

TEST_F(GpuBackend, TreeShapes) {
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
      gpu::merkle_tree(alg, got.data(), n);
      ASSERT_EQ(got, want) << "n=" << n;
    }
  }
}

TEST_F(GpuBackend, TreeMatchesBasicMerkleTree) {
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
    gpu::merkle_tree(HashAlg::kSha256, heap.data(), n);
    EXPECT_EQ(0, std::memcmp(&heap[32], root.data, 32));
    for (size_t i = 1; i < 2 * n; ++i)
      ASSERT_EQ(0, std::memcmp(&heap[i * 32], tree.layers_[i].data, 32)) << i;
  }
}

TEST_F(GpuBackend, MessagesOfEveryLengthClass) {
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
      gpu::hash_messages(alg, msgs.data(), len, stride, n, got.data());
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

TEST_F(GpuBackend, FieldMemoryIsEncoding) {
  EXPECT_TRUE(gpu::memory_is_encoding(GF2_128<>()));
  EXPECT_TRUE(gpu::memory_is_encoding(GF2_256<>()));
  EXPECT_TRUE(gpu::memory_is_encoding(goldilocks_base()));
  EXPECT_TRUE(gpu::memory_is_encoding(Fp64G2()));
  EXPECT_TRUE(gpu::memory_is_encoding(Fp64G4()));
}

TEST_F(GpuBackend, GoldilocksProducts) {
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
  gpu::goldilocks_mul(a.data(), b.data(), a.size(), got.data());
  for (size_t i = 0; i < a.size(); ++i)
    ASSERT_EQ(got[i], f.mulf(Fp64G::Elt{a[i]}, Fp64G::Elt{b[i]}).n)
        << a[i] << " * " << b[i];
}

template <class F>
void check_binary_products(const F& f, size_t limbs) {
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
  gpu::binary_mul(limbs, reinterpret_cast<const uint32_t*>(a.data()),
                  reinterpret_cast<const uint32_t*>(b.data()), a.size(),
                  reinterpret_cast<uint32_t*>(got.data()));
  for (size_t i = 0; i < a.size(); ++i)
    ASSERT_TRUE(got[i] == f.mulf(a[i], b[i])) << "product " << i;
}

TEST_F(GpuBackend, BinaryFieldProducts) {
  check_binary_products(GF2_128<>(), 4);
  check_binary_products(GF2_256<>(), 8);
}

// The device's row extension against the encoder's interpolate, for an
// extension field Ext of the Goldilocks base (or the base itself).
template <class Field, class Factory>
void check_extend(const Field& F, const Factory& factory, size_t comps,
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
  gpu::extend_rows(*code, reinterpret_cast<uint64_t*>(got.data()), nrows,
                   stride);
  // The codeword's positions [0, m). (With n one less than a power of two
  // and m = n, the CPU encoder also writes position n, past the codeword;
  // the device does not.)
  for (size_t i = 0; i < want.size(); ++i)
    if (i % stride < m)
      ASSERT_TRUE(got[i] == want[i])
          << "comps=" << comps << " n=" << n << " m=" << m << " row "
          << i / stride << " position " << i % stride;
  (void)F;
}

TEST_F(GpuBackend, ExtendRowsMatchesSubgroupReedSolomon) {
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
        if (m < n) continue;
        const size_t nrows = 1 + seed % 4;
        check_extend(base, f1, 1, n, m, nrows, seed++);
        check_extend(ext2, f2, 2, n, m, nrows, seed++);
        check_extend(ext4, f4, 4, n, m, nrows, seed++);
      }
    }
  }
  // The signed payment's odd commitment: 1024-element blocks, 32 rows.
  check_extend(ext2, f2, 2, 1024, 4095, 32, seed++);
}

TEST_F(GpuBackend, ScopedCpuOnlyTurnsTheDeviceOff) {
  EXPECT_TRUE(gpu::on());
  {
    gpu::ScopedCpuOnly cpu;
    EXPECT_FALSE(gpu::on());
  }
  EXPECT_TRUE(gpu::on());
}

}  // namespace
}  // namespace proofs
