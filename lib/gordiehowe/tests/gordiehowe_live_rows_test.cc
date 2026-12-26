// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the masked skip's prover over its live rows (field_skip.h,
// batch.h, bit_skip.h, sumcheck/boolean_skip.h) against the prover over all
// 2^logs rows (the full_rows test switch): the proofs are equal field
// element for field element, with the masking pads, sequentially and with
// the kernels' chunks on a fork-join pool (threads.h), and the terminal
// check row holds on the pads. Every first-round kernel: field operands
// (Q of degree 1, 2, 3 and 5, each sum path of MaskedFieldSkip), the
// bit-sliced chi kernel and the bit-sliced kernel of a runtime relation;
// in characteristic 2 and in odd characteristic; at live row counts that
// are odd and not a power of two, a power of two (no padding) and one.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <memory>
#include <random>
#include <string>
#include <vector>

#include "algebra/fp_goldilocks4.h"
#include "gf2k/gf2_128.h"
#include "gordiehowe/compiler/batch.h"
#include "gordiehowe/compiler/bit_skip.h"
#include "gordiehowe/compiler/field_skip.h"
#include "gordiehowe/threads.h"
#include "random/secure_random_engine.h"
#include "random/transcript.h"
#include "sumcheck/boolean_skip.h"
#include "sumcheck/eq_weights.h"
#include "util/crypto.h"
#include "util/parallel.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

using compiler::FieldRelation;
using compiler::MaskedFieldSkip;
using compiler::SkipOperands;

// Restores the full_rows test switch on scope exit.
class FullRows {
 public:
  explicit FullRows(bool on) : prev_(compiler::test_switches().full_rows) {
    compiler::test_switches().full_rows = on;
  }
  ~FullRows() { compiler::test_switches().full_rows = prev_; }

 private:
  bool prev_;
};

// Runs a for_chunks call's chunks on the calling thread in a fixed order:
// reversed, or shuffled by a seeded generator.
struct OrderRunner : parallel::Runner {
  explicit OrderRunner(bool shuffle) : shuffle_(shuffle) {}
  void run(size_t n, const std::function<void(size_t)> &fn) override {
    std::vector<size_t> order(n);
    for (size_t i = 0; i < n; ++i) order[i] = n - 1 - i;
    if (shuffle_) std::shuffle(order.begin(), order.end(), g_);
    for (size_t i : order) fn(i);
  }
  bool shuffle_;
  std::mt19937_64 g_{11};
};

// FN() on the calling thread (WORKERS 0), on a pool of WORKERS threads, or
// on a runner that runs the chunks reversed (100) or shuffled (101).
template <class Fn>
auto on_workers(size_t workers, Fn &&fn) {
  if (workers == 0) return fn();
  if (workers >= 100) {
    OrderRunner r(workers == 101);
    const parallel::Scope scope(&r);
    return fn();
  }
  internal::TaskPool tp(workers);
  const parallel::Scope scope(&tp);
  return fn();
}

// The eq table eq(RHO, t), t < 2^LOGS, by Eqs (arrays/eqs.h).
template <class F>
std::vector<typename F::Elt> eq_table(const F &f, size_t logs,
                                      const std::vector<typename F::Elt> &rho) {
  const size_t n = size_t(1) << logs;
  std::vector<typename F::Elt> out(n);
  if (logs == 0) {
    out[0] = f.one();
    return out;
  }
  const Eqs<F> eq(logs, n, rho.data(), f);
  for (size_t i = 0; i < n; ++i) out[i] = eq.at(i);
  return out;
}

// Proves OPS on SK with PADS from a fixed transcript: over all rows or the
// live rows, sequentially or on a pool of three workers.
template <class F>
typename MaskedFieldSkip<F>::Proof prove(const MaskedFieldSkip<F> &sk,
                                         const SkipOperands<F> &ops,
                                         const std::vector<typename F::Elt> &pads,
                                         bool full, bool pool) {
  static const uint8_t kLabel[] = "live-rows";
  BasicProofSeed<SHA256> seed;
  std::memset(seed.bytes, 0, sizeof(seed.bytes));
  BasicTranscript<SHA256> ts(kLabel, sizeof(kLabel) - 1, seed);
  const FullRows fr(full);
  if (!pool) return sk.prove(ops, ts, pads.data());
  internal::TaskPool tp(3);
  const parallel::Scope scope(&tp);
  return sk.prove(ops, ts, pads.data());
}

// The four proofs of OPS (full or live rows, sequential or pooled) are the
// same; the terminal check row holds on the pads. LIVE is the live rows
// the batch should have.
template <class F>
void expect_live_rows_match(const F &f, const MaskedFieldSkip<F> &sk,
                            const SkipOperands<F> &ops, size_t live,
                            const std::string &what) {
  EXPECT_EQ(sk.live_rows(), live) << what;
  std::vector<typename F::Elt> pads(sk.layout.count);
  SecureRandomEngine rng;
  sk.fill_pads(pads.data(), rng);
  const auto want = prove(sk, ops, pads, true, false);
  // The skip values under the factored eq weights (sumcheck/eq_weights.h)
  // equal those under Eqs' table of the same point, on the calling thread,
  // a pool and the reordering runners.
  {
    std::vector<typename F::Elt> rho(sk.layout.logs);
    for (auto &x : rho) x = rng.elt(f);
    const EqWeights<F> factored(f, sk.layout.logs, rho.data());
    const EqWeights<F> table(f, eq_table(f, sk.layout.logs, rho));
    const auto ref = ops.skip_values(sk, table);
    for (size_t workers : {0u, 3u, 100u, 101u})
      EXPECT_EQ(on_workers(workers, [&] { return ops.skip_values(sk, factored); }),
                ref)
          << what << ", factored skip values, workers " << workers;
  }
  for (const bool full : {true, false})
    for (const bool pool : {false, true}) {
      const auto got = prove(sk, ops, pads, full, pool);
      const std::string at = what + (full ? ", full rows" : ", live rows") +
                             (pool ? ", pooled" : ", sequential");
      EXPECT_EQ(got.skip, want.skip) << at;
      EXPECT_EQ(got.rounds, want.rounds) << at;
      EXPECT_EQ(got.terminal, want.terminal) << at;
    }
  // The verifier's terminal check row on the live-row proof.
  static const uint8_t kLabel[] = "live-rows";
  BasicProofSeed<SHA256> seed;
  std::memset(seed.bytes, 0, sizeof(seed.bytes));
  BasicTranscript<SHA256> tv(kLabel, sizeof(kLabel) - 1, seed);
  const auto ctx = sk.rows_of(prove(sk, ops, pads, false, true), tv, 0);
  ASSERT_EQ(ctx.b.size(), 1u) << what;
  typename F::Elt lhs = f.zero();
  for (const auto &t : ctx.a) f.add(lhs, f.mulf(t.k, pads[t.w]));
  EXPECT_EQ(lhs, ctx.b[0]) << what;
}

// Field operands of Q at degree D, satisfied by every instance: Q =
// x0^D - x1 (D = 1, 5), x0 x1 + x2 (D = 2), x0 x1 x2 - x3 (D = 3).
template <class F>
void field_case(const F &f, unsigned degree, unsigned width, size_t live) {
  using E = typename F::Elt;
  FieldRelation<F> rel;
  rel.name = "degree-" + std::to_string(degree);
  if (degree == 2) {
    rel.operands = 3;
    rel.monomials = {{f.one(), {0, 1}}, {f.one(), {2}}};
  } else if (degree == 3) {
    rel.operands = 4;
    rel.monomials = {{f.one(), {0, 1, 2}}, {f.mone(), {3}}};
  } else {
    rel.operands = 2;
    rel.monomials = {{f.one(), std::vector<unsigned>(degree, 0)},
                     {f.mone(), {1}}};
  }
  // The last live row partly filled when the width allows it.
  const size_t instances = live * width - (width > 1 && live > 0 ? 1 : 0);
  std::mt19937_64 g(degree * 1000 + width * 10 + live);
  std::vector<std::vector<E>> ops(instances);
  for (auto &o : ops) {
    for (unsigned j = 0; j + 1 < rel.operands; ++j)
      o.push_back(f.of_scalar(g() & 0xffff));
    E last = f.zero();
    if (degree == 2) last = f.negf(f.mulf(o[0], o[1]));
    if (degree == 3) last = f.mulf(f.mulf(o[0], o[1]), o[2]);
    if (degree != 2 && degree != 3) {
      last = f.one();
      for (unsigned d = 0; d < degree; ++d) f.mul(last, o[0]);
    }
    o.push_back(last);
  }
  const MaskedFieldSkip<F> sk(f, rel, instances, width);
  const compiler::FieldSkipOperands<F> first(ops);
  expect_live_rows_match(f, sk, first, live,
                         "field, degree " + std::to_string(degree) +
                             ", width " + std::to_string(width) + ", live " +
                             std::to_string(live));
}

TEST(GordieHoweLiveRows, FieldOperandsBinary) {
  const GF2_128<> f;
  for (unsigned degree : {1u, 2u, 3u, 5u})
    for (unsigned width : {1u, 4u, 16u})
      for (size_t live : {21u, 13u, 32u, 1u}) {
        // The skip points must fit the 8-bit skip subfield.
        if (degree * (width - 1) + 1 > 256) continue;
        field_case(f, degree, width, live);
      }
}

TEST(GordieHoweLiveRows, FieldOperandsOdd) {
  const Fp64G4 f;
  for (unsigned degree : {1u, 2u, 3u, 5u})
    for (unsigned width : {1u, 3u, 4u})
      for (size_t live : {21u, 13u, 32u, 1u}) field_case(f, degree, width, live);
}

// The bit-sliced chi kernel (BasicBooleanSkip<F, SkipChi>): LANES lanes of
// c = a & b, 64 / width rows each.
TEST(GordieHoweLiveRows, BitChi) {
  using F = GF2_128<>;
  const F f;
  FieldRelation<F> rel{"chi", 3, {{f.one(), {0, 1}}, {f.one(), {2}}}};
  for (unsigned width : {1u, 16u, 64u})
    for (size_t lanes : {21u, 5u, 8u, 1u}) {
      std::mt19937_64 g(width * 100 + lanes);
      std::vector<SkipWord> in(lanes);
      for (auto &x : in) {
        x.a = g();
        x.b = g();
        x.c = x.a & x.b;
      }
      const BasicBooleanSkip<F, SkipChi> skip(f, width);
      const MaskedFieldSkip<F> sk(f, rel, lanes * 64, width);
      const compiler::BitSkipOperands<F, SkipChi> first(skip, skip.rows(in));
      expect_live_rows_match(f, sk, first, lanes * (64 / width),
                             "chi, width " + std::to_string(width) +
                                 ", lanes " + std::to_string(lanes));
    }
}

// The chi kernel over rows made from the lanes when read
// (BitLaneSkipOperands) gives the skip values and bound operands of the
// stored rows (BitSkipOperands), with the lanes in another operand order.
TEST(GordieHoweLiveRows, BitChiFromLanes) {
  using F = GF2_128<>;
  const F f;
  FieldRelation<F> rel{"chi", 3, {{f.one(), {0, 1}}, {f.one(), {2}}}};
  for (unsigned width : {1u, 16u, 64u})
    for (size_t lanes : {21u, 5u, 8u, 1u, 300u}) {
      SCOPED_TRACE("width " + std::to_string(width) + ", lanes " +
                   std::to_string(lanes));
      std::mt19937_64 g(width * 1000 + lanes);
      std::vector<SkipWord> in(lanes);
      // Lane l's operands stored c, a, b.
      std::vector<uint64_t> ln(3 * lanes);
      for (size_t l = 0; l < lanes; ++l) {
        in[l].a = g();
        in[l].b = g();
        in[l].c = in[l].a & in[l].b;
        ln[3 * l] = in[l].c;
        ln[3 * l + 1] = in[l].a;
        ln[3 * l + 2] = in[l].b;
      }
      const BasicBooleanSkip<F, SkipChi> skip(f, width);
      const MaskedFieldSkip<F> sk(f, rel, lanes * 64, width);
      const compiler::BitSkipOperands<F, SkipChi> stored(skip, skip.rows(in));
      const compiler::BitLaneSkipOperands<F, SkipChi> made(
          skip, std::vector<uint64_t>(ln), lanes, {1, 2, 0}, 3);
      // Field elements of random bytes.
      auto any = [&]() {
        uint8_t b[F::kBytes];
        for (auto &x : b) x = uint8_t(g());
        return *f.of_bytes_field(b);
      };
      const size_t n = skip.rows(in).size();
      std::vector<F::Elt> ew(n);
      for (auto &x : ew) x = any();
      const typename SkipOperands<F>::Weights e(f, std::move(ew));
      EXPECT_EQ(stored.skip_values(sk, e), made.skip_values(sk, e));
      const F::Elt r = any();
      std::vector<typename SkipOperands<F>::Table> a, b;
      stored.bind_into(sk, r, a);
      made.bind_into(sk, r, b);
      ASSERT_EQ(a.size(), b.size());
      for (size_t j = 0; j < a.size(); ++j) {
        ASSERT_EQ(a[j].size(), b[j].size());
        for (size_t i = 0; i < a[j].size(); ++i) ASSERT_EQ(a[j][i], b[j][i]);
      }
      expect_live_rows_match(f, sk, made, lanes * (64 / width), "from lanes");
    }
}

// The bit-sliced kernel of a runtime relation (RuntimeBooleanSkip):
// a b c + d over four operands, d = a & b & c.
TEST(GordieHoweLiveRows, BitRuntime) {
  using F = GF2_128<>;
  const F f;
  FieldRelation<F> rel{"abc+d", 4, {{f.one(), {0, 1, 2}}, {f.one(), {3}}}};
  for (unsigned width : {1u, 16u, 64u})
    for (size_t lanes : {21u, 5u, 8u, 1u}) {
      std::mt19937_64 g(width * 100 + lanes);
      std::vector<uint64_t> in(lanes * 4);
      for (size_t l = 0; l < lanes; ++l) {
        in[4 * l] = g();
        in[4 * l + 1] = g();
        in[4 * l + 2] = g();
        in[4 * l + 3] = in[4 * l] & in[4 * l + 1] & in[4 * l + 2];
      }
      const compiler::RuntimeBooleanSkip<F> skip(
          f, 4, {{0, 1, 2}, {3}}, width);
      const MaskedFieldSkip<F> sk(f, rel, lanes * 64, width);
      size_t n = 0;
      auto rows = skip.rows(in, n);
      const compiler::RuntimeBitSkipOperands<F> first(skip, std::move(rows),
                                                      n);
      expect_live_rows_match(f, sk, first, lanes * (64 / width),
                             "runtime, width " + std::to_string(width) +
                                 ", lanes " + std::to_string(lanes));
    }
}

// The runtime kernel above its small register count: twenty operands,
// Q = sum_j x_2j x_2j+1 + x_19 over GF(2) with x_19 the XOR of the
// products (the first nine pairs), satisfied by every row.
TEST(GordieHoweLiveRows, BitRuntimeManyOperands) {
  using F = GF2_128<>;
  const F f;
  constexpr unsigned K = 20;
  static_assert(K > compiler::kSmallBitOperands);
  FieldRelation<F> rel{"pairs", K, {}};
  std::vector<std::vector<unsigned>> monos;
  for (unsigned j = 0; j + 1 < K - 1; j += 2) {
    rel.monomials.push_back({f.one(), {j, j + 1}});
    monos.push_back({j, j + 1});
  }
  rel.monomials.push_back({f.one(), {K - 1}});
  monos.push_back({K - 1});
  for (unsigned width : {1u, 16u})
    for (size_t lanes : {21u, 3u}) {
      std::mt19937_64 g(width * 1000 + lanes);
      std::vector<uint64_t> in(lanes * K);
      for (size_t l = 0; l < lanes; ++l) {
        uint64_t x = 0;
        for (unsigned j = 0; j + 1 < K - 1; j += 2) {
          in[K * l + j] = g();
          in[K * l + j + 1] = g();
          x ^= in[K * l + j] & in[K * l + j + 1];
        }
        in[K * l + K - 1] = x;
      }
      const compiler::RuntimeBooleanSkip<F> skip(f, K, monos, width);
      const MaskedFieldSkip<F> sk(f, rel, lanes * 64, width);
      size_t n = 0;
      auto rows = skip.rows(in, n);
      const compiler::RuntimeBitSkipOperands<F> first(skip, std::move(rows),
                                                      n);
      expect_live_rows_match(f, sk, first, lanes * (64 / width),
                             "runtime of 20 operands, width " +
                                 std::to_string(width) + ", lanes " +
                                 std::to_string(lanes));
    }
}

// OPS with its whole tables bound: the prover binds them and folds the
// first round's tables after its message (binds_rows false).
template <class F>
class WholeTables final : public SkipOperands<F> {
 public:
  using Elt = typename F::Elt;
  using Table = typename SkipOperands<F>::Table;
  explicit WholeTables(const SkipOperands<F> &ops) : ops_(ops) {}
  std::vector<Elt> skip_values(
      const MaskedFieldSkip<F> &sk,
      const typename SkipOperands<F>::Weights &e) const override {
    return ops_.skip_values(sk, e);
  }
  void bind_into(const MaskedFieldSkip<F> &sk, const Elt &r,
                 std::vector<Table> &out) const override {
    ops_.bind_into(sk, r, out);
  }

 private:
  const SkipOperands<F> &ops_;
};

// The runtime kernel's rows bound tile by tile, with the first round's
// tables folded as they are bound (SkipOperands::bind_rows), prove what
// the whole tables prove: rows over several tiles, live rows ending inside
// one, a width of 8 (8 rows per lane word), sequential and pooled.
TEST(GordieHoweLiveRows, BitRuntimeBoundByTiles) {
  using F = GF2_128<>;
  const F f;
  FieldRelation<F> rel{"abc+d", 4, {{f.one(), {0, 1, 2}}, {f.one(), {3}}}};
  for (unsigned width : {8u, 16u})
    for (size_t lanes : {601u, 3u}) {
      std::mt19937_64 g(width * 7 + lanes);
      std::vector<uint64_t> in(lanes * 4);
      for (size_t l = 0; l < lanes; ++l) {
        in[4 * l] = g();
        in[4 * l + 1] = g();
        in[4 * l + 2] = g();
        in[4 * l + 3] = in[4 * l] & in[4 * l + 1] & in[4 * l + 2];
      }
      const compiler::RuntimeBooleanSkip<F> skip(f, 4, {{0, 1, 2}, {3}},
                                                 width);
      const MaskedFieldSkip<F> sk(f, rel, lanes * 64, width);
      size_t n = 0;
      auto rows = skip.rows(in, n);
      const compiler::RuntimeBitSkipOperands<F> tiles(skip, std::move(rows),
                                                      n);
      ASSERT_TRUE(tiles.binds_rows());
      const WholeTables<F> whole(tiles);
      std::vector<typename F::Elt> pads(sk.layout.count);
      SecureRandomEngine rng;
      sk.fill_pads(pads.data(), rng);
      const std::string what = "width " + std::to_string(width) +
                               ", lanes " + std::to_string(lanes);
      for (const bool pool : {false, true}) {
        const auto want = prove(sk, whole, pads, false, pool);
        const auto got = prove(sk, tiles, pads, false, pool);
        EXPECT_EQ(got.skip, want.skip) << what;
        EXPECT_EQ(got.rounds, want.rounds) << what;
        EXPECT_EQ(got.terminal, want.terminal) << what;
        EXPECT_EQ(got.cross, want.cross) << what;
      }
    }
}

// fold_pairs (field_skip.h) against the pairs folded one by one into a
// second table: HALF pairs of a table of 2 HALF + 1 entries, on the calling
// thread, on pools of 1, 3 and 8 workers, and on runners that run each
// wave's chunks in reverse or shuffled order, with the waves from 1, 16 and
// the default serial pairs on, SkipPairs' blocks on and off. The entries
// from HALF on stay as they were.
template <class F>
void fold_case(const F &f) {
  using Elt = typename F::Elt;
  std::mt19937_64 g(7);
  auto any = [&]() {
    uint8_t b[F::kBytes];
    for (auto &x : b) x = uint8_t(g());
    return *f.of_bytes_field(b);
  };
  for (size_t half : {1u, 2u, 3u, 5u, 8u, 17u, 63u, 64u, 100u, 1000u, 4095u,
                      4097u, 10000u, 70001u}) {
    std::vector<Elt> in(2 * half + 1);
    for (auto &x : in) x = any();
    const Elt s = any();
    std::vector<Elt> want(in);
    for (size_t i = 0; i < half; ++i)
      want[i] = f.addf(in[2 * i], f.mulf(s, f.subf(in[2 * i + 1], in[2 * i])));
    // Workers 0: the calling thread; 1, 3, 8: a pool; 100 and 101: the
    // reversed and the shuffled order.
    for (size_t workers : {0u, 1u, 3u, 8u, 100u, 101u})
      for (size_t serial : {size_t(1), size_t(16), compiler::kFoldSerialPairs})
        for (bool kernels : {true, false}) {
          std::vector<Elt> v(in);
          if (workers == 0) {
            compiler::fold_pairs(f, v.data(), s, half, kernels, serial);
          } else if (workers >= 100) {
            OrderRunner r(workers == 101);
            const parallel::Scope scope(&r);
            compiler::fold_pairs(f, v.data(), s, half, kernels, serial);
          } else {
            internal::TaskPool tp(workers);
            const parallel::Scope scope(&tp);
            compiler::fold_pairs(f, v.data(), s, half, kernels, serial);
          }
          EXPECT_EQ(v, want) << "half " << half << ", workers " << workers
                             << ", serial " << serial << ", kernels "
                             << kernels;
        }
  }
}

// fold_waves' schedule, without threads: the waves cover the pairs
// i < HALF in order, and under every chunking of each wave into 1 to 40
// chunks (for_chunks' cuts at a grain of ceil(n / chunks)) each entry j
// is read by its reader, pair j / 2, before its writer, pair j, writes it:
// the reader in an earlier wave, or both in wave 0, which runs in order.
// So within a wave no chunk writes an entry another chunk reads, and no
// wave reads an entry an earlier wave wrote. HALF takes odd and even
// values, powers of two and their neighbours.
TEST(GordieHoweLiveRows, FoldWaves) {
  for (size_t half = 0; half <= 300; ++half)
    for (size_t serial : {size_t(0), size_t(1), size_t(2), size_t(3),
                          size_t(16), compiler::kFoldSerialPairs})
      for (bool threaded : {false, true}) {
        const std::vector<size_t> w =
            compiler::fold_waves(half, serial, threaded);
        SCOPED_TRACE("half " + std::to_string(half) + ", serial " +
                     std::to_string(serial) + ", threaded " +
                     std::to_string(threaded));
        ASSERT_EQ(w.front(), 0u);
        ASSERT_EQ(w.back(), half);
        for (size_t k = 0; k + 1 < w.size(); ++k) ASSERT_LT(w[k], w[k + 1]);
        if (!threaded) ASSERT_LE(w.size(), 2u);
        // Wave k > 0 is [x, min(2x, HALF)).
        for (size_t k = 1; k + 1 < w.size(); ++k)
          ASSERT_EQ(w[k + 1], std::min(2 * w[k], half));
        std::vector<size_t> wave(half);
        for (size_t k = 0; k + 1 < w.size(); ++k)
          for (size_t i = w[k]; i < w[k + 1]; ++i) wave[i] = k;
        for (size_t nc = 1; nc <= 40; ++nc) {
          // Pair i's chunk within its wave.
          std::vector<size_t> chunk(half, 0);
          for (size_t k = 1; k + 1 < w.size(); ++k) {
            const size_t n = w[k + 1] - w[k], grain = (n + nc - 1) / nc;
            for (size_t i = w[k]; i < w[k + 1]; ++i)
              chunk[i] = (i - w[k]) / grain;
          }
          for (size_t j = 1; j < half; ++j) {
            const size_t r = j / 2;
            const bool before =
                wave[r] < wave[j] || (wave[r] == 0 && wave[j] == 0);
            ASSERT_TRUE(before) << "entry " << j << " (reader pair " << r
                                << " in wave " << wave[r] << " chunk "
                                << chunk[r] << ", writer in wave " << wave[j]
                                << " chunk " << chunk[j] << "), " << nc
                                << " chunks";
          }
          // Within a wave k > 0, chunk [b, e) writes [b, e) and reads
          // [2b, 2e): no chunk's writes meet another's reads.
          for (size_t k = 1; k + 1 < w.size(); ++k)
            for (size_t i = w[k]; i < w[k + 1]; ++i)
              for (size_t e : {2 * i, 2 * i + 1})
                if (e >= w[k] && e < w[k + 1])
                  ADD_FAILURE() << "pair " << i << " reads entry " << e
                                << ", which wave " << k << " writes";
        }
      }
}

TEST(GordieHoweLiveRows, FoldInPlace) {
  fold_case(GF2_128<>());
  fold_case(Fp64G4());
}

// EqWeights against Eqs' table of the same point, at logs 0 to 14 (odd and
// even, the one-table sizes and the factored ones), through every halving
// down to one weight: the blocks of ranges that start and end at, before
// and after each block boundary rebuild the table, each block inside one of
// lo's blocks; the spans of 1, a block and a block plus one rows from the
// same starts are the table's.
template <class F>
void eq_weights_case(const F &f) {
  using Elt = typename F::Elt;
  SecureRandomEngine rng;
  for (size_t logs = 0; logs <= 14; ++logs) {
    std::vector<Elt> rho(logs);
    for (auto &x : rho) x = rng.elt(f);
    std::vector<Elt> want = eq_table(f, logs, rho);
    EqWeights<F> e(f, logs, rho.data());
    bool was_factored = false;
    for (;;) {
      const size_t n = want.size();
      const std::string at = "logs " + std::to_string(logs) + ", size " +
                             std::to_string(n);
      ASSERT_EQ(e.size(), n) << at;
      was_factored = was_factored || !e.flat();
      const size_t blk = e.block();
      // The first three block boundaries, the middle one and the last two,
      // each with its neighbours.
      std::vector<size_t> cuts{0, n};
      for (size_t k : {size_t(0), blk, 2 * blk, n / blk / 2 * blk, n - blk, n})
        for (size_t c : {k - 1, k, k + 1})
          if (c <= n && c + 1 != 0) cuts.push_back(c);
      std::sort(cuts.begin(), cuts.end());
      cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());
      for (size_t b : cuts)
        for (size_t en : cuts) {
          if (b > en) continue;
          size_t next = b;
          e.blocks(b, en, [&](size_t s0, size_t s1, const Elt *w,
                              const Elt *hk) {
            EXPECT_EQ(s0, next) << at;
            EXPECT_LT(s0, s1) << at;
            EXPECT_EQ(s0 / blk, (s1 - 1) / blk) << at;
            EXPECT_EQ(hk == nullptr, e.flat()) << at;
            for (size_t i = s0; i < s1; ++i)
              EXPECT_EQ(hk == nullptr ? w[i - s0] : f.mulf(*hk, w[i - s0]),
                        want[i])
                  << at << ", row " << i;
            next = s1;
          });
          EXPECT_EQ(next, b < en ? en : b) << at;
          for (size_t len : {size_t(1), blk, blk + 1}) {
            if (b + len > n) continue;
            std::vector<Elt> buf(len);
            const Elt *s = e.span(b, len, buf.data());
            EXPECT_EQ(std::vector<Elt>(s, s + len),
                      std::vector<Elt>(want.begin() + long(b),
                                       want.begin() + long(b + len)))
                << at << ", span " << b << " + " << len;
          }
        }
      if (n == 1) break;
      for (size_t i = 0; i < n / 2; ++i)
        want[i] = f.addf(want[2 * i], want[2 * i + 1]);
      want.resize(n / 2);
      e.halve();
    }
    // Factored from logs 9 on (lo of 2^5 = kMinBlock weights).
    EXPECT_EQ(was_factored, logs >= 9) << "logs " << logs;
  }
}

TEST(GordieHoweLiveRows, EqWeightsFactors) {
  eq_weights_case(GF2_128<>());
  eq_weights_case(Fp64G4());
}

// The masked skip's round messages (round_message) under the factored eq
// weights against Eqs' table, halved alike, through every round: degrees
// 1, 2, 3 and 5 (each pair_sums kernel), logs 0 to 14, the live pairs all
// of them or fewer (one, a block boundary and its neighbours), on the
// calling thread, a pool and the reordering runners.
template <class F>
void eq_rounds_case(const F &f) {
  using Elt = typename F::Elt;
  using Table = typename SkipOperands<F>::Table;
  SecureRandomEngine rng;
  auto any = [&]() { return rng.elt(f); };
  for (unsigned degree : {1u, 2u, 3u, 5u}) {
    FieldRelation<F> rel;
    rel.name = "degree-" + std::to_string(degree);
    if (degree == 2) {
      rel.operands = 3;
      rel.monomials = {{f.one(), {0, 1}}, {any(), {2}}};
    } else if (degree == 3) {
      rel.operands = 4;
      rel.monomials = {{f.one(), {0, 1, 2}}, {f.mone(), {3}}};
    } else {
      rel.operands = 2;
      rel.monomials = {{any(), std::vector<unsigned>(degree, 0)},
                       {f.mone(), {1}}};
    }
    for (size_t logs : {0u, 1u, 2u, 7u, 8u, 9u, 10u, 11u, 14u}) {
      const MaskedFieldSkip<F> sk(f, rel, size_t(1) << logs, 1);
      ASSERT_EQ(sk.layout.logs, logs);
      std::vector<Elt> rho(logs);
      for (auto &x : rho) x = any();
      std::vector<Elt> want = eq_table(f, logs, rho);
      EqWeights<F> e(f, logs, rho.data());
      std::vector<Table> o(sk.K);
      for (auto &t : o) {
        t.resize((size_t(1) << logs) + 1);
        for (auto &x : t) x = any();
      }
      for (size_t m = size_t(1) << logs; m > 1; m /= 2) {
        // The round reads weights of m / 2 pairs.
        for (size_t i = 0; i < m / 2; ++i)
          want[i] = f.addf(want[2 * i], want[2 * i + 1]);
        want.resize(m / 2);
        e.halve();
        const size_t blk = e.block();
        for (size_t half : {m / 2, size_t(1), blk - 1, blk, blk + 1,
                            m / 2 - 1}) {
          if (half == 0 || half > m / 2) continue;
          const auto ref = sk.round_message(o, want, half);
          for (size_t workers : {0u, 3u, 100u, 101u})
            EXPECT_EQ(on_workers(workers,
                                 [&] { return sk.round_message(o, e, half); }),
                      ref)
                << "degree " << degree << ", logs " << logs << ", m " << m
                << ", half " << half << ", workers " << workers;
        }
        // The next round's tables: any values (the weights are under test).
        for (auto &t : o) t.resize(m / 2 + 1);
      }
    }
  }
}

TEST(GordieHoweLiveRows, EqWeightsRounds) {
  eq_rounds_case(GF2_128<>());
  eq_rounds_case(Fp64G4());
}

}  // namespace
}  // namespace proofs::gordiehowe
