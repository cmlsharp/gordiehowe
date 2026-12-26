// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "circuits/tests/sha3/sha3_reference.h"
#include "sumcheck/boolean_skip.h"
#include "sumcheck/testing/boolean_skip_lookup_reference.h"
#include "gtest/gtest.h"
#include <algorithm>
#include <array>
#include <cstdio>
#include <memory>
#include <random>
#include "random/secure_random_engine.h"
#include "random/transcript.h"
namespace proofs {
namespace {
using B = BooleanSkip;
// These seeds model a previously bound instance ONLY for this algebra test.
// No commitment, ZK masking, or authenticated opening is implemented here.
using Seed = Transcript::Seed;
// The prover's per-proof seed.
Seed draw_seed() {
  SecureRandomEngine rng;
  return BasicProofSeed<>::draw(rng);
}
std::unique_ptr<Transcript> transcript(unsigned width, unsigned trial,
                                       const Seed &sigma) {
  uint8_t seed[4] = {uint8_t(width), uint8_t(trial), 0x42, 0x53};
  return std::make_unique<Transcript>(seed, sizeof(seed), sigma);
}
// The verifier opens its transcript with the prover's seed.
bool verify(const B &b, const B::Proof &proof,
            const std::vector<B::Word> &words, unsigned trial,
            const Seed &sigma) {
  auto ts = transcript(b.width(), trial, sigma);
  return b.verify(proof, words.size(), *ts,
                  [&](const auto &r, const auto &s, const auto &v) {
                    return b.reference_open(words, r, s, v);
                  });
}
std::vector<B::Word> keccak_chi() {
  // Same 72-byte seed and 10 permutations as the full Falcon-512 benchmark
  // (2*639 SHAKE output bytes). Collect actual chi operands at every round.
  uint64_t state[5][5]{};
  uint8_t block[136]{};
  std::mt19937 rng(20260915);
  for (size_t i = 0; i < 72; ++i)
    block[i] = uint8_t(rng());
  block[72] = 0x1f;
  block[135] = 0x80;
  Sha3Reference::xorin(state, block, 136);
  std::vector<B::Word> words;
  for (unsigned perm = 0; perm < 10; ++perm)
    for (unsigned round = 0; round < 24; ++round) {
      Sha3Reference::theta(state);
      Sha3Reference::rho(state);
      uint64_t s[5][5];
      Sha3Reference::pi(state, s);
      for (unsigned x = 0; x < 5; ++x)
        for (unsigned y = 0; y < 5; ++y) {
          uint64_t a = ~s[(x + 1) % 5][y], b = s[(x + 2) % 5][y];
          words.push_back({a, b, a & b});
        }
      Sha3Reference::chi(s, state);
      Sha3Reference::iota(state, round);
    }
  return words;
}
// The compile-time tables against the field: every product of two bytes by
// a field multiplication and a linear solve for its coordinates, and every
// nonzero byte's inverse.
template <class Field> void check_byte_tables() {
  using Small = typename SkipByteField<Field>::type;
  constexpr const auto &t = kSkipByteTables<SkipByteField<Field>::kG8>;
  const Small s;
  std::vector<typename Small::Elt> e;
  for (unsigned i = 0; i < 256; ++i) e.push_back(s.of_scalar(i));
  size_t wrong = 0;
  for (unsigned i = 0; i < 256; ++i)
    for (unsigned j = 0; j < 256; ++j) {
      uint8_t b;
      s.to_bytes_subfield(&b, s.mulf(e[i], e[j]));
      wrong += t.mul[i][j] != b;
    }
  EXPECT_EQ(wrong, 0u);
  EXPECT_EQ(t.inv[0], 0);
  for (unsigned i = 1; i < 256; ++i)
    EXPECT_EQ(s.mulf(e[i], e[t.inv[i]]), s.one()) << i;
}
TEST(BooleanSkip, ByteTables128) { check_byte_tables<GF2_128<>>(); }
TEST(BooleanSkip, ByteTables256) { check_byte_tables<GF2_256<>>(); }

// The compile-time isomorphism to GF2P8MULB's field: a bijection and a
// homomorphism on all 65536 pairs, and the one that a search finds which
// tries g^k -> h^k for each h in turn, with g the first generator, until
// the map is additive and multiplicative.
template <class Field> void check_aes_isomorphism() {
  using T = SkipByteTables<SkipByteField<Field>::kG8>;
  constexpr const T &t = kSkipByteTables<SkipByteField<Field>::kG8>;
  auto homomorphism = [&](const auto &phi) {
    for (unsigned a = 0; a < 256; ++a)
      for (unsigned b = 0; b < 256; ++b)
        if (phi[a ^ b] != (phi[a] ^ phi[b]) ||
            phi[t.mul[a][b]] != T::aes_multiply(phi[a], phi[b]))
          return false;
    return true;
  };
  EXPECT_TRUE(homomorphism(t.to_aes));
  for (unsigned a = 0; a < 256; ++a) EXPECT_EQ(t.from_aes[t.to_aes[a]], a);
  unsigned g = 0;
  for (unsigned c = 2; c < 256 && g == 0; ++c) {
    unsigned order = 0;
    uint8_t x = 1;
    do {
      x = t.mul[x][c];
      ++order;
    } while (x != 1 && order < 256);
    if (order == 255) g = c;
  }
  ASSERT_NE(g, 0u);
  std::array<uint8_t, 256> phi{};
  bool found = false;
  for (unsigned h = 2; h < 256 && !found; ++h) {
    phi.fill(0);
    uint8_t x = 1, y = 1;
    for (unsigned k = 0; k < 255; ++k) {
      phi[x] = y;
      x = t.mul[x][g];
      y = T::aes_multiply(y, uint8_t(h));
    }
    found = homomorphism(phi);
  }
  ASSERT_TRUE(found);
  EXPECT_TRUE(std::equal(phi.begin(), phi.end(), t.to_aes));
}
TEST(BooleanSkip, AesIsomorphism128) { check_aes_isomorphism<GF2_128<>>(); }
TEST(BooleanSkip, AesIsomorphism256) { check_aes_isomorphism<GF2_256<>>(); }

TEST(BooleanSkip, HonestAndTampered) {
  B::Field f;
  std::mt19937_64 rng(923);
  for (unsigned w : {1u, 8u, 16u, 32u, 64u}) {
    B b(f, w);
    for (size_t count : {1u, 3u, 17u}) {
      std::vector<B::Word> words;
      for (size_t i = 0; i < count; ++i) {
        auto a = rng(), v = rng();
        words.push_back({a, v, a & v});
      }
      B::Stats stats;
      const Seed sigma = draw_seed();
      auto ts = transcript(w, count, sigma);
      auto proof = b.prove(words, *ts, stats);
      ASSERT_TRUE(verify(b, proof, words, count, sigma));
      auto altered = proof;
      if (!altered.rounds.empty()) {
        f.add(altered.rounds[0][1], f.one());
        EXPECT_FALSE(verify(b, altered, words, count, sigma));
      }
      altered = proof;
      f.add(altered.terminal[0], f.one());
      EXPECT_FALSE(verify(b, altered, words, count, sigma));
      if (w > 1) {
        altered = proof;
        f.add(altered.skip[0], f.one());
        EXPECT_FALSE(verify(b, altered, words, count, sigma));
      }
      words[0].c ^= uint64_t(1) << 63;
      const Seed sigma2 = draw_seed();
      ts = transcript(w, count, sigma2);
      auto bad = b.prove(words, *ts, stats);
      EXPECT_FALSE(verify(b, bad, words, count, sigma2));
    }
  }
}
TEST(BooleanSkip, FixedAccessMatchesLookup) {
  B::Field f;
  std::mt19937_64 rng(719);
  for (unsigned width : {1u, 2u, 4u, 8u, 16u, 32u, 64u}) {
    B fixed(f, width);
    BooleanSkipLookupReference reference(f, width);
    for (size_t n : {1u, 3u, 17u, 257u})
      for (bool masked : {false, true}) {
        std::vector<B::Word> words;
        std::vector<BooleanSkipLookupReference::Word> old;
        for (size_t i = 0; i < n; ++i) {
          uint64_t a = rng(), b = rng(), c = (i % 2) ? rng() : (a & b);
          if (i == 0)
            a = b = c = 0;
          if (i == 1)
            a = b = c = ~uint64_t(0);
          words.push_back({a, b, c});
          old.push_back({a, b, c});
        }
        std::vector<B::Elt> pads(256);
        for (auto &p : pads)
          p = f.of_scalar_field(
              std::array<uint64_t, 4>{rng(), rng(), rng(), rng()});
        const Seed sigma = draw_seed();
        auto tf = transcript(width, n, sigma), tr = transcript(width, n, sigma);
        B::Stats sf;
        BooleanSkipLookupReference::Stats sr;
        auto pf = fixed.prove(words, *tf, sf, masked ? &pads : nullptr);
        auto pr = reference.prove(old, *tr, sr, masked ? &pads : nullptr);
        EXPECT_EQ(pf.skip, pr.skip);
        EXPECT_EQ(pf.rounds, pr.rounds);
        EXPECT_EQ(pf.terminal, pr.terminal);
        uint8_t bf[32], br[32];
        tf->bytes(bf, 32);
        tr->bytes(br, 32);
        EXPECT_TRUE(std::equal(bf, bf + 32, br));
      }
  }
}
// Rows made from their lanes when read (LaneRows) are the stored rows: one
// at a time, eight at once from any row, and through both kernels.
TEST(BooleanSkip, LaneRowsAreTheStoredRows) {
  B::Field f;
  std::mt19937_64 rng(1225);
  for (unsigned w : {1u, 2u, 4u, 8u, 16u, 32u, 64u}) {
    const B b(f, w);
    for (size_t count : {1u, 3u, 8u, 17u, 100u}) {
      std::vector<B::Word> words(count);
      for (auto &x : words) x = {rng(), rng(), rng()};
      const auto stored = b.rows(words);
      const auto made = b.lane_rows(count, [&](size_t l, unsigned j) {
        return SkipChi::lane(words.at(l), j);
      });
      ASSERT_EQ(made.size(), stored.size());
      for (size_t i = 0; i < stored.size(); ++i)
        ASSERT_EQ(made[i], stored[i]) << w << " " << count << " " << i;
      // Eight at once from any row, a chunk's boundaries being any.
      for (size_t i = 0; i + 8 <= stored.size(); ++i) {
        B::Row q[8];
        made.fill(i, 8, q);
        for (size_t r = 0; r < 8; ++r)
          ASSERT_EQ(q[r], stored[i + r]) << w << " " << count << " " << i;
      }
      std::vector<B::Elt> e(stored.size());
      for (auto &x : e) x = f.of_scalar(rng() & 0xffff);
      const B::Elt r = f.of_scalar(rng() & 0xffff);
      for (size_t live : {stored.size(), count * (64 / w)}) {
        EXPECT_EQ(b.skip_values(made, e, live), b.skip_values(stored, e, live));
        // A bound table holds the live rows, and one zero after them when
        // rows are left over (bound_rows).
        const auto x = b.bind(made, r, live), y = b.bind(stored, r, live);
        const size_t n = B::bound_rows(stored.size(), live);
        for (unsigned j = 0; j < B::K; ++j) {
          ASSERT_EQ(x[j].size(), n) << w << " " << count << " " << live;
          ASSERT_EQ(y[j].size(), n) << w << " " << count << " " << live;
          for (size_t i = 0; i < n; ++i)
            ASSERT_EQ(x[j][i], y[j][i]) << w << " " << count << " " << i;
          if (live < stored.size())
            ASSERT_EQ(x[j][n - 1], f.zero()) << w << " " << count;
        }
      }
    }
  }
}
TEST(BooleanSkip, DISABLED_FixedVsLookup) {
  B::Field f;
  auto words = keccak_chi();
  std::vector<BooleanSkipLookupReference::Word> old;
  for (auto v : words)
    old.push_back({v.a, v.b, v.c});
  for (unsigned width : {8u, 16u, 32u}) {
    B fixed(f, width);
    BooleanSkipLookupReference reference(f, width);
    for (unsigned trial = 0; trial < 8; ++trial)
      for (unsigned order = 0; order < 2; ++order) {
        bool use_fixed = ((trial + order) % 2) == 0;
        auto ts = transcript(width, trial, draw_seed());
        double skip, bind, sumcheck;
        auto start = std::chrono::steady_clock::now();
        if (use_fixed) {
          B::Stats s;
          auto p = fixed.prove(words, *ts, s);
          skip = s.skip;
          bind = s.bind;
          sumcheck = s.sumcheck;
        } else {
          BooleanSkipLookupReference::Stats s;
          auto p = reference.prove(old, *ts, s);
          skip = s.skip;
          bind = s.bind;
          sumcheck = s.sumcheck;
        }
        printf("SKIP_ACCESS fixed=%d width=%u trial=%u total=%.6f skip=%.6f "
               "bind=%.6f sumcheck=%.6f\n",
               use_fixed, width, trial,
               std::chrono::duration<double, std::milli>(
                   std::chrono::steady_clock::now() - start)
                   .count(),
               skip, bind, sumcheck);
        fflush(stdout);
      }
  }
}
TEST(BooleanSkip, DISABLED_Bench) {
  B::Field f;
  auto words = keccak_chi();
  ASSERT_EQ(words.size(), 6000u);
  std::vector<std::unique_ptr<B>> reducers;
  for (unsigned w : {1u, 8u, 16u, 32u, 64u}) {
    auto start = std::chrono::steady_clock::now();
    reducers.push_back(std::make_unique<B>(f, w));
    printf("SKIP_SETUP width=%u ms=%.6f\n", w,
           std::chrono::duration<double, std::milli>(
               std::chrono::steady_clock::now() - start)
               .count());
  }
  for (unsigned trial = 0; trial < 10; ++trial)
    for (unsigned j = 0; j < reducers.size(); ++j) {
      const B &b = *reducers[(j + trial) % reducers.size()];
      B::Stats stats;
      const Seed sigma = draw_seed();
      auto ts = transcript(b.width(), trial, sigma);
      auto start = std::chrono::steady_clock::now();
      auto proof = b.prove(words, *ts, stats);
      double total = std::chrono::duration<double, std::milli>(
                         std::chrono::steady_clock::now() - start)
                         .count();
      ASSERT_TRUE(
          verify(b, proof, words, trial, sigma)); // Deliberately outside prover timer.
      printf("SKIP_BENCH trial=%u width=%u rows=%zu total=%.6f weights=%.6f "
             "skip=%.6f bind=%.6f sumcheck=%.6f message_bytes=%zu\n",
             trial, b.width(), stats.rows, total, stats.weights, stats.skip,
             stats.bind, stats.sumcheck,
             (proof.skip.size() + 2 * proof.rounds.size() + 3) *
                 B::Field::kBytes);
      fflush(stdout);
    }
}
} // namespace
} // namespace proofs
