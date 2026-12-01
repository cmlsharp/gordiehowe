// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the selector-free claim of the masked zerocheck's
// multilinear rounds (compiler/field_skip.h's MaskedFieldSkip::
// selector_free) against the prefixed claim, over the prime field of 12289
// elements, where a round's challenge falls on the root of that round's
// factor eq(rho_i, .) once in 12289 transcripts. The transcripts are
// searched, by a counter in the proof seed, for ones with a round at such a
// root:
//   - a false statement proved by the honest prover's steps (every round
//     message is the true round polynomial of a table that violates the
//     relation): the prefixed claim's terminal row holds at a root of any
//     round, the selector-free claim's does not;
//   - a true statement with the last round's message changed, and a root
//     at a round before it: the prefixed row holds, the selector-free row
//     does not;
//   - a true statement unchanged: both rows hold, at a root as elsewhere;
//   - without a root the two rows hold or fail together (the prefixed row
//     is the selector-free row times the product of the factors);
// with and without the univariate skip, with the linear terminal and with
// product cells.

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <random>
#include <string>
#include <vector>

#include "algebra/fp.h"
#include "gordiehowe/compiler/field_skip.h"
#include "random/transcript.h"
#include "util/crypto.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

using compiler::FieldRelation;
using compiler::FieldSkipOperands;
using compiler::MaskedFieldSkip;

using F = Fp<1>;
using E = F::Elt;
using Skip = MaskedFieldSkip<F>;
using Ts = BasicTranscript<SHA256>;

constexpr uint64_t kQ = 12289;

// A transcript whose proof seed holds the counter TRIAL.
Ts transcript(uint64_t trial) {
  static const uint8_t kLabel[] = "selector-free";
  BasicProofSeed<SHA256> seed;
  std::memset(seed.bytes, 0, sizeof(seed.bytes));
  std::memcpy(seed.bytes, &trial, sizeof(trial));
  return Ts(kLabel, sizeof(kLabel) - 1, seed);
}

// Field elements from a seeded generator (the pads).
struct Pads {
  std::mt19937_64 g;
  E elt(const F &f) { return f.of_scalar(g() % kQ); }
};

// x0 x1 - x2.
FieldRelation<F> product(const F &f) {
  FieldRelation<F> rel;
  rel.name = "product";
  rel.operands = 3;
  rel.monomials = {{f.one(), {0, 1}}, {f.mone(), {2}}};
  return rel;
}

// N instances of the relation; instance BAD (when below N) violates it.
std::vector<std::vector<E>> operands(const F &f, size_t n, size_t bad) {
  std::mt19937_64 g(11);
  std::vector<std::vector<E>> ops(n);
  for (size_t t = 0; t < n; ++t) {
    const E x = f.of_scalar(g() % kQ), y = f.of_scalar(g() % kQ);
    E z = f.mulf(x, y);
    if (t == bad) f.add(z, f.one());
    ops[t] = {x, y, z};
  }
  return ops;
}

// 1 - rho - x + 2 rho x.
E eq(const F &f, const E &rho, const E &x) {
  const E rx = f.mulf(rho, x);
  return f.addf(f.subf(f.subf(f.one(), rho), x), f.addf(rx, rx));
}

// Whether the terminal check row of CTX (its first row) holds on PADS.
bool row_holds(const F &f, const Skip::Context &ctx,
               const std::vector<E> &pads) {
  E lhs = f.zero();
  for (const auto &t : ctx.a)
    if (t.c == 0) f.add(lhs, f.mulf(t.k, pads[t.w]));
  return lhs == ctx.b[0];
}

// One transcript: the prover's proof of OPS under the counter TRIAL, the
// change TAMPER to it, and the two verifiers' terminal rows on the pads.
struct Outcome {
  // The first round whose challenge is the root of its eq factor, or -1.
  int root = -1;
  bool prefixed = false, selector_free = false;
};
template <class Tamper>
Outcome run(const F &f, const Skip &off, const Skip &on,
        const std::vector<std::vector<E>> &ops, uint64_t trial,
        Tamper &&tamper) {
  std::vector<E> pads(off.layout.count);
  Pads rng{std::mt19937_64(trial)};
  off.fill_pads(pads.data(), rng);
  Ts tp = transcript(trial);
  Skip::Proof proof = off.prove(ops, tp, pads.data());
  tamper(proof);
  Ts tr = transcript(trial);
  const std::vector<E> rho = off.draw_point(tr);
  Ts t0 = transcript(trial), t1 = transcript(trial);
  const auto c0 = off.rows_of(proof, t0, 0);
  const auto c1 = on.rows_of(proof, t1, 0);
  // The two verifiers read the same transcript.
  EXPECT_EQ(c0.s, c1.s);
  EXPECT_TRUE(c0.r == c1.r);
  EXPECT_EQ(c0.u, c1.u);
  Outcome out;
  for (size_t i = 0; i < rho.size(); ++i)
    if (out.root < 0 && eq(f, rho[i], c0.s[i]) == f.zero()) out.root = int(i);
  out.prefixed = row_holds(f, c0, pads);
  out.selector_free = row_holds(f, c1, pads);
  return out;
}

struct Case {
  unsigned width;
  bool linear;
};
const Case kCases[] = {{1, true}, {2, true}, {1, false}, {2, false}};
constexpr uint64_t kTrials = 400000;
constexpr size_t kLogs = 3;

std::string name(const Case &c) {
  return "width " + std::to_string(c.width) +
         (c.linear ? ", linear terminal" : ", product cells");
}

TEST(SelectorFree, FalseStatementAtAnEqRoot) {
  const F f("12289");
  for (const Case &c : kCases) {
    SCOPED_TRACE(name(c));
    const size_t n = (size_t(1) << kLogs) * c.width;
    Skip off(f, product(f), n, c.width, c.linear), on = off;
    on.selector_free = true;
    ASSERT_EQ(off.layout.logs, kLogs);
    ASSERT_EQ(off.linear, c.linear);
    const auto ops = operands(f, n, /*bad=*/5);
    size_t roots = 0, agree = 0;
    for (uint64_t trial = 0; trial < kTrials && roots < 6; ++trial) {
      const Outcome r = run(f, off, on, ops, trial, [](Skip::Proof &) {});
      if (r.root < 0) {
        // No factor vanishes: the rows hold or fail together.
        EXPECT_EQ(r.prefixed, r.selector_free) << "trial " << trial;
        ++agree;
        continue;
      }
      ++roots;
      // The prefixed claim is zero from the root's round on, and its row
      // reads 0 = 0; the selector-free claim still differs from Q at the
      // terminal operands.
      EXPECT_TRUE(r.prefixed) << "trial " << trial;
      EXPECT_FALSE(r.selector_free) << "trial " << trial;
    }
    EXPECT_EQ(roots, 6u);
    EXPECT_GT(agree, 0u);
  }
}

TEST(SelectorFree, TamperedRoundAfterAnEqRoot) {
  const F f("12289");
  for (const Case &c : kCases) {
    SCOPED_TRACE(name(c));
    const size_t n = (size_t(1) << kLogs) * c.width;
    Skip off(f, product(f), n, c.width, c.linear), on = off;
    on.selector_free = true;
    const auto ops = operands(f, n, /*bad=*/n);
    size_t before = 0;
    for (uint64_t trial = 0; trial < kTrials && before < 4; ++trial) {
      // The honest proof: both rows hold, at a root as elsewhere.
      const Outcome honest = run(f, off, on, ops, trial, [](Skip::Proof &) {});
      EXPECT_TRUE(honest.prefixed) << "trial " << trial;
      EXPECT_TRUE(honest.selector_free) << "trial " << trial;
      // The last round's first coefficient changed. The rounds before it
      // read the same transcript as the honest proof's.
      const Outcome bad = run(f, off, on, ops, trial, [&f](Skip::Proof &p) {
        f.add(p.rounds.back()[0], f.one());
      });
      if (bad.root < 0) {
        EXPECT_EQ(bad.prefixed, bad.selector_free) << "trial " << trial;
        continue;
      }
      if (bad.root >= int(kLogs) - 1) continue;
      ASSERT_EQ(bad.root, honest.root);
      ++before;
      // A root at a round before the changed one: the prefixed row is
      // 0 = 0 whatever follows.
      EXPECT_TRUE(bad.prefixed) << "trial " << trial;
      EXPECT_FALSE(bad.selector_free) << "trial " << trial;
    }
    EXPECT_EQ(before, 4u);
  }
}

}  // namespace
}  // namespace proofs::gordiehowe
