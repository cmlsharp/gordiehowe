// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the coding of the opened columns in a proof
// (zk/zk_proof.h's ColumnRuns), on a system of two domains at each
// parameter set. The V2 parameters' verifier takes the writer's encoding
// only (ProofFormat::canonical_columns); the ROM and QROM parameters' takes
// every encoding the published reader does.
//   - At every parameter set a proof's opened columns are the writer's
//     encoding of their values.
//   - Every other encoding of the same values tried here (two empty runs
//     before the first run, the whole opening as one full-field run, a run
//     split by an empty run of the other kind, a subfield value moved into
//     the neighbouring full-field run or into a full-field run of its own,
//     a whole subfield run at full width), spliced into a valid proof in
//     place of the writer's, is rejected at the V2 parameters and accepted
//     at their published siblings.
//   - The flag enters the system digest and is the compile profile's: a
//     system compiled with it and one without differ in their digests, and
//     the examples' compile profile sets it from the parameter set.
// zk/zk_column_runs_test.cc checks the canonical reader against every
// encoding of short sequences.

#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"
#include "util/readbuffer.h"
#include "zk/zk_proof.h"

namespace proofs::gordiehowe {
namespace {

using format_testing::Part;
using format_testing::TwoDomains;
using param_sets::QROMParams;
using param_sets::ROMParams;
using param_sets::V2Params;
using param_sets::V2QParams;

static_assert(!ROMParams::kFormat.canonical_columns);
static_assert(!QROMParams::kFormat.canonical_columns);
static_assert(V2Params::kFormat.canonical_columns);
static_assert(V2QParams::kFormat.canonical_columns);

constexpr size_t kMaxRun = size_t{1} << 24;

// The encoding of X in the runs RUNS (alternating, the first full-field).
template <class F>
std::vector<uint8_t> encode(const F &f, const std::vector<typename F::Elt> &x,
                            const std::vector<size_t> &runs) {
  std::vector<uint8_t> buf;
  size_t ci = 0;
  bool sub = false;
  for (size_t r : runs) {
    for (size_t i = 0, g = r; i < 4; ++i, g >>= 8)
      buf.push_back(static_cast<uint8_t>(g & 0xff));
    for (size_t i = ci; i < ci + r; ++i) {
      if (sub) {
        uint8_t tmp[F::kSubFieldBytes];
        f.to_bytes_subfield(tmp, x[i]);
        buf.insert(buf.end(), tmp, tmp + F::kSubFieldBytes);
      } else {
        uint8_t tmp[F::kBytes];
        f.to_bytes_field(tmp, x[i]);
        buf.insert(buf.end(), tmp, tmp + F::kBytes);
      }
    }
    ci += r;
    sub = !sub;
  }
  EXPECT_EQ(ci, x.size());
  return buf;
}

// The writer's runs of X: maximal runs by kind, the first full-field.
template <class F>
std::vector<size_t> writer_runs(const F &f,
                                const std::vector<typename F::Elt> &x) {
  std::vector<size_t> runs;
  size_t ci = 0;
  bool sub = false;
  while (ci < x.size()) {
    size_t r = 0;
    while (ci + r < x.size() && f.in_subfield(x[ci + r]) == sub) ++r;
    runs.push_back(r);
    ci += r;
    sub = !sub;
  }
  return runs;
}

// RUNS with the entries [at, at + n) replaced by WITH.
std::vector<size_t> spliced(std::vector<size_t> runs, size_t at, size_t n,
                            const std::vector<size_t> &with) {
  runs.erase(runs.begin() + at, runs.begin() + at + n);
  runs.insert(runs.begin() + at, with.begin(), with.end());
  return runs;
}

// Other encodings of X than the writer's, each with a name. Run j is a
// subfield run iff j is odd.
template <class F>
std::vector<std::pair<std::string, std::vector<uint8_t>>> variants(
    const F &f, const std::vector<typename F::Elt> &x) {
  const std::vector<size_t> w = writer_runs(f, x);
  std::vector<std::pair<std::string, std::vector<size_t>>> out;
  out.push_back({"two empty runs first", spliced(w, 0, 0, {0, 0})});
  if (w.size() > 1) out.push_back({"one full-field run", {x.size()}});
  for (size_t j = 0; j < w.size(); ++j) {
    const std::string at = " of run " + std::to_string(j);
    if (w[j] >= 2)
      out.push_back({"split" + at,
                     spliced(w, j, 1, {w[j] / 2, 0, w[j] - w[j] / 2})});
    if (j % 2 == 0) continue;
    // A subfield run: its first value at the end of the full-field run
    // before it, its last value at the start of the one after it (a new
    // one after the last run), a middle value in a full-field run of its
    // own, and the whole run at full width.
    if (w[j] >= 1) {
      out.push_back({"first value widened" + at,
                     spliced(w, j - 1, 2, {w[j - 1] + 1, w[j] - 1})});
      if (j + 1 < w.size())
        out.push_back({"last value widened" + at,
                       spliced(w, j, 2, {w[j] - 1, w[j + 1] + 1})});
      else
        out.push_back(
            {"last value widened" + at, spliced(w, j, 1, {w[j] - 1, 1})});
    }
    if (w[j] >= 3)
      out.push_back({"middle value widened" + at,
                     spliced(w, j, 1, {w[j] / 2, 1, w[j] - w[j] / 2 - 1})});
    if (w[j] >= 1) {
      if (j + 1 < w.size())
        out.push_back({"whole run widened" + at,
                       spliced(w, j - 1, 3, {w[j - 1] + w[j] + w[j + 1]})});
      else
        out.push_back(
            {"whole run widened" + at, spliced(w, j - 1, 2, {w[j - 1] + w[j]})});
    }
  }
  std::vector<std::pair<std::string, std::vector<uint8_t>>> enc;
  for (auto &[name, runs] : out) {
    // No run follows the last element.
    while (!runs.empty() && runs.back() == 0) runs.pop_back();
    enc.push_back({name, encode(f, x, runs)});
  }
  return enc;
}

// A proof of the two-domain system at P with each domain's opened columns
// re-encoded: accepted iff ACCEPTS.
template <class P>
void check_variants(bool accepts) {
  const TwoDomains<P> m(512);
  const auto &c = *m.c;
  const auto prep = c.prepare({});
  SecureRandomEngine rng;
  typename TwoDomains<P>::Sys::ProveOptions opt;
  ProofBytes pb;
  opt.proof_bytes = &pb;
  const std::vector<uint8_t> proof = prep.prove(m.witness(), rng, opt);
  ASSERT_TRUE(prep.verify(proof));
  const std::vector<Part> parts = format_testing::parts_of(pb);
  size_t tried = 0, subfield_variants = 0;
  for (size_t d = 0; d < c.num_domains(); ++d) {
    const std::string dn = c.domain(d).name;
    const Part &cols = format_testing::part_named(parts, dn + ".columns");
    const DomainPlan plan = c.compiled_domain(d).plan();
    const std::vector<uint8_t> region(proof.begin() + cols.offset,
                                      proof.begin() + cols.offset + cols.length);
    m.with_domain_field(dn, [&](const auto &f) {
      using F = std::decay_t<decltype(f)>;
      // The rows whose opened entries the proof holds: under the polynomial
      // opening test all but the rows fstar and u.
      const size_t sent_rows =
          plan.polynomial ? plan.nrow - plan.ldt_reps - 1 : plan.nrow;
      std::vector<typename F::Elt> x(plan.t * sent_rows, f.zero());
      ReadBuffer rb(region);
      ASSERT_TRUE(ColumnRuns<F>::read(x.data(), x.size(), f, rb, kMaxRun,
                                      ColumnCoding::kCanonical));
      ASSERT_EQ(rb.remaining(), 0u);
      // The proof holds the writer's encoding.
      std::vector<uint8_t> again;
      ColumnRuns<F>::write(x.data(), x.size(), f, again, kMaxRun);
      EXPECT_TRUE(again == region);
      EXPECT_TRUE(encode(f, x, writer_runs(f, x)) == region);
      for (const auto &[name, enc] : variants(f, x)) {
        SCOPED_TRACE(std::string(P::kId) + " domain " + dn + ": " + name);
        ASSERT_TRUE(enc != region);
        // The published reader takes it as the same values.
        std::vector<typename F::Elt> y(x.size(), f.zero());
        ReadBuffer rv(enc);
        ASSERT_TRUE(ColumnRuns<F>::read(y.data(), y.size(), f, rv, kMaxRun,
                                        ColumnCoding::kPublished));
        ASSERT_EQ(rv.remaining(), 0u);
        ASSERT_TRUE(y == x);
        std::vector<uint8_t> bad(proof.begin(), proof.begin() + cols.offset);
        bad.insert(bad.end(), enc.begin(), enc.end());
        bad.insert(bad.end(), proof.begin() + cols.offset + cols.length,
                   proof.end());
        EXPECT_EQ(!format_testing::rejects(prep, bad), accepts);
        ++tried;
        if (name.find("widened") != std::string::npos) ++subfield_variants;
      }
    });
  }
  // Both kinds of variant were tried: empty runs, and subfield values at
  // full width.
  EXPECT_GT(tried, subfield_variants);
  EXPECT_GT(subfield_variants, 0u);
}

TEST(ColumnCoding, PublishedParametersTakeEveryEncoding) {
  check_variants<ROMParams>(true);
  check_variants<QROMParams>(true);
}

TEST(ColumnCoding, V2ParametersTakeTheWritersOnly) {
  check_variants<V2Params>(false);
  check_variants<V2QParams>(false);
}

// The flag is the compile profile's, set from the parameter set, and
// enters the system digest.
TEST(ColumnCoding, FlagInProfileAndDigest) {
  EXPECT_FALSE(examples::mac_profile<ROMParams>("x").canonical_columns);
  EXPECT_FALSE(examples::mac_profile<QROMParams>("x").canonical_columns);
  EXPECT_TRUE(examples::mac_profile<V2Params>("x").canonical_columns);
  EXPECT_TRUE(examples::mac_profile<V2QParams>("x").canonical_columns);
  EXPECT_FALSE(CompileProfile{}.canonical_columns);

  // One profile with the flag and without it, nothing else changed.
  CompileProfile off = examples::mac_profile<ROMParams>("gh-coding-flag");
  CompileProfile on = off;
  on.canonical_columns = true;
  const TwoDomains<ROMParams> a(512, off), b(512, on);
  EXPECT_NE(a.c->digest(), b.c->digest());
  // Each system rejects the other's proofs.
  const auto pa = a.c->prepare({});
  const auto pv = b.c->prepare({});
  SecureRandomEngine rng;
  const auto proof_a = pa.prove(a.witness(), rng);
  const auto proof_b = pv.prove(b.witness(), rng);
  EXPECT_TRUE(pa.verify(proof_a));
  EXPECT_TRUE(pv.verify(proof_b));
  EXPECT_TRUE(format_testing::rejects(pv, proof_a));
  EXPECT_TRUE(format_testing::rejects(pa, proof_b));

  // A lowered system is not compiled again under the other format.
  TwoDomains<ROMParams> again(512, off);
  EXPECT_THROW(compile(again.cs, on), CompileError);
}

}  // namespace
}  // namespace proofs::gordiehowe
