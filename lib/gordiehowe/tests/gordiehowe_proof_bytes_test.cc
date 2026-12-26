// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: a serialized proof's bytes by component
// (proof_bytes.h), on a system of two domains with one MAC equality (a
// late message) at the ROM fields (GF(2^128) and Goldilocks^2):
//   - the components sum to the proof's length, and the domains' sections
//     are ProveOptions::domain_bytes';
//   - each component whose size the plan fixes has that size: the seed, the
//     late messages, the roots, the batches' messages, the three tests'
//     responses, the salts and the path's count; the opened columns and the
//     path lie in the ranges the plan allows;
//   - the components lie where the breakdown says: a proof with the first
//     byte of any component changed is rejected;
//   - the GH_PROOF_BYTES line carries the same numbers, and the proof_bytes
//     diagnostic switch prints it once per proof.

#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gf2k/gf2_128.h"
#include "gf2k/lch14_reed_solomon.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/instances.h"
#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/system.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"
#include "util/diagnostics.h"

namespace proofs::gordiehowe {
namespace {

using P = param_sets::ROMParams;
using HF = P::HashField;
using AF = P::EmulatedField;
using Hash = P::ProtocolHash;
using Sys = ConstraintSystem<Hash, HF, AF>;

// X_H: N Bit cells of H with two committed expressions of them; X_A: Bit
// advice of A copying them; one equality between the two.
struct MacSys {
  using HV = std::vector<HF::Elt>;
  using AV = std::vector<AF::Elt>;
  HF hf;
  AF af;
  LCH14ReedSolomonFactory<HF> rsh{hf};
  BasicFpReedSolomon<AF> rsa{af};
  Sys cs{"gh-proof-bytes"};
  Ref<HF, Bit, Committed> xh;
  Ref<AF, Bit, Committed> xa;
  size_t len;
  std::unique_ptr<Sys::Compiled> c;
  explicit MacSys(size_t n) : len(n) {
    auto &H = cs.domain(examples::domain_profile<P>(hf, rsh), "H");
    auto &A = cs.domain(examples::domain_profile<P>(af, rsa.factory()), "A");
    xh = H.priv(Bit{}, "xh", n);
    H.priv("lin", xh + xh.rotate(1, 0));
    H.priv("quad", xh & xh.rotate(3, 0));
    const AF *pa = &af;
    const HF *ph = &hf;
    xa = A.priv(Bit{}, "xa", n, depends_on(xh), [pa, ph](const HV &b) {
      AV out;
      for (const auto &x : b)
        out.push_back(x == ph->one() ? pa->one() : pa->zero());
      return out;
    });
    assert_same_bits(xh, xa);
    CompileProfile cp;
    cp.name = "gh-proof-bytes-test";
    MacBasis b;
    b.w = P::Mac::kBits;
    for (auto t : P::Mac::kTaps) b.taps.push_back(unsigned(t));
    cp.mac_bases = {b};
    c = compile(cs, cp);
  }
  Sys::Assignment witness() const {
    HV v;
    for (size_t i = 0; i < len; ++i)
      v.push_back((i * 37) % 5 < 2 ? hf.one() : hf.zero());
    Sys::Assignment w;
    w.set(xh, v);
    return w;
  }
};

// Whether PREP rejects PROOF (a parse failure may throw).
template <class Prep>
bool rejects(const Prep &prep, const std::vector<uint8_t> &proof) {
  try {
    return !prep.verify(proof);
  } catch (const std::runtime_error &) {
    return true;
  }
}

TEST(GordieHoweProofBytes, ComponentsSumToTheProof) {
  const MacSys m(512);
  const auto &c = *m.c;
  const auto prep = c.prepare({});
  SecureRandomEngine rng;
  Sys::ProveOptions opt;
  std::vector<size_t> sections;
  ProofBytes pb;
  opt.domain_bytes = &sections;
  opt.proof_bytes = &pb;
  const std::vector<uint8_t> proof = prep.prove(m.witness(), rng, opt);
  ASSERT_TRUE(prep.verify(proof));

  const size_t k = Hash::kDigestSize;
  EXPECT_EQ(pb.bytes, proof.size());
  EXPECT_EQ(pb.total(), proof.size());
  EXPECT_EQ(pb.seed, k);
  // The late messages: the plan's, all in phases 1 and later, and the MAC's
  // tag among them.
  size_t late = 0;
  for (size_t x : c.messages()) late += c.message_bytes(x);
  EXPECT_GT(late, 0u);
  EXPECT_EQ(pb.late_total(), late);
  ASSERT_EQ(pb.late.size(), c.phases() + 1);
  EXPECT_EQ(pb.late[0], 0u);

  // The components in the proof's order, as (name, offset, length).
  struct Part {
    std::string name;
    size_t offset, length;
  };
  std::vector<Part> parts;
  size_t at = 0;
  auto part = [&](const std::string &name, size_t n) {
    parts.push_back({name, at, n});
    at += n;
  };
  part("seed", pb.seed);
  part("grind", pb.grind_total());
  part("late", pb.late_total());

  ASSERT_EQ(pb.domains.size(), c.num_domains());
  ASSERT_EQ(sections.size(), c.num_domains());
  for (size_t d = 0; d < c.num_domains(); ++d) {
    const DomainProofBytes &db = pb.domains[d];
    const ZkProofBytes &z = db.zk;
    const DomainPlan p = c.compiled_domain(d).plan();
    const size_t fb = p.field_bytes;
    SCOPED_TRACE("domain " + db.name);
    EXPECT_EQ(db.name, c.domain(d).name);
    EXPECT_EQ(db.total(), sections[d]);
    size_t batch = 0;
    for (size_t b : c.compiled_domain(d).batch_message_bytes()) batch += b;
    EXPECT_EQ(db.batch, batch);
    EXPECT_EQ(z.root, k);
    EXPECT_EQ(z.sumcheck % fb, 0u);
    EXPECT_EQ(z.packed_m % fb, 0u);
    EXPECT_EQ(z.extension_m % fb, 0u);
    // The responses' lengths: k per low-degree repetition, 2k - 1, and
    // the quadratic response without its zero witness part, r and k - 1.
    ASSERT_TRUE(p.list_radius);
    EXPECT_EQ(z.y_ldt, p.ldt_reps * p.k * fb);
    EXPECT_EQ(z.y_dot, (2 * p.k - 1) * fb);
    EXPECT_EQ(z.y_quad_0, p.r * fb);
    EXPECT_EQ(z.y_quad_2, (p.k - 1) * fb);
    // One salt of two digests per opened leaf.
    EXPECT_EQ(z.nonces, p.t * 2 * k);
    // The opened columns: nrow elements each, a prefix row's at its
    // subfield's width or the field's, in runs with 4-byte lengths.
    EXPECT_LE(z.columns, p.nrow * p.t * fb);
    EXPECT_GT(z.columns, 0u);
    EXPECT_GE(z.column_runs, 4u);
    EXPECT_EQ(z.column_runs % 4, 0u);
    // The path: its count, then at least one digest per opened leaf (the
    // verifier's lower bound) and at most a full path each.
    EXPECT_EQ(z.path_count, 4u);
    EXPECT_EQ(z.path % k, 0u);
    EXPECT_GE(z.path, p.t * k);
    size_t depth = 0;
    while ((size_t{1} << depth) < p.N) ++depth;
    EXPECT_LE(z.path, p.t * depth * k);

    part(db.name + ".batch", db.batch);
    part(db.name + ".root", z.root);
    part(db.name + ".gkr", z.sumcheck);
    part(db.name + ".stage", z.packed_m);
    part(db.name + ".root_m", z.extension_m);
    part(db.name + ".ldt", z.y_ldt);
    part(db.name + ".linear", z.y_dot);
    part(db.name + ".quad0", z.y_quad_0);
    part(db.name + ".quad2", z.y_quad_2);
    EXPECT_EQ(z.grind, 0u);
    part(db.name + ".grind", z.grind);
    part(db.name + ".salts", z.nonces);
    // The columns' elements and run lengths interleave: one part.
    part(db.name + ".columns", z.columns + z.column_runs);
    part(db.name + ".path_count", z.path_count);
    part(db.name + ".path", z.path);
  }
  EXPECT_EQ(at, proof.size());

  // Each component is where the breakdown puts it: the proof with the
  // component's first byte changed is rejected. (The seed keys every
  // challenge; a salt enters its leaf; a run length or the path's count
  // changes the parse.)
  for (const Part &q : parts) {
    if (q.length == 0) continue;
    auto bad = proof;
    bad[q.offset] ^= 0x01;
    EXPECT_TRUE(rejects(prep, bad)) << q.name << " at " << q.offset;
  }
}

TEST(GordieHoweProofBytes, LineAndDiagnosticSwitch) {
  const MacSys m(512);
  const auto prep = m.c->prepare({});
  SecureRandomEngine rng;
  Sys::ProveOptions opt;
  ProofBytes pb;
  opt.proof_bytes = &pb;

  // Off: the prover prints nothing.
  ::testing::internal::CaptureStdout();
  const auto proof = prep.prove(m.witness(), rng, opt);
  EXPECT_EQ(::testing::internal::GetCapturedStdout().find("GH_PROOF_BYTES"),
            std::string::npos);

  const std::string line = pb.line();
  auto has = [&](const std::string &term) {
    return (line + " ").find(" " + term + " ") != std::string::npos;
  };
  EXPECT_EQ(line.rfind("GH_PROOF_BYTES bytes=" + std::to_string(proof.size()) +
                           " seed=32 grind=0 late=",
                       0),
            0u)
      << line;
  EXPECT_TRUE(has("other=0")) << line;
  EXPECT_TRUE(has("late_p1=" + std::to_string(pb.late.at(1)))) << line;
  for (const DomainProofBytes &d : pb.domains) {
    EXPECT_TRUE(has(d.name + "_bytes=" + std::to_string(d.total()))) << line;
    EXPECT_TRUE(has(d.name + "_root=32")) << line;
    EXPECT_TRUE(has(d.name + "_linear=" + std::to_string(d.zk.y_dot))) << line;
    EXPECT_TRUE(has(d.name + "_path_count=4")) << line;
  }
  // Every term is KEY=NUMBER, and the terms after bytes and other sum to
  // bytes when the totals (grind, late, <D>_bytes) are left out.
  size_t sum = 0, bytes = 0;
  size_t pos = line.find(' ');
  while (pos != std::string::npos) {
    const size_t end = line.find(' ', pos + 1);
    const std::string term = line.substr(
        pos + 1, end == std::string::npos ? std::string::npos : end - pos - 1);
    const size_t eq = term.find('=');
    ASSERT_NE(eq, std::string::npos) << term;
    const std::string key = term.substr(0, eq);
    const size_t v = std::stoull(term.substr(eq + 1));
    const bool total = key == "late" || key == "grind" ||
                       (key.size() > 6 &&
                        key.compare(key.size() - 6, 6, "_bytes") == 0);
    if (key == "bytes")
      bytes = v;
    else if (!total)
      sum += v;
    pos = end;
  }
  EXPECT_EQ(bytes, proof.size());
  EXPECT_EQ(sum, proof.size());

#if PROOFS_DIAGNOSTICS
  // On: one line per proof, the proof's.
  const diagnostics::Options before = diagnostics::options();
  diagnostics::Options on = before;
  on.proof_bytes = true;
  diagnostics::set(on);
  ProofBytes pb2;
  opt.proof_bytes = &pb2;
  ::testing::internal::CaptureStdout();
  prep.prove(m.witness(), rng, opt);
  const std::string printed = ::testing::internal::GetCapturedStdout();
  diagnostics::set(before);
  EXPECT_NE(printed.find(pb2.line() + "\n"), std::string::npos) << printed;
  EXPECT_EQ(printed.find("GH_PROOF_BYTES"), printed.rfind("GH_PROOF_BYTES"));
#endif
}

}  // namespace
}  // namespace proofs::gordiehowe
