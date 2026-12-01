// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the mDL presentation relation of the V2 parameters, plain
// mdoc (mdoc.h) with the context's checks (mdoc_hash.h's MdocContext: the
// document type and the namespace), at list radius, with the cross-field
// equalities as the polynomial MAC and as the link in the exponent.
//
//   MdocPresentation.Selection        the V2 parameters' relation has the
//                                     context's two windows, the ROM
//                                     parameters' none
//   MdocPresentation.Honest           the vector proves with its document
//                                     type and namespace under both forms;
//                                     one seed gives one proof on this
//                                     thread and on the pool; the
//                                     verifier's statement
//                                     (presentation_statement) is the
//                                     vector's
//   MdocPresentation.WrongDocumentType
//                                     another document type is rejected in
//                                     each place it is used: in the context
//                                     alone (the MSO's docType entry), in
//                                     the device's digest alone (the
//                                     device's signature), and in both (the
//                                     verifier's statement)
//   MdocPresentation.DeviceDigestIsTheVerifiers
//                                     the relation does not compute e2: a
//                                     device signature on the digest of
//                                     another document type is accepted
//                                     against that digest, and rejected
//                                     against the verifier's statement
//   MdocPresentation.SignatureRange   a device signature encoded with
//                                     s + n has an accepted proof when the
//                                     witness is built without the input
//                                     check, and the V2 parameters' prover
//                                     refuses it, and an absent signature
//   MdocPresentation.LaterNamespaceDigest
//                                     a signed MSO of two namespaces, the
//                                     public one first, and the digest in
//                                     the other's map, is rejected
//   MdocPresentation.WrongNamespace   another namespace is rejected

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <random>
#include <string>
#include <vector>

#include "gordiehowe/examples/mdoc/mdoc_fixture.h"
#include "gordiehowe/examples/mdoc/mdoc_mso_testing.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples::mdoc::full {
namespace {

using param_sets::V2Params;

static_assert(kPresentationChecks<V2Params>);
static_assert(!kPresentationChecks<param_sets::ROMParams>);

const Case &the_case() {
  static const Case *c = new Case(bench_case(3, 1));
  return *c;
}
// The vector's instance for the V2 parameters' relation.
const Instance &honest() {
  static const Instance *x =
      new Instance(instance_for<V2Params>(the_case()));
  return *x;
}
// The V2 parameters' relation at list radius, with the MAC (LINK false) or
// the link in the exponent.
Built &mdl(bool link) {
  static Built *b[2] = {nullptr, nullptr};
  if (b[link] == nullptr) {
    CompileProfile cp = compile_profile<V2Params>(true);
    cp.exponent_link = link;
    b[link] = new Built(build(list_h_profile<V2Params>(),
                              list_a_profile<V2Params>(), 1,
                              examples::mdoc::kBlocks, true, {}, &cp,
                              checks_for<V2Params>(honest().statement)));
  }
  return *b[link];
}

bool accepts(const Built &b, const examples::mdoc::MdocStatementData &st,
             const examples::mdoc::MdocData &data,
             std::string *why = nullptr) {
  auto prep = b.c->prepare(b.sys->statement(st));
  Sys::ProveOptions opt;
  opt.require_satisfied = false;
  SecureRandomEngine rng;
  try {
    return prep.verify(prep.prove(b.sys->witness(data), rng, opt));
  } catch (const std::exception &e) {
    if (why != nullptr) *why = e.what();
    return false;
  }
}

std::vector<uint8_t> transcript() {
  const MdocTests &t = mdoc_tests[the_case().doc];
  return std::vector<uint8_t>(t.transcript, t.transcript + t.transcript_size);
}
// The verifier's statement for the document type DOC_TYPE and the
// namespace NAME_SPACE.
examples::mdoc::MdocStatementData verifier_statement(
    const std::vector<uint8_t> &doc_type,
    const std::vector<uint8_t> &name_space) {
  const auto &st = honest().statement;
  return examples::mdoc::presentation_statement(
      st.now, st.attributes, st.issuer_x, st.issuer_y, transcript(), doc_type,
      name_space);
}
// T with its last byte changed: another text of the same length.
std::vector<uint8_t> other(std::vector<uint8_t> t) {
  t.back() ^= 0x01;
  return t;
}

TEST(MdocPresentation, Selection) {
  const auto &st = honest().statement;
  EXPECT_EQ(checks_for<V2Params>(st).windows(), 2u);
  EXPECT_EQ(checks_for<V2Params>(st).walk_steps, examples::mdoc::kWalkSteps);
  EXPECT_EQ(checks_for<param_sets::ROMParams>(st).windows(), 0u);
  EXPECT_EQ(checks_for<param_sets::ROMParams>(st).walk_steps, 0u);
  EXPECT_EQ(std::string(st.doc_type.begin(), st.doc_type.end()),
            "org.iso.18013.5.1.mDL");
  EXPECT_EQ(std::string(st.name_space.begin(), st.name_space.end()),
            "org.iso.18013.5.1");
  EXPECT_EQ(honest().data.hash.offsets.size(),
            examples::mdoc::kFixedWindows + 1 + 2);
  EXPECT_EQ(instance_for<param_sets::ROMParams>(the_case())
                .data.hash.offsets.size(),
            examples::mdoc::kFixedWindows + 1);
}

TEST(MdocPresentation, Honest) {
  const Instance &x = honest();
  // The verifier's statement, computed from the transcript, the document
  // type and the namespace, is the vector's.
  const auto vs = verifier_statement(x.statement.doc_type,
                                     x.statement.name_space);
  EXPECT_EQ(vs.e2, x.statement.e2);
  for (const bool link : {false, true}) {
    Built &b = mdl(link);
    auto prep = b.c->prepare(b.sys->statement(vs));
    for (const bool multi : {false, true}) {
      Sys::ProveOptions opt;
      opt.multithreaded = multi;
      SecureRandomEngine rng;
      const auto proof = prep.prove(b.sys->witness(x.data), rng, opt);
      EXPECT_TRUE(prep.verify(proof)) << "link " << link;
      EXPECT_TRUE(prep.verify(proof, nullptr, /*multithreaded=*/true));
      auto bad = proof;
      bad[bad.size() / 2] ^= 4;
      EXPECT_FALSE(prep.verify(bad));
    }
    // One seed, one proof, on this thread and on the pool.
    std::vector<std::vector<uint8_t>> proofs;
    for (const bool multi : {false, true}) {
      Sys::ProveOptions opt;
      opt.multithreaded = multi;
      opt.serial_commitments = true;
      threads_testing::SeededEngine rng(7);
      proofs.push_back(prep.prove(b.sys->witness(x.data), rng, opt));
    }
    EXPECT_TRUE(proofs[0] == proofs[1]) << "serial and pool proofs, link "
                                        << link;
  }
}

TEST(MdocPresentation, WrongDocumentType) {
  const Instance &x = honest();
  const std::vector<uint8_t> wrong = other(x.statement.doc_type);
  for (const bool link : {false, true}) {
    Built &b = mdl(link);
    std::string why;
    ASSERT_TRUE(accepts(b, x.statement, x.data, &why)) << why;
    // In the context alone: e2 is the right document type's, so the
    // device's signature holds, and the MSO's docType entry does not match.
    {
      auto st = x.statement;
      st.doc_type = wrong;
      EXPECT_FALSE(accepts(b, st, x.data)) << "context, link " << link;
    }
    // In the device's digest alone: the context matches the MSO, and the
    // device's signature is on another digest.
    {
      auto st = x.statement;
      st.e2 = examples::mdoc::device_digest(transcript(), wrong);
      EXPECT_NE(st.e2, x.statement.e2);
      EXPECT_FALSE(accepts(b, st, x.data)) << "digest, link " << link;
    }
    // The verifier's statement for the wrong document type: both.
    EXPECT_FALSE(
        accepts(b, verifier_statement(wrong, x.statement.name_space), x.data))
        << "verifier, link " << link;
  }
}

// e2 is a statement value, which the relation does not compute: a device
// that signs the digest of another document type (the MSO re-signed under
// keys the test holds) has an accepted proof against the statement with
// that digest and the MSO's document type. The verifier's statement, whose
// digest is computed from the document type its context carries, rejects
// it for either document type.
TEST(MdocPresentation, DeviceDigestIsTheVerifiers) {
  Built &b = mdl(false);
  std::mt19937_64 g(977);
  const Instance &x = honest();
  const std::vector<uint8_t> wrong = other(x.statement.doc_type);
  Instance y = x;
  y.statement.e2 = examples::mdoc::device_digest(transcript(), wrong);
  y = resigned(y, agreeing(g), g);
  std::string why;
  EXPECT_TRUE(accepts(b, y.statement, y.data, &why))
      << "the relation alone: " << why;
  for (const auto &doc_type : {x.statement.doc_type, wrong}) {
    auto vs = verifier_statement(doc_type, x.statement.name_space);
    vs.issuer_x = y.statement.issuer_x;
    vs.issuer_y = y.statement.issuer_y;
    EXPECT_FALSE(accepts(b, vs, y.data))
        << "the verifier's statement, document type "
        << std::string(doc_type.begin(), doc_type.end());
  }
}

// The device's signature (r, s) with s below 2^64 on a digest chosen for
// it (e2 = s k - r d mod n, the device key d and the nonce k the test's),
// encoded as (r, s + n): ECDSA verification rejects the encoding. The
// relation commits the digits of s^-1 mod n, the same for s and s + n, so
// the witness built without the input check has an accepted proof (as
// every parameter set's relation accepted it); the V2 parameters' prover
// refuses the signature (MdocChecks::signature_range). An absent signature
// (zero r and s) is refused the same way.
TEST(MdocPresentation, SignatureRange) {
  Built &b = mdl(false);
  EXPECT_TRUE(b.sys->checks.signature_range);
  EXPECT_FALSE(checks_for<param_sets::ROMParams>(honest().statement)
                   .signature_range);
  std::mt19937_64 g(4099);
  const Resign r = agreeing(g);
  Instance y = resigned(honest(), r, g);
  const auto &fn = p256_scalar;
  const Limbs k = random_scalar(g);
  const Limbs s = {0x51c07, 0, 0, 0};
  const auto rr = fn.to_montgomery(
      p256_base.from_montgomery(gmult(k).x));
  const auto e2 =
      fn.subf(fn.mulf(fn.to_montgomery(Fp256Nat(s)),
                      fn.to_montgomery(Fp256Nat(k))),
              fn.mulf(rr, fn.to_montgomery(Fp256Nat(r.device_d))));
  y.statement.e2 = limbs_of(fn.from_montgomery(e2));
  const std::vector<uint8_t> rb = be(limbs_of(fn.from_montgomery(rr)));
  auto sig_with = [&rb](const Limbs &sv) {
    std::vector<uint8_t> sig = rb;
    const auto sb = be(sv);
    sig.insert(sig.end(), sb.begin(), sb.end());
    return sig;
  };
  auto proves = [&](const Instance &x, bool checked) {
    auto prep = b.c->prepare(b.sys->statement(x.statement));
    SecureRandomEngine rng;
    return prep.verify(prep.prove(
        checked ? b.sys->witness(x.data) : b.sys->witness_unchecked(x.data),
        rng));
  };
  // (r, s): in range, accepted.
  y.data.device_sig = sig_with(s);
  ASSERT_TRUE(examples::mdoc::signatures::signature_in_range(
      y.data.device_sig));
  EXPECT_TRUE(proves(y, true));
  // (r, s + n): out of range.
  Limbs sn = s;
  {
    const Limbs &n = examples::mdoc::p256_sm::kOrder;
    unsigned __int128 carry = 0;
    for (size_t i = 0; i < 4; ++i) {
      carry += (unsigned __int128)sn[i] + n[i];
      sn[i] = uint64_t(carry);
      carry >>= 64;
    }
  }
  Instance z = y;
  z.data.device_sig = sig_with(sn);
  EXPECT_FALSE(examples::mdoc::signatures::signature_in_range(
      z.data.device_sig));
  EXPECT_TRUE(proves(z, false)) << "the relation holds no s";
  GTEST_FLAG_SET(death_test_style, "threadsafe");
  const examples::mdoc::MdocChecks checks = b.sys->checks;
  EXPECT_DEATH((void)examples::mdoc::mdoc_witness(z.data, checks),
               "r or s is not in");
  Instance absent = y;
  std::fill(absent.data.device_sig.begin(), absent.data.device_sig.end(), 0);
  EXPECT_DEATH((void)examples::mdoc::mdoc_witness(absent.data, checks),
               "r or s is not in");
}

// An MSO with two namespaces, the public one first, signed by an issuer
// key the test holds, and the disclosed attribute's digest in the map of
// the other namespace (mdoc_mso_testing.h): rejected, the walk
// (mdoc_digest_walk.h) cannot pass the other namespace's key. The control,
// its digest in the public namespace's map, is accepted.
TEST(MdocPresentation, LaterNamespaceDigest) {
  Built &b = mdl(false);
  namespace mt = examples::mdoc::mso_testing;
  const std::string target(honest().statement.name_space.begin(),
                           honest().statement.name_space.end());
  for (const bool in_target : {true, false}) {
    std::mt19937_64 g(5501);
    Instance x = instance_of(the_case());
    mt::set_two_namespaces(x.data.hash, target, "org.iso.18013.5.1.aamva",
                           /*target_first=*/true, in_target);
    x = located(resigned(x, agreeing(g), g), b.sys->checks);
    std::string why;
    EXPECT_EQ(accepts(b, x.statement, x.data, &why), in_target)
        << "the digest in the " << (in_target ? "target" : "other")
        << " namespace's map: " << why;
  }
}

TEST(MdocPresentation, WrongNamespace) {
  const Instance &x = honest();
  for (const bool link : {false, true}) {
    Built &b = mdl(link);
    EXPECT_FALSE(accepts(
        b, verifier_statement(x.statement.doc_type,
                              other(x.statement.name_space)),
        x.data))
        << "link " << link;
  }
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::mdoc::full
