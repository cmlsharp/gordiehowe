// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the host's values of the ECDSA mDL (mdoc.h): the statement
// and the prover's data as the host holds them, and the functions that
// turn them into MdocStatement and MdocWitness.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_BUILDERS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_BUILDERS_H_

#include <algorithm>
#include <cstdint>
#include <vector>

#include "circuits/mdoc/mdoc_witness.h"
#include "ec/p256.h"
#include "gordiehowe/examples/mdoc/mdoc.h"
#include "gordiehowe/examples/mdoc/mdoc_hash_builders.h"
#include "gordiehowe/examples/p256/p256_ecdsa_witness.h"
#include "util/panic.h"

namespace proofs::gordiehowe::examples::mdoc::signatures {

// The statement value of a 256-bit integer: its 128-bit halves (lo, hi).
inline std::vector<Elt> halves(const Limbs &k) {
  return {fp().to_montgomery(Fp256Nat(Limbs{k[0], k[1], 0, 0})),
          fp().to_montgomery(Fp256Nat(Limbs{k[2], k[3], 0, 0}))};
}


// Whether the 32 big-endian bytes at B are an integer in [1, n - 1], n the
// order of P-256: an OR of the limbs and a borrow chain against n, with no
// branch on the bytes.
inline bool scalar_in_range(const uint8_t *b) {
  const Limbs k = host::be_limbs(b);
  const auto &n = examples::mdoc::p256_sm::kOrder;
  uint64_t any = 0, borrow = 0;
  for (size_t i = 0; i < 4; ++i) {
    any |= k[i];
    const unsigned __int128 d = (unsigned __int128)k[i] - n[i] - borrow;
    borrow = uint64_t(d >> 64) & 1;
  }
  // borrow: k < n.
  return (any != 0) & (borrow != 0);
}
// Whether the signature SIG (r || s, 64 big-endian bytes) has r and s in
// [1, n - 1], the range ECDSA verification (FIPS 186-5, 6.4.2 step 1)
// requires. The relation's witness holds r_int = x(X) and the digits of
// s^-1 mod n, which the generators compute from r mod n and s mod n: the
// committed values are the same for (r, s) and (r + n, s) or (r, s + n),
// so the range is a condition on the prover's input, checked here.
inline bool signature_in_range(const std::vector<uint8_t> &sig) {
  return sig.size() == 64 && scalar_in_range(sig.data()) &&
         scalar_in_range(sig.data() + 32);
}

}  // namespace proofs::gordiehowe::examples::mdoc::signatures

namespace proofs::gordiehowe::examples::mdoc {

// The statement's values as the host holds them: now (20 bytes), the
// requested attributes, the issuer key and the device's digest e2.
struct MdocStatementData {
  std::vector<uint8_t> now;
  std::vector<MdocAttributeStatement> attributes;
  examples::mdoc::p256_ecdsa::Elt issuer_x, issuer_y;
  examples::mdoc::p256_ecdsa::Limbs e2{};
  // The context: the document type's and the namespace's text. A relation
  // without the context's checks reads neither.
  std::vector<uint8_t> doc_type, name_space;
};
// The checks of a presentation relation for X's context: its texts'
// lengths, and the signatures' ranges.
inline MdocChecks checks_of(const MdocStatementData &x) {
  MdocChecks c = context_checks(x.doc_type.size(), x.name_space.size());
  c.signature_range = true;
  return c;
}

// The device's digest: SHA-256 of the COSE Sig_structure over
// DeviceAuthenticationBytes for the session transcript TRANSCRIPT and the
// document type DOC_TYPE (Longfellow's compute_transcript_hash), as a
// big-endian integer.
inline examples::mdoc::p256_ecdsa::Limbs device_digest(
    const std::vector<uint8_t> &transcript,
    const std::vector<uint8_t> &doc_type) {
  check(doc_type.size() < 256, "device_digest: the document type");
  const Fp256Nat e = compute_transcript_hash<Fp256Nat>(
      transcript.data(), transcript.size(), &doc_type);
  return {e.limb_[0], e.limb_[1], e.limb_[2], e.limb_[3]};
}
// The verifier's statement values of a presentation: the time NOW, the
// requested ATTRIBUTES, the issuer key, the session TRANSCRIPT, the
// document type DOC_TYPE and the namespace NAME_SPACE. The one document
// type is the context's (which the relation matches against the MSO's
// docType entry) and the device digest's.
inline MdocStatementData presentation_statement(
    const std::vector<uint8_t> &now,
    const std::vector<MdocAttributeStatement> &attributes,
    const examples::mdoc::p256_ecdsa::Elt &issuer_x,
    const examples::mdoc::p256_ecdsa::Elt &issuer_y,
    const std::vector<uint8_t> &transcript,
    const std::vector<uint8_t> &doc_type,
    const std::vector<uint8_t> &name_space) {
  MdocStatementData x;
  x.now = now;
  x.attributes = attributes;
  x.issuer_x = issuer_x;
  x.issuer_y = issuer_y;
  x.e2 = device_digest(transcript, doc_type);
  x.doc_type = doc_type;
  x.name_space = name_space;
  return x;
}
// The prover's values.
struct MdocData {
  MdocHashData hash;
  // 32 bytes, the MSO's digest
  std::vector<uint8_t> e;
  // r || s, 64 big-endian bytes
  std::vector<uint8_t> issuer_sig;
  // dpkx || dpky, 64 big-endian bytes
  std::vector<uint8_t> dpk;
  // r2 || s2
  std::vector<uint8_t> device_sig;
};

// The statement of X for a relation with CHECKS (none: v7's relation,
// whose statement has an empty context).
inline MdocStatement<Value> mdoc_statement(const MdocStatementData &x,
                                           const MdocChecks &checks = {}) {
  MdocStatement<Value> st{};
  set_hash_statement(st, x.now, x.attributes);
  set_context(st, checks, x.doc_type, x.name_space);
  st.issuer_pk = {x.issuer_x, x.issuer_y};
  const auto h = examples::mdoc::signatures::halves(x.e2);
  st.e2 = {h[0], h[1]};
  return st;
}
// The witness of D, its MSO the buffer after the prefix, for a relation
// with CHECKS: with its signature_range, a signature whose r or s is
// outside [1, n - 1] is refused.
inline MdocWitness<Value> mdoc_witness(const MdocData &d,
                                       const MdocChecks &checks = {}) {
  check(d.e.size() == 32 && d.issuer_sig.size() == 64 && d.dpk.size() == 64 &&
            d.device_sig.size() == 64,
        "mdoc_witness: e, a signature or the device key");
  // ECDSA's range of r and s, on the prover's input (signature_in_range).
  if (checks.signature_range)
    check(examples::mdoc::signatures::signature_in_range(d.issuer_sig) &&
              examples::mdoc::signatures::signature_in_range(d.device_sig),
          "mdoc_witness: a signature's r or s is not in [1, n - 1]");
  MdocWitness<Value> w{};
  check(d.hash.buffer.size() > kPrefixBytes, "mdoc_witness: the buffer");
  w.mso.resize(d.hash.buffer.size() - kPrefixBytes);
  set_hash_witness(w, d.hash);
  std::copy(d.e.begin(), d.e.end(), w.e.begin());
  std::copy(d.issuer_sig.begin(), d.issuer_sig.end(), w.issuer_sig.begin());
  std::copy(d.dpk.begin(), d.dpk.end(), w.dpk.begin());
  std::copy(d.device_sig.begin(), d.device_sig.end(), w.device_sig.begin());
  return w;
}

}  // namespace proofs::gordiehowe::examples::mdoc

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_BUILDERS_H_
