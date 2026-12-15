// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// SQIsign's parameter set for sigpop_bench: the proof of possession of
// sqisign.h (Pop) at the level-1 set p324_3.

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/schemes.h"
#include "gordiehowe/examples/sqisign/sqisign.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {
template <bool kNative>
Scheme sqisign_scheme() {
  Scheme s;
  s.name = kNative ? "sqisign-1" : "sqisign-1-emulated";
  s.family = "sqisign";
  s.fixture = "sqisign_p324_3.bin";
  s.level = 1;
  s.in_table = kNative;
  // Native compilation peaks near 2 GB. Leave room for the toolchain.
  s.memory_gb = kNative ? 4 : 24;
  s.run = [name = s.name](const std::string &profile, Message mode,
                          const Fixture &fx, const Options &o) {
    if (!sqisign::verify(fx.pk, fx.msg, fx.sig))
      throw std::runtime_error(
          "sqisign-1: the host verifier rejects the fixture");
    Options opts = o;
    if (o.check) {
      // The reference accepts some single-bit changes of a signature (bit
      // 197 of the matrix entries 01, 10 and 11), so the changed
      // signatures here are ones it rejects: the harness's own four
      // positions (the auxiliary curve twice, the matrix entry 00 and the
      // hint of the challenge curve), and two more. The negated matrix
      // names the same kernel and only the normalization test rejects it;
      // a changed hint of the auxiliary curve names another basis.
      using sqisign::kFp2Bytes;
      using sqisign::kResponseBytes;
      using sqisign::Scalar;
      const auto other = flipped(fx.sig, 8 * kFp2Bytes + 8 * kResponseBytes + 197);
      if (sqisign::verify(fx.pk, fx.msg, other))
        opts.valid_signatures.push_back(other);
      ByteVec negated = fx.sig;
      const Scalar top = Scalar::pow2(sqisign::kResponseTorsion);
      for (size_t k = 0; k < 4; ++k) {
        uint8_t *at = negated.data() + kFp2Bytes + k * kResponseBytes;
        const Scalar e = Scalar::from_bytes(at, kResponseBytes);
        const Scalar n = e.is_zero() ? e : top.sub(e);
        for (size_t i = 0; i < kResponseBytes; ++i)
          at[i] = uint8_t(n.w[i / 8] >> (8 * (i % 8)));
      }
      const ByteVec hint = flipped(fx.sig, 8 * (fx.sig.size() - 2) + 2);
      for (const ByteVec &bad : {negated, hint}) {
        if (sqisign::verify(fx.pk, fx.msg, bad))
          throw std::runtime_error(
              "sqisign-1: the host accepts a changed signature");
        opts.invalid_signatures.push_back(bad);
      }
      const size_t sb = 8 * fx.sig.size();
      for (size_t at : {size_t{0}, sb / 3, sb / 2, sb - 1})
        if (sqisign::verify(fx.pk, fx.msg, flipped(fx.sig, at)))
          throw std::runtime_error(
              "sqisign-1: the host accepts one of the harness's changes");
    }
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      return measure<P>(name, mode, fx, opts, [&] {
        return std::make_unique<sqisign::Pop<P, kNative>>(mode, fx.msg.size());
      });
    });
  };
  return s;
}
}  // namespace

std::vector<Scheme> sqisign_schemes() {
  return {sqisign_scheme<true>(), sqisign_scheme<false>()};
}

}  // namespace proofs::gordiehowe::examples::sigpop
