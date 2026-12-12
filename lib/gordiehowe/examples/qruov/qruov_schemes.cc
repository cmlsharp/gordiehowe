// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The QR-UOV proofs of possession as sigpop_bench runs them (qruov.h).

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/qruov/qruov.h"
#include "gordiehowe/examples/sigpop/schemes.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {

Scheme qruov_scheme(const qruov::Params &set, const std::string &fixture,
                    unsigned level, bool in_table) {
  Scheme s;
  s.name = set.name;
  s.family = "qruov";
  s.fixture = fixture;
  s.level = level;
  s.in_table = in_table;
  s.run = [set](const std::string &profile, Message mode, const Fixture &fx,
                const Options &o) {
    if (!qruov::host::verify(set, fx.pk, fx.msg, fx.sig))
      throw std::runtime_error(std::string(set.name) +
                               ": the host verifier rejects the fixture");
    // The negated vector satisfies every equation and is not canonical:
    // only the sign rule rejects it. A vector with an element set to q is
    // refused by the parser.
    Options opts = o;
    if (o.check) {
      const size_t n = set.n();
      const qruov::host::Fq sv =
          qruov::host::unpack(fx.sig.data() + set.salt_bytes, n);
      auto with_vector = [&](const qruov::host::Fq &v) {
        ByteVec sig(fx.sig.begin(), fx.sig.begin() + set.salt_bytes);
        sig.resize(set.sig_bytes(), 0);
        for (size_t i = 0; i < 7 * n; ++i)
          sig[set.salt_bytes + (i >> 3)] |=
              uint8_t(((v[i / 7] >> (i % 7)) & 1) << (i & 7));
        return sig;
      };
      qruov::host::Fq neg = sv, isq = sv;
      for (auto &x : neg) x = uint8_t(x == 0 ? 0 : qruov::kQ - x);
      isq[n / 2] = uint8_t(qruov::kQ);
      for (const auto &v : {neg, isq}) {
        const ByteVec sig = with_vector(v);
        if (qruov::host::verify(set, fx.pk, fx.msg, sig))
          throw std::runtime_error(std::string(set.name) +
                                   ": the host accepts a noncanonical vector");
        opts.invalid_signatures.push_back(sig);
      }
    }
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      return measure<P>(set.name, mode, fx, opts, [&] {
        return std::make_unique<qruov::Pop<P>>(set, mode, fx.msg.size());
      });
    });
  };
  return s;
}

}  // namespace

std::vector<Scheme> qruov_schemes() {
  return {qruov_scheme(qruov::k1L3Aes, "qruov_1q127L3_aes.bin", 1, true),
          qruov_scheme(qruov::k1L10Aes, "qruov_1q127L10_aes.bin", 1, true),
          qruov_scheme(qruov::k1L3Shake, "qruov_1q127L3_shake.bin", 1, false),
          // A signature whose hash stream has two rejected bytes among the
          // first m and one among the rest.
          qruov_scheme(qruov::k1L3AesRej, "qruov_1q127L3_aes_rej.bin", 1,
                       false),
          qruov_scheme(qruov::k3L3Aes, "qruov_3q127L3_aes.bin", 3, false),
          qruov_scheme(qruov::k5L3Aes, "qruov_5q127L3_aes.bin", 5, false)};
}

}  // namespace proofs::gordiehowe::examples::sigpop
