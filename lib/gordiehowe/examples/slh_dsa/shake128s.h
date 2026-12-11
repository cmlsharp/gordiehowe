// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Source-compatible names for users of the original SHAKE-128s example.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHAKE128S_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHAKE128S_H_

#include "gordiehowe/examples/slh_dsa/verification.h"

namespace proofs::gordiehowe::examples::slh_dsa {
inline constexpr size_t kN = kShake128s.n, kD = kShake128s.d, kHp = kShake128s.hp(),
                        kA = kShake128s.a, kK = kShake128s.k, kChains = kShake128s.chains(),
                        kKeyBytes = kShake128s.key_bytes(), kSigBytes = kShake128s.sig_bytes(),
                        kFrontBytes = kShake128s.front_bytes(),
                        kLayerBytes = kShake128s.layer_bytes();
template <class Backend>
class Verify128s {
  using Bits = typename Backend::Bits;
  // Original callers only supply the SHAKE hash operation.
  struct Adapter {
    using Bits = typename Backend::Bits;
    Backend &op;
    Bits bytes(const std::vector<uint8_t> &s) { return op.bytes(s); }
    Bits wire(const Bits &s) { return op.wire(s); }
    bool commit_hash_inputs() const { return op.commit_hash_inputs(); }
    Bits shake(const Bits &s, size_t n) { return op.shake(s, n); }
    Bits seed_block(const Bits &, bool) { throw std::logic_error("SHA2 on SHAKE backend"); }
    Bits sha2(const Bits &, bool, const Bits *) {
      throw std::logic_error("SHA2 on SHAKE backend");
    }
    std::vector<Bits> short_hashes(const std::vector<Bits> &, const Bits &, size_t) {
      throw std::logic_error("SHA2 on SHAKE backend");
    }
  };
  Adapter adapter_;
  Verification<Adapter> program_;

 public:
  explicit Verify128s(Backend &op) : adapter_{op}, program_(adapter_) {}
  Bits root(const Bits &pk, const Bits &sig, const Bits *msg, const Bits *ctx) {
    return program_.root(pk, sig, msg, ctx);
  }
  State<Bits> front(const Bits &pk, const Bits &sig, const Bits *msg, const Bits *ctx) {
    return program_.front(pk, sig, msg, ctx);
  }
  State<Bits> xmss(const Bits &pk, const Bits &layer, const State<Bits> &s, const Bits &sig) {
    return program_.xmss(pk, layer, s, sig);
  }
  Bits chain(const Bits &prefix, const Bits &sig, const Bits &digit) {
    return program_.chain(prefix, sig, digit);
  }
};
}  // namespace proofs::gordiehowe::examples::slh_dsa
#endif
