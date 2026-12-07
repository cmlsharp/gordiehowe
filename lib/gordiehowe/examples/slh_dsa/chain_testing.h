// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The same private-digit WOTS+ chain used by the full verifier, isolated
// for profiling the dominant workload and testing the digit boundaries.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_CHAIN_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_CHAIN_TESTING_H_

#include "gordiehowe/examples/slh_dsa/host_testing.h"
#include "gordiehowe/examples/slh_dsa/slh_dsa.h"

namespace proofs::gordiehowe::examples::slh_dsa::test {

inline Bytes chain_end(const Bytes &prefix, const Bytes &sig, unsigned digit) {
  Bytes value = sig;
  Host h;
  for (unsigned j = digit; j < 15; ++j) {
    Bytes in = prefix;
    in.insert(in.end(), {0, 0, 0, uint8_t(j)});
    in.insert(in.end(), value.begin(), value.end());
    value = h.shake(h.bytes(in), kN).packed();
  }
  return value;
}

template <class P>
struct ChainExample {
  using F = typename P::HashField;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  F field;
  LCH14ReedSolomonFactory<F> rs{field};
  Sys system{"slh-dsa-wots-chain"};
  Ref<F, Bit, Public> prefix, endpoint;
  Ref<F, Bit, Committed> block, digit;
  Bytes addr = Bytes(44, 0x19), signature = Bytes(kN, 0x53);
  unsigned start = 6;

  ChainExample() {
    auto &h = system.domain(domain_profile<P>(field, rs), "H");
    prefix = h.pub(Bit{}, "seed-and-address", 44 * 8);
    endpoint = h.pub(Bit{}, "endpoint", kN * 8);
    block = h.priv(Bit{}, "signature-block", kN * 8);
    digit = h.priv(Bit{}, "digit", 4);
    Circuit<F> op(h);
    const auto out = Verify128s<Circuit<F>>(op).chain(prefix, block, digit);
    assert_equal(out, endpoint, "endpoint");
  }

  typename Sys::Assignment statement() const {
    typename Sys::Assignment st;
    st.set(prefix, input_bits(field, addr));
    st.set(endpoint, input_bits(field, chain_end(addr, signature, start)));
    return st;
  }

  typename Sys::Assignment witness() const {
    typename Sys::Assignment w;
    w.set(block, input_bits(field, signature));
    auto d = input_bits(field, Bytes{uint8_t(start)});
    d.resize(4);
    w.set(digit, std::move(d));
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa::test
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_CHAIN_TESTING_H_
