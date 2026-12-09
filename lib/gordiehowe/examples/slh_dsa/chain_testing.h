// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The same private-digit WOTS+ chain used by the full verifier, isolated
// for profiling the dominant workload and testing the digit boundaries.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_CHAIN_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_CHAIN_TESTING_H_

#include "gordiehowe/examples/slh_dsa/host_testing.h"
#include "gordiehowe/examples/slh_dsa/slh_dsa.h"

namespace proofs::gordiehowe::examples::slh_dsa::test {

inline Bytes chain_end(const Bytes &prefix, const Bytes &sig, unsigned digit,
                       Parameters p = kShake128s) {
  Bytes value = sig;
  Host h;
  for (unsigned j = digit; j < 15; ++j) {
    Bytes in = prefix;
    in.insert(in.end(), {0, 0, 0, uint8_t(j)});
    in.insert(in.end(), value.begin(), value.end());
    if (p.sha2) {
      Bytes bytes(prefix.begin(), prefix.begin() + p.n);
      bytes.resize(64);
      const auto addr = in.begin() + p.n;
      bytes.push_back(addr[3]);
      bytes.insert(bytes.end(), addr + 8, addr + 16);
      bytes.push_back(addr[19]);
      bytes.insert(bytes.end(), addr + 20, in.end());
      value = h.sha2(h.bytes(bytes), false, nullptr).packed();
      value.resize(p.n);
    } else {
      value = h.shake(h.bytes(in), p.n).packed();
    }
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
  Parameters params;
  Bytes addr, signature;
  unsigned start = 6;

  explicit ChainExample(Parameters p = kShake128s, bool cache_seed = true, ShakePairs pairs = {})
      : params(p), addr(p.n + 28, 0x19), signature(p.n, 0x53) {
    auto &h = system.domain(slh_domain_profile<P>(field, rs, pairs), "H");
    prefix = h.pub(Bit{}, "seed-and-address", addr.size() * 8);
    endpoint = h.pub(Bit{}, "endpoint", p.n * 8);
    block = h.priv(Bit{}, "signature-block", p.n * 8);
    digit = h.priv(Bit{}, "digit", 4);
    Circuit<F> op(h, "slh", pairs);
    Verification<Circuit<F>> program(op, p, cache_seed);
    program.start_seed(Expr<F, Bit>(prefix).slice(0, 8 * p.n));
    const auto out = program.chain(prefix, block, digit);
    assert_equal(out, endpoint, "endpoint");
  }

  typename Sys::Assignment statement() const {
    typename Sys::Assignment st;
    st.set(prefix, input_bits(field, addr));
    st.set(endpoint, input_bits(field, chain_end(addr, signature, start, params)));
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
