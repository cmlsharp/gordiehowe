// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Benchmark the actual XMSS verifier on layer zero of an OpenSSL signature.
// This component exposes its boundary states for measurement. The full
// possession circuit connects and hides them inside a single proof.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_LAYER_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_LAYER_TESTING_H_

#include "gordiehowe/examples/slh_dsa/host_testing.h"
#include "gordiehowe/examples/slh_dsa/slh_dsa.h"

namespace proofs::gordiehowe::examples::slh_dsa::test {

template <class P>
struct LayerExample {
  using F = typename P::HashField;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Bits = Expr<F, Bit>;
  F field;
  LCH14ReedSolomonFactory<F> rs{field};
  Sys system;
  typename Sys::Assignment statement, witness;
  Ref<F, Bit, Committed> hidden_node;
  Ref<F, Bit, Public> endpoint;
  size_t keccak, sha256, sha512;

  LayerExample(Parameters p, const Instance &in, WotsSchedule schedule = WotsSchedule::Full,
               bool private_node = false, ShakePairs pairs = {},
               WotsLayout layout = WotsLayout::kGrouped)
      : system(p.name() + (schedule == WotsSchedule::Bounded ? ".bounded-xmss" : ".xmss")) {
    Host host;
    Verification<Host> reference(host, p);
    const auto key = host.bytes(in.pk), signature = host.bytes(in.sig),
               msg = host.bytes(in.msg), ctx = host.bytes(in.ctx),
               zero = host.bytes({0, 0, 0, 0});
    const auto first =
        reference.front(key, signature.slice(0, 8 * p.front_bytes()),
                        msg.size() ? &msg : nullptr, ctx.size() ? &ctx : nullptr);
    const auto sig =
        signature.slice(8 * p.front_bytes(), 8 * (p.front_bytes() + p.layer_bytes()));
    const auto last = reference.xmss(key, zero, first, sig);
    auto &h = system.domain(slh_domain_profile<P>(field, rs, pairs), "H");
    auto assign = [&](const auto &ref, const BitString &bits, auto &assignment) {
      std::vector<typename F::Elt> values;
      for (uint8_t b : bits.v) values.push_back(ct::bit_elt(field, b));
      assignment.set(ref, values);
      return Bits(ref);
    };
    auto pub = [&](const std::string &name, const BitString &bits) {
      return assign(h.pub(Bit{}, name, bits.size()), bits, statement);
    };
    const Bits pk = pub("pk", key);
    endpoint = h.pub(Bit{}, "root", last.node.size());
    assign(endpoint, last.node, statement);
    const auto node = [&] {
      if (!private_node) return pub("node", first.node);
      hidden_node = h.priv(Bit{}, "node", first.node.size());
      return assign(hidden_node, first.node, witness);
    }();
    State<Bits> state{node, pub("tree", first.tree), pub("leaf", first.leaf)};
    const Bits fragment = assign(h.priv(Bit{}, "signature", sig.size()), sig, witness);
    Circuit<F> op(h, "slh", pairs);
    Verification<Circuit<F>> program(op, p, true, schedule, layout);
    program.start_seed(pk.slice(0, 8 * p.n));
    const auto out = program.xmss(pk, op.bytes({0, 0, 0, 0}), state, fragment);
    assert_equal(out.node, endpoint, "root");
    keccak = op.permutations;
    sha256 = op.sha256_blocks;
    sha512 = op.sha512_blocks;
  }
  LayerExample(Parameters p, const Instance &in, WotsLayout layout)
      : LayerExample(p, in, WotsSchedule::Full, false, {}, layout) {}
};

}  // namespace proofs::gordiehowe::examples::slh_dsa::test
#endif
