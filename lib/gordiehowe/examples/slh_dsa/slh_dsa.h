// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_H_

#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <vector>

#include "gf2k/lch14_reed_solomon.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/slh_dsa/shake128s.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::slh_dsa {

template <class F>
struct Circuit {
  using Bits = Expr<F, Bit>;
  Domain<F> &h;
  lib::keccak::SpongeBatch<F> batch;
  std::string prefix;
  size_t hashes = 0, permutations = 0, wires = 0;
  explicit Circuit(Domain<F> &domain, const std::string &name = "slh")
      : h(domain),
        batch(lib::keccak::keccak_batch(h, name + ".keccak")),
        prefix(name + ".") {}
  Bits bytes(const std::vector<uint8_t> &b) {
    return lib::keccak::constant_input(h, lib::keccak::constant_bytes(b));
  }
  Bits shake(const Bits &input, size_t len) {
    const auto call = lib::keccak::shake256(
        batch, prefix + "hash." + std::to_string(hashes++), input, len);
    permutations += call.perms;
    return Bits(call.out).flat();
  }
  Bits wire(const Bits &v) { return h.priv(prefix + "link." + std::to_string(wires++), v); }
};

// The program inputs and outputs, usable inside a composite relation. PK,
// SIG and MSG are supplied by the caller, which chooses their visibility.
// CTX and the length of each input are normally public.
template <class F>
size_t assert_signature(Domain<F> &h, const Expr<F, Bit> &pk, const Expr<F, Bit> &sig,
                        const Expr<F, Bit> *msg, const Expr<F, Bit> *ctx,
                        const std::string &name = "slh") {
  Circuit<F> op(h, name);
  const auto root = Verify128s<Circuit<F>>(op).root(pk, sig, msg, ctx);
  assert_equal(root, pk.slice(8 * kN, 16 * kN), name + ".root");
  return op.permutations;
}

template <class F>
std::vector<typename F::Elt> input_bits(const F &field, std::span<const uint8_t> bytes) {
  std::vector<typename F::Elt> out;
  out.reserve(8 * bytes.size());
  for (uint8_t b : bytes)
    for (size_t j = 0; j < 8; ++j) out.push_back(ct::bit_elt(field, (b >> j) & 1));
  return out;
}

template <class P>
struct Possession {
  using F = typename P::HashField;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;
  F field;
  LCH14ReedSolomonFactory<F> rs{field};
  Sys system{"slh-dsa-shake-128s"};
  Ref<F, Bit, Public> pk;
  Ref<F, Bit, Committed> sig;
  std::optional<Ref<F, Bit, Public>> context, public_message;
  std::optional<Ref<F, Bit, Committed>> private_message;
  size_t permutations;

  Possession(size_t msg_bytes, size_t ctx_bytes, bool disclose_message = false) {
    if (msg_bytes > std::numeric_limits<size_t>::max() / 8)
      throw std::invalid_argument("SLH-DSA message length overflow");
    if (ctx_bytes > 255) throw std::invalid_argument("SLH-DSA context exceeds 255 bytes");
    auto &h = system.domain(domain_profile<P>(field, rs), "H");
    pk = h.pub(Bit{}, "pk", 8 * kKeyBytes);
    sig = h.priv(Bit{}, "signature", 8 * kSigBytes);
    std::optional<Bits> m, c;
    if (ctx_bytes) {
      context = h.pub(Bit{}, "context", 8 * ctx_bytes);
      c = Bits(*context);
    }
    if (msg_bytes) {
      if (disclose_message) {
        public_message = h.pub(Bit{}, "message", 8 * msg_bytes);
        m = Bits(*public_message);
      } else {
        private_message = h.priv(Bit{}, "message", 8 * msg_bytes);
        m = Bits(*private_message);
      }
    }
    permutations =
        assert_signature(h, Bits(pk), Bits(sig), m ? &*m : nullptr, c ? &*c : nullptr);
  }

  Assignment statement(std::span<const uint8_t> key, std::span<const uint8_t> ctx,
                       std::span<const uint8_t> disclosed = {}) const {
    if (key.size() != kKeyBytes) throw std::invalid_argument("SLH-DSA public key length");
    Assignment s;
    s.set(pk, input_bits(field, key));
    set_optional(s, context, ctx);
    set_optional(s, public_message, disclosed);
    return s;
  }

  Assignment witness(std::span<const uint8_t> signature,
                     std::span<const uint8_t> hidden = {}) const {
    if (signature.size() != kSigBytes)
      throw std::invalid_argument("SLH-DSA signature length");
    Assignment w;
    w.set(sig, input_bits(field, signature));
    set_optional(w, private_message, hidden);
    return w;
  }

 private:
  template <class Handle>
  void set_optional(Assignment &a, const std::optional<Handle> &handle,
                    std::span<const uint8_t> value) const {
    if ((handle ? handle->n : 0) != 8 * value.size())
      throw std::invalid_argument("SLH-DSA input length disagrees with circuit");
    if (handle) a.set(*handle, input_bits(field, value));
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_H_
