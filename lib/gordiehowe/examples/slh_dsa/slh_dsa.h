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
#include "gordiehowe/examples/slh_dsa/sha2.h"
#include "gordiehowe/examples/slh_dsa/shake128s.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/keccak_pairs.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::slh_dsa {

using ShakePairs = std::optional<lib::keccak::PairMode>;

inline std::string checkpoint_suffix(ShakePairs pairs) {
  if (!pairs) return "";
  return *pairs == lib::keccak::PairMode::kParity ? ".pair-parity" : ".pair";
}

template <class P, class F, class RS>
auto slh_domain_profile(const F &field, const RS &rs, ShakePairs pairs) {
  auto profile = domain_profile<P>(field, rs);
  if (pairs) profile.min_skip_width = std::min(profile.min_skip_width, 8u);
  return profile;
}

template <class F>
struct Circuit {
  using Bits = Expr<F, Bit>;
  Domain<F> &h;
  lib::keccak::SpongeBatch<F> batch;
  std::string prefix;
  ShakePairs pairs;
  std::optional<sha2::Compression<F, uint32_t>> sha256;
  std::optional<sha2::Compression<F, uint64_t>> sha512;
  size_t hashes = 0, permutations = 0, sha256_blocks = 0, sha512_blocks = 0, wires = 0;
  explicit Circuit(Domain<F> &domain, const std::string &name = "slh", ShakePairs mode = {})
      : h(domain), batch(lib::keccak::keccak_batch(h, name + ".keccak")),
        prefix(name + "."), pairs(mode) {}
  Bits bytes(const std::vector<uint8_t> &b) {
    return lib::keccak::constant_input(h, lib::keccak::constant_bytes(b));
  }
  Bits shake(const Bits &input, size_t len) {
    const auto name = prefix + "hash." + std::to_string(hashes++);
    const auto call = pairs ? lib::keccak::shake256_pairs(batch, name, input, len, *pairs)
                            : lib::keccak::shake256(batch, name, input, len);
    permutations += call.perms;
    return Bits(call.out).flat();
  }
  Bits seed_block(const Bits &block, bool wide) {
    const auto name = prefix + "prefix." + std::to_string(hashes++);
    if (wide) {
      if (!sha512) sha512.emplace(h);
      ++sha512_blocks;
      return sha512->first(block, name);
    }
    if (!sha256) sha256.emplace(h);
    ++sha256_blocks;
    return sha256->first(block, name);
  }
  Bits sha2(const Bits &input, bool wide, const Bits *state) {
    const auto name = prefix + "sha2." + std::to_string(hashes++);
    if (wide) {
      if (!sha512) sha512.emplace(h);
      return sha512->digest(input, state, name, sha512_blocks);
    }
    if (!sha256) sha256.emplace(h);
    return sha256->digest(input, state, name, sha256_blocks);
  }
  std::vector<Bits> short_hashes(const std::vector<Bits> &messages, const Bits &state,
                                 size_t length) {
    if (!sha256) sha256.emplace(h);
    auto out = sha256->short_digests(
        messages, state, prefix + "wots." + std::to_string(hashes++), sha256_blocks);
    for (auto &digest : out) digest = digest.slice(0, 8 * length);
    return out;
  }
  Bits wire(const Bits &v) { return h.priv(prefix + "link." + std::to_string(wires++), v); }
  Bits wots_wire(const Bits &v) {
    // Keep short routing controls in packed bit words. The V2 evaluation
    // opening requires a product-free commitment, including booleanity.
    const size_t n = v.size();
    if (n % 16 == 0) return wire(v);
    return wire(v.concat(bytes({0, 0}).slice(0, 16 - n % 16))).slice(0, n);
  }
  void require(const Bits &v) { assert_zero(~v, prefix + "capacity." + std::to_string(wires++)); }
};

// The program inputs and outputs, usable inside a composite relation. PK,
// SIG and MSG are supplied by the caller, which chooses their visibility.
// CTX and the length of each input are normally public.
template <class F>
size_t assert_signature(Domain<F> &h, const Expr<F, Bit> &pk, const Expr<F, Bit> &sig,
                        const Expr<F, Bit> *msg, const Expr<F, Bit> *ctx,
                        const std::string &name = "slh", Parameters params = kShake128s,
                        WotsSchedule schedule = WotsSchedule::Full, ShakePairs pairs = {}) {
  if (params.sha2 && pairs) throw std::invalid_argument("paired Keccak rounds require SHAKE");
  Circuit<F> op(h, name, pairs);
  const auto root = Verification<Circuit<F>>(op, params, true, schedule).root(pk, sig, msg, ctx);
  assert_equal(root, pk.slice(8 * params.n, 16 * params.n), name + ".root");
  return op.permutations + op.sha256_blocks + op.sha512_blocks;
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
  Parameters params;
  Sys system;
  Ref<F, Bit, Public> pk;
  Ref<F, Bit, Committed> sig;
  std::optional<Ref<F, Bit, Public>> context, public_message;
  std::optional<Ref<F, Bit, Committed>> private_message;
  // Keccak-f permutations or SHA-2 compression blocks, according to the suite.
  size_t permutations;

  Possession(size_t msg_bytes, size_t ctx_bytes, bool disclose_message = false,
             Parameters suite = kShake128s, WotsSchedule schedule = WotsSchedule::Full,
             ShakePairs pairs = {})
      : params(checked(suite)),
        system((params == kShake128s ? "slh-dsa-shake-128s" : params.name()) +
               (schedule == WotsSchedule::Bounded ? ".bounded-wots" : "") + checkpoint_suffix(pairs)) {
    if (msg_bytes > std::numeric_limits<size_t>::max() / 8)
      throw std::invalid_argument("SLH-DSA message length overflow");
    if (ctx_bytes > 255) throw std::invalid_argument("SLH-DSA context exceeds 255 bytes");
    auto &h = system.domain(slh_domain_profile<P>(field, rs, pairs), "H");
    pk = h.pub(Bit{}, "pk", 8 * params.key_bytes());
    sig = h.priv(Bit{}, "signature", 8 * params.sig_bytes());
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
    permutations = assert_signature(h, Bits(pk), Bits(sig), m ? &*m : nullptr,
                                    c ? &*c : nullptr, "slh", params, schedule, pairs);
  }

  Assignment statement(std::span<const uint8_t> key, std::span<const uint8_t> ctx,
                       std::span<const uint8_t> disclosed = {}) const {
    if (key.size() != params.key_bytes())
      throw std::invalid_argument("SLH-DSA public key length");
    Assignment s;
    s.set(pk, input_bits(field, key));
    set_optional(s, context, ctx);
    set_optional(s, public_message, disclosed);
    return s;
  }

  Assignment witness(std::span<const uint8_t> signature,
                     std::span<const uint8_t> hidden = {}) const {
    if (signature.size() != params.sig_bytes())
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
