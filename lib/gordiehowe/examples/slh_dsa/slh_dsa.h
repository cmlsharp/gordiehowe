// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The SLH-DSA proof of possession: a pure SLH-DSA signature (FIPS 205) by
// a public key on a private message under a public context, in one binary
// domain H.
//   public   the key PK.seed || PK.root, the context, and the lengths of the
//            context and the message
//   private  the signature and the message
// Every bit string numbers the low bit of a byte first. assert_signature
// states the verification of values the caller declares, for a relation
// that holds other statements too; Possession is the proof of possession
// alone. verification.h holds the algorithm and sha256.h the compression.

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

#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/slh_dsa/sha256.h"
#include "gordiehowe/examples/slh_dsa/slh_dsa_params.h"
#include "gordiehowe/examples/slh_dsa/verification.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::slh_dsa {

// Verification's hashes and values as constraints in domain H, named
// NAME.*. blocks counts the SHA-256 compressions or the Keccak-f
// permutations, whichever the parameter set's hash has. The SHAKE256 calls
// share one batch.
template <class F>
struct Circuit {
  using Bits = Expr<F, Bit>;
  Domain<F> &h;
  std::string prefix;
  std::optional<sha256::Compression<F>> compression;
  std::optional<lib::keccak::SpongeBatch<F>> keccak;
  size_t hashes = 0, blocks = 0, wires = 0;

  Circuit(Domain<F> &domain, const std::string &name, Hash hash)
      : h(domain), prefix(name + ".") {
    if (hash == Hash::kSha2)
      compression.emplace(h);
    else
      keccak.emplace(lib::keccak::keccak_batch(h, prefix + "keccak"));
  }

  Bits bytes(const std::vector<uint8_t> &b) {
    return lib::keccak::constant_input(h, lib::keccak::constant_bytes(b));
  }
  // The first LENGTH bytes of SHAKE256(INPUT).
  Bits shake(const Bits &input, size_t length) {
    const auto call = lib::keccak::shake256(
        *keccak, prefix + "hash." + std::to_string(hashes++), input, length);
    blocks += call.perms;
    return Bits(call.out).flat();
  }
  // SHA-256's chaining value after BLOCK, from the IV.
  Bits seed_block(const Bits &block) {
    ++blocks;
    return compression->first(block, prefix + "prefix." + std::to_string(hashes++));
  }
  // SHA-256 of INPUT, from the IV or after the block whose chaining value
  // is STATE.
  Bits sha256(const Bits &input, const Bits *state) {
    return compression->digest(input, state,
                               prefix + "sha2." + std::to_string(hashes++), blocks);
  }
  // The first LENGTH bytes of each message's SHA-256 after STATE.
  std::vector<Bits> short_hashes(const std::vector<Bits> &messages, const Bits &state,
                                 size_t length) {
    auto out = compression->short_digests(
        messages, state, prefix + "wots." + std::to_string(hashes++), blocks);
    for (auto &digest : out) digest = digest.slice(0, 8 * length);
    return out;
  }
  Bits wire(const Bits &v) { return h.priv(prefix + "link." + std::to_string(wires++), v); }
};

// SIG is a signature by PK on the message MSG under the context CTX (null:
// empty) at the set PARAMS. The caller declares the values and so chooses
// which are private. Returns the compressions or permutations proved.
template <class F>
size_t assert_signature(Domain<F> &h, const Expr<F, Bit> &pk, const Expr<F, Bit> &sig,
                        const Expr<F, Bit> *msg, const Expr<F, Bit> *ctx,
                        const Parameters &params, const std::string &name = "slh") {
  Circuit<F> op(h, name, params.hash);
  const auto root = Verification<Circuit<F>>(op, params).root(pk, sig, msg, ctx);
  assert_equal(root, pk.slice(8 * params.n, 16 * params.n), name + ".root");
  return op.blocks;
}

// The bits of BYTES as elements of FIELD.
template <class F>
std::vector<typename F::Elt> input_bits(const F &field, std::span<const uint8_t> bytes) {
  std::vector<typename F::Elt> out;
  out.reserve(8 * bytes.size());
  for (uint8_t b : bytes)
    for (size_t j = 0; j < 8; ++j) out.push_back(ct::bit_elt(field, (b >> j) & 1));
  return out;
}

// The field and the Reed-Solomon factory of profile P (param_sets.h); they
// outlive every system built on them.
template <class P>
struct Env : HashEnv<P> {
  using Sys = ConstraintSystem<typename P::ProtocolHash, typename P::HashField>;
};

// The compile profile of the set PARAMS at the field profile P: P's label
// and proof format. The system has one domain, so no MAC and no link.
template <class P>
CompileProfile compile_profile(const Parameters &params) {
  return mac_profile<P>(params.tag);
}

// The proof of possession of a signature on a message of MSG_BYTES bytes
// under a context of CTX_BYTES bytes at the parameter set SET.
template <class P>
struct Possession {
  using F = typename P::HashField;
  using Sys = typename Env<P>::Sys;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;
  const F &field;
  Parameters params;
  Sys system;
  Ref<F, Bit, Public> pk;
  Ref<F, Bit, Committed> sig;
  std::optional<Ref<F, Bit, Public>> context;
  std::optional<Ref<F, Bit, Committed>> message;
  // The SHA-256 compressions or Keccak-f permutations the relation proves.
  size_t blocks;

  // Domain H of the system S: the relation declares it, and so does a
  // verifier that loads the system without the relation (load_verifier).
  // Its per-round target is ProofFormat::slh_dsa's (params/param_sets.h).
  static auto &declare_domain(Sys &s, const Env<P> &env) {
    return s.domain(domain_profile<P>(env.hf, env.rsh, P::kFormat.slh_dsa),
                    "H");
  }

  Possession(const Env<P> &env, size_t msg_bytes, size_t ctx_bytes,
             const Parameters &set)
      : field(env.hf), params(set), system(set.name) {
    if (msg_bytes > std::numeric_limits<size_t>::max() / 8)
      throw std::invalid_argument("SLH-DSA: the message is too long");
    if (ctx_bytes > 255)
      throw std::invalid_argument("SLH-DSA: the context exceeds 255 bytes");
    auto &h = declare_domain(system, env);
    pk = h.pub(Bit{}, "pk", 8 * params.key_bytes());
    sig = h.priv(Bit{}, "signature", 8 * params.sig_bytes());
    std::optional<Bits> m, c;
    if (ctx_bytes) {
      context = h.pub(Bit{}, "context", 8 * ctx_bytes);
      c = Bits(*context);
    }
    if (msg_bytes) {
      message = h.priv(Bit{}, "message", 8 * msg_bytes);
      m = Bits(*message);
    }
    blocks = assert_signature(h, Bits(pk), Bits(sig), m ? &*m : nullptr,
                              c ? &*c : nullptr, params);
  }

  Assignment statement(std::span<const uint8_t> key, std::span<const uint8_t> ctx) const {
    Assignment s;
    set(s, pk, key, "public key");
    set_optional(s, context, ctx, "context");
    return s;
  }

  Assignment witness(std::span<const uint8_t> signature,
                     std::span<const uint8_t> msg) const {
    Assignment w;
    set(w, sig, signature, "signature");
    set_optional(w, message, msg, "message");
    return w;
  }

 private:
  static void check_length(size_t bits, std::span<const uint8_t> value, const char *what) {
    if (bits != 8 * value.size())
      throw std::invalid_argument(std::string("SLH-DSA: the ") + what +
                                  "'s length is not the relation's");
  }
  template <class Handle>
  void set(Assignment &a, const Handle &handle, std::span<const uint8_t> value,
           const char *what) const {
    check_length(handle.n, value, what);
    a.set(handle, input_bits(field, value));
  }
  template <class Handle>
  void set_optional(Assignment &a, const std::optional<Handle> &handle,
                    std::span<const uint8_t> value, const char *what) const {
    check_length(handle ? handle->n : 0, value, what);
    if (handle) a.set(*handle, input_bits(field, value));
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_H_
