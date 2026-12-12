// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: two systems that measure SDitH's gadgets on their own and
// test the AES one. AesLanesToy holds AesLanes batches (aes_lanes.h) under
// the plaintexts of SDitH's tree and asserts that every ciphertext equals
// the host's AES-128, so an honest proof verifies only if the gadget is
// AES. KeccakToy holds SHAKE128 calls on private inputs. Neither is a
// proof of possession of anything.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_AES_LANES_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_AES_LANES_TESTING_H_

#include <cstring>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/aes_lanes.h"
#include "gordiehowe/examples/sdith/sdith_host.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::sdith {

using sigpop::AesLanes;
using sigpop::sbox_circuit_matches_aes;

// K keys in groups of GROUP, N blocks each, through AesLanes, the
// ciphertexts compared with the host's AES: the gadget's test and its
// scaling run.
template <class P>
struct AesLanesToy {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;
  using A = AesLanes<F>;

  size_t K, n, group;
  HashEnv<P> env;
  Sys sys;
  Ref<F, Bit, Public> pk;
  Ref<F, Bit, Committed> salt;
  std::vector<Ref<F, Bit, Committed>> keys;  // per group
  std::vector<Ref<F, Bit, Committed>> want;  // per group and block

  static host::Block block(const uint8_t *salt, size_t k, size_t b) {
    host::Block s;
    std::memcpy(s.data(), salt, 16);
    return host::tweaked(s, uint32_t(2 * k + b));
  }

  AesLanesToy(size_t keys_count, size_t blocks, size_t per_group)
      : K(keys_count),
        n(blocks),
        group(per_group),
        sys("gh-sdith-aes-lanes-" + std::to_string(keys_count) + "x" +
            std::to_string(blocks) + "g" + std::to_string(per_group) + "-v1") {
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    pk = h.pub(Bit{}, "pk", 8 * Params::kPkBytes);
    salt = h.priv(Bit{}, "salt", Shape{128});
    const Bits padded = Bits(salt).concat(A::constant(h, {0}, Shape{1}));
    std::vector<size_t> rep(128 * group);
    for (size_t i = 0; i < 128; ++i)
      for (size_t k = 0; k < group; ++k) rep[i * group + k] = i < 24 ? 128 : i;
    const Bits spread = padded.reindex(rep).reshape({16, 8, group});
    for (size_t g = 0; g < K / group; ++g) {
      const std::string nm = "g" + std::to_string(g);
      keys.push_back(h.priv(Bit{}, nm + ".key", Shape{16, 8, group}));
      const auto rk = A::schedule(h, nm, Bits(keys.back()));
      for (size_t b = 0; b < n; ++b) {
        const Bits tweak = A::constant(
            h,
            A::key_last(16, group,
                        [&](size_t k, size_t a) {
                          const uint32_t t = uint32_t(2 * (g * group + k) + b);
                          return a < 3 ? uint8_t(t >> (8 * a)) : uint8_t(0);
                        }),
            Shape{16, 8, group});
        const Bits ct = A::encrypt(h, nm + ".b" + std::to_string(b), rk,
                                   Bits(spread + tweak));
        want.push_back(h.priv(Bit{}, nm + ".want" + std::to_string(b),
                              Shape{16, 8, group}));
        assert_zero(ct + Bits(want.back()), nm + ".ct" + std::to_string(b))
            .pin(Placement::kBatch);
      }
    }
  }

  Assignment statement(const sigpop::ByteVec &key, const sigpop::ByteVec &) const {
    Assignment st;
    st.set(pk, sigpop::byte_bits(env.hf, key));
    return st;
  }
  Assignment witness(const sigpop::ByteVec &, const sigpop::ByteVec &sig) const {
    const F &f = env.hf;
    Assignment w;
    sigpop::ByteVec s(sig.begin(), sig.begin() + 16);
    s[0] = s[1] = s[2] = 0;
    w.set(salt, sigpop::byte_bits(f, s));
    const sigpop::ByteVec kb = sigpop::shake128(sig, 16 * K);
    auto elts = [&](const std::vector<uint8_t> &bits) {
      std::vector<E> out(bits.size());
      for (size_t i = 0; i < bits.size(); ++i)
        out[i] = bits[i] ? f.one() : f.zero();
      return out;
    };
    for (size_t g = 0; g < K / group; ++g) {
      w.set(keys[g], elts(A::key_last(16, group, [&](size_t k, size_t a) {
              return kb[16 * (g * group + k) + a];
            })));
      std::vector<std::array<host::Block, 11>> rks(group);
      for (size_t k = 0; k < group; ++k) {
        host::Block key;
        std::memcpy(key.data(), &kb[16 * (g * group + k)], 16);
        rks[k] = sigpop::aes::expand(key);
      }
      for (size_t b = 0; b < n; ++b) {
        std::vector<host::Block> ct(group);
        for (size_t k = 0; k < group; ++k)
          ct[k] = sigpop::aes::encrypt(rks[k], block(s.data(), g * group + k, b));
        w.set(want[g * n + b],
              elts(A::key_last(16, group,
                               [&](size_t k, size_t a) { return ct[k][a]; })));
      }
    }
    return w;
  }
};

// SHAKE128 of BYTES private bytes in each of CALLS calls: how the Keccak
// batch scales with the number of permutations.
template <class P>
struct KeccakToy {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;

  size_t bytes, calls;
  HashEnv<P> env;
  Sys sys;
  Ref<F, Bit, Public> pk;
  Ref<F, Bit, Committed> in;

  KeccakToy(size_t n, size_t c)
      : bytes(n),
        calls(c),
        sys("gh-sdith-keccak-" + std::to_string(n) + "x" + std::to_string(c) +
            "-v1") {
    using namespace lib::keccak;
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    pk = h.pub(Bit{}, "pk", 8 * Params::kPkBytes);
    in = h.priv(Bit{}, "in", Shape{calls, 8 * bytes});
    const auto keccak = keccak_batch(h, "keccak");
    for (size_t i = 0; i < calls; ++i)
      shake128(keccak, "h" + std::to_string(i),
               sponge_input(Bits(in).slice(i, i + 1, 0).flat()), 32);
  }
  Assignment statement(const sigpop::ByteVec &key,
                       const sigpop::ByteVec &) const {
    Assignment st;
    st.set(pk, sigpop::byte_bits(env.hf, key));
    return st;
  }
  Assignment witness(const sigpop::ByteVec &,
                     const sigpop::ByteVec &sig) const {
    Assignment w;
    w.set(in, sigpop::byte_bits(env.hf, sigpop::shake128(sig, bytes * calls)));
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::sdith

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_AES_LANES_TESTING_H_
