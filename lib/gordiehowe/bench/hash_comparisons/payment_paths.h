// SPDX-License-Identifier: Apache-2.0
// Two depth-32 Merkle paths for the signed-wallet hash comparison.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_PAYMENT_PATHS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_PAYMENT_PATHS_H_

#include <openssl/evp.h>

#include <algorithm>
#include <array>
#include <optional>
#include <span>
#include <string>
#include <vector>

#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/keccak_pairs.h"
#include "gordiehowe/lib/sha256.h"

namespace proofs::gordiehowe::examples::signed_payment_bench {
namespace payment_paths {

constexpr size_t kDepth = 32;
constexpr size_t kDigest = 32;
constexpr size_t kPathBytes = kDigest + 4 + kDepth * kDigest;
constexpr size_t kPayload = 2 * kPathBytes;

inline std::vector<uint8_t> digest(std::span<const uint8_t> data, bool sha3) {
  std::vector<uint8_t> out(kDigest);
  unsigned len = 0;
  check(EVP_Digest(data.data(), data.size(), out.data(), &len,
                   sha3 ? EVP_sha3_256() : EVP_sha256(), nullptr) == 1 &&
            len == out.size(), "payment reference digest");
  return out;
}

// One SHA-256 compression from the standard IV on exactly 64 bytes. The
// result is the big-endian chaining state. This parent has no prefix or pad.
inline std::vector<uint8_t> compress_parent(std::span<const uint8_t, 64> block) {
  uint32_t words[16]{};
  for (size_t i = 0; i < 64; ++i) words[i / 4] = (words[i / 4] << 8) | block[i];
  FlatSHA256Witness::BlockWitness out;
  FlatSHA256Witness::transform_and_witness_block(words, lib::sha256::sha256_internal::kIV,
                                                  out.outw, out.oute, out.outa, out.h1);
  std::vector<uint8_t> state(32);
  for (size_t i = 0; i < 32; ++i)
    state[i] = static_cast<uint8_t>(out.h1[i / 4] >> (24 - 8 * (i % 4)));
  return state;
}

inline std::vector<uint8_t> path_roots(std::span<const uint8_t> payload,
                                      bool sha3, bool raw_parent,
                                      std::vector<uint8_t> *nodes = nullptr) {
  check(payload.size() == kPayload, "payment paths: payload length");
  std::vector<uint8_t> roots;
  for (size_t path = 0; path < 2; ++path) {
    auto input = payload.subspan(path * kPathBytes, kPathBytes);
    std::vector<uint8_t> current(input.begin(), input.begin() + kDigest);
    for (size_t j = 0; j < kDepth; ++j) {
      const bool right = (input[kDigest + j / 8] >> (j % 8)) & 1;
      const auto sibling = input.subspan(kDigest + 4 + kDigest * j, kDigest);
      std::array<uint8_t, 1 + 2 * kDigest> node{0x02};
      std::copy(current.begin(), current.end(), node.begin() + 1 + (right ? kDigest : 0));
      std::copy(sibling.begin(), sibling.end(), node.begin() + 1 + (right ? 0 : kDigest));
      current = raw_parent ? compress_parent(std::span(node).subspan<1>())
                           : digest(node, sha3);
      if (nodes) nodes->insert(nodes->end(), current.begin(), current.end());
    }
    roots.insert(roots.end(), current.begin(), current.end());
  }
  return roots;
}

inline std::vector<uint8_t> reference(std::span<const uint8_t> key,
                                      std::span<const uint8_t> payload, bool sha3,
                                      bool raw_parent) {
  std::vector<uint8_t> final{0x01};
  final.insert(final.end(), key.begin(), key.end());
  const auto roots = path_roots(payload, sha3, raw_parent);
  final.insert(final.end(), roots.begin(), roots.end());
  return digest(final, sha3);
}

template <class F>
Ref<F, Bit, Committed> hash(const Scope &scope, Domain<F> &h, const std::string &name,
                            const lib::keccak::SpongeInput<F> &preimage, bool sha3,
                            std::optional<lib::keccak::PairMode> checkpoint = {}) {
  namespace kc = lib::keccak;
  if (checkpoint) {
    check(sha3, "paired Keccak requires SHA3-256");
    return kc::sponge_pairs(kc::keccak_batch(h, name + ".keccak"), name, kc::kSha3_256,
                            preimage, kc::kSha3_256DigestBytes, "sha3_256", *checkpoint).out;
  }
  return sha3 ? lib::keccak::sha3_256(lib::keccak::keccak_batch(h, name + ".keccak"),
                                     name, preimage).out
              : lib::sha256::sha256(scope, h, name, preimage);
}

// An alternative SHA-256 layout makes all parent outputs explicit advice.
// The same bits are the next-level inputs and all 64 hashes are constrained
// together. The advice function computes the honest values for the prover.
template <class F>
Ref<F, Bit, Committed> batched_sha256_id(const Scope &scope, Domain<F> &h,
    const Expr<F, Bit> &key, const Expr<F, Bit> &payload) {
  namespace kc = lib::keccak;
  namespace sha = lib::sha256::sha256_internal;
  using Elt = typename F::Elt;
  const F *field = &h.field();
  constexpr size_t count = 2 * kDepth;
  const auto states = h.priv(Bit{}, "path.parents", Shape{2, kDepth, 256},
      depends_on(payload), [field](const std::vector<Elt> &bits) {
        std::vector<uint8_t> outputs;
        const auto bytes = sha::message_bytes(*field, bits);
        path_roots(bytes, false, false, &outputs);
        std::vector<Elt> result;
        result.reserve(outputs.size() * 8);
        for (uint8_t byte : outputs)
          for (size_t i = 0; i < 8; ++i)
            result.push_back(ct::bit_elt(*field, byte >> i));
        return result;
      });
  const auto raw = payload.reshape({2, 8 * kPathBytes});
  const auto current = raw.slice(0, 256, 1).reshape({2, 1, 256})
      .concat(states.slice(0, kDepth - 1, 1), 1).reshape({count, 256});
  const auto sibs = raw.slice(288, 8 * kPathBytes, 1).reshape({count, 256});
  const auto right = raw.slice(256, 288, 1).reshape({count, 1});
  const auto swap = right & (current ^ sibs);
  const auto tags = kc::constant_input(h, kc::constant_bytes({0x02}), Shape{1, 8})
      .reindex(std::vector<size_t>(count, 0), 0);
  const auto messages = tags.concat(current ^ swap, 1).concat(sibs ^ swap, 1);
  assert_equal(sha::independent_calls(h, "merkle-parents", messages),
               states.reshape({count, 256}), "path.edges");
  const auto roots = states.at(1, kDepth - 1);
  return hash(scope, h, "payment",
              kc::sponge_input(kc::constant_bytes({0x01}), key, roots.flat()), false);
}

template <class F>
Ref<F, Bit, Committed> payment_id(const Scope &scope, Domain<F> &h,
    const Expr<F, Bit> &key, const Expr<F, Bit> &payload, bool sha3, bool raw_parent,
    std::optional<lib::keccak::PairMode> checkpoint = {}) {
  namespace kc = lib::keccak;
  std::vector<Expr<F, Bit>> roots;
  for (size_t path = 0; path < 2; ++path) {
    const size_t from = 8 * path * kPathBytes;
    auto current = payload.slice(from, from + 256);
    for (size_t j = 0; j < kDepth; ++j) {
      const size_t off = from + 8 * (kDigest + 4 + kDigest * j);
      auto sibling = payload.slice(off, off + 256);
      const std::string name = "path" + std::to_string(path) + ".node" + std::to_string(j);
      Expr<F, Bit> swap = payload[from + 256 + j] & (current ^ sibling);
      // The direction selector is quadratic. Commit its checked result once
      // to give the paired permutation affine inputs on both sides.
      if (checkpoint) swap = h.priv(name + ".swap", swap);
      const auto left = current ^ swap, right = sibling ^ swap;
      if (raw_parent) {
        namespace si = lib::sha256::sha256_internal;
        const auto state = si::chain(h, name, left.concat(right), si::unpadded(64));
        current = state.last.reindex(si::digest_order(1, 0));
      } else {
        current = hash(scope, h, name,
                       kc::sponge_input(kc::constant_bytes({0x02}), left, right), sha3, checkpoint);
      }
    }
    roots.push_back(current);
  }
  return hash(scope, h, "payment",
              kc::sponge_input(kc::constant_bytes({0x01}), key, roots[0], roots[1]),
              sha3, checkpoint);
}

}  // namespace payment_paths
}  // namespace proofs::gordiehowe::examples::signed_payment_bench
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_PAYMENT_PATHS_H_
