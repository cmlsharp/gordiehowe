// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// GordieHowe folding: the SHA-256 digests of many independent messages of
// one length in a circuit, such as the parents of Merkle paths.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_INDEPENDENT_SHA256_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_INDEPENDENT_SHA256_H_

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "gordiehowe/domain.h"
#include "gordiehowe/lib/sha2.h"

namespace proofs::gordiehowe::folding {

// The SHA-256 digests of MESSAGES ([count, 8 bytes] bits, bit 8 m + i bit i
// of byte m), each padded and hashed from the IV on its own: one lanes call
// per block of the padded length (block b of every message, from the same
// message's block b - 1). Returns the digests, [count, 256] in digest byte
// order.
template <class F>
Expr<F, Bit> independent_sha256(Domain<F> &H, const std::string &name,
                                const Expr<F, Bit> &messages) {
  namespace sha2 = lib::sha2;
  const sha2::Variant &v = sha2::kSha256;
  const auto dims = messages.dims();
  check(dims.size() == 2 && dims[0] && dims[1] && dims[1] % 8 == 0,
        "SHA-256: independent byte strings");
  const size_t count = dims[0], bytes = dims[1] / 8;
  const auto pad = sha2::padding(v, bytes);
  const size_t blocks = pad.size() / v.block_bytes();
  std::vector<uint64_t> tail;
  for (size_t i = bytes; i < pad.size(); ++i)
    for (size_t bit = 0; bit < 8; ++bit)
      tail.push_back((pad[i].constant >> bit) & 1);
  const auto ends = H.constant(Bit{}, tail, Shape{1, tail.size()})
                        .reindex(std::vector<size_t>(count, 0), 0);
  const auto padded = messages.concat(ends, 1);
  const size_t block_bits = 8 * v.block_bytes();
  Expr<F, Bit> state = sha2::constant_words(H, v.initial(), v.word);
  for (size_t b = 0; b < blocks; ++b)
    state = sha2::lanes(H, name + ".b" + std::to_string(b), v,
                        padded.slice(b * block_bits, (b + 1) * block_bits, 1),
                        state);
  std::vector<size_t> order;
  for (size_t j = 0; j < count; ++j) {
    const auto lane = sha2::digest_order(v, j);
    order.insert(order.end(), lane.begin(), lane.end());
  }
  return state.flat().reindex(order).reshape({count, 8 * v.digest_bytes});
}

}  // namespace proofs::gordiehowe::folding

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_INDEPENDENT_SHA256_H_
