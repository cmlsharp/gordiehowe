// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SHA256_BLOCK_FOLD_FIXTURE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SHA256_BLOCK_FOLD_FIXTURE_H_

#include <random>

#include "gordiehowe/folding/sha256_block_fold.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::folding::sha256_step {

struct FixedMessage {
  size_t bytes;
  State digest;
  std::vector<Step> steps;
};

// The last block contains one 0x80 byte and the big-endian bit count. The
// expected digest comes from the protocol hash implementation independently
// of the compression circuit's host trace.
inline FixedMessage fixture_bytes(size_t bytes) {
  if (bytes > 256 * 64 - 9) fail("benchmark supports at most 256 blocks");
  const size_t blocks = bytes / 64 + (bytes % 64 < 56 ? 1 : 2);
  std::vector<Block> input(blocks);
  FixedMessage m{bytes, {}, {}};
  std::vector<uint8_t> message(m.bytes);
  // Use the same preimage as sha256_compare::workload for direct comparisons.
  std::mt19937 random(20261004 + uint32_t(blocks));
  for (size_t i = 0; i < message.size(); ++i)
    input[i / 64][i % 64] = message[i] = uint8_t(random());
  input[bytes / 64][bytes % 64] = 0x80;
  for (size_t i = 0; i < 8; ++i)
    input.back()[63 - i] = uint8_t((uint64_t(m.bytes) * 8) >> (8 * i));
  SHA256 hash;
  hash.Update(message.data(), message.size());
  uint8_t d[32];
  hash.DigestData(d);
  for (size_t i = 0; i < 32; ++i)
    m.digest[i / 4] |= uint32_t(d[i]) << (8 * (3 - i % 4));
  m.steps = instances(input);
  return m;
}

inline FixedMessage fixture(size_t blocks) {
  if (!blocks || blocks > 256) fail("benchmark supports 1..256 blocks");
  return fixture_bytes(blocks * 64 - 9);
}

}  // namespace proofs::gordiehowe::folding::sha256_step
#endif
