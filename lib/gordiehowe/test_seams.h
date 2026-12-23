// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// GordieHowe: the defaults of the proof options' test seams
// (BasicProveOptions in system.h). A seam changes how a proof is made, never
// whether it verifies; each is off unless a driver turns it on. A driver that
// cannot reach every ProveOptions of a process (the test and bench binaries'
// environment, testing/env_options_testing.cc) sets the defaults once,
// before the first proof; any other caller sets the option itself.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TEST_SEAMS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TEST_SEAMS_H_

#include <cstdint>
#include <optional>

namespace proofs::gordiehowe {

struct ProveSeams {
  // Fixed-seed proofs, for byte-identity checks between builds: the proof
  // draws its randomness from std::mt19937_64 seeded with the value,
  // restarted per proof, in place of the caller's engine, and prints
  //   GH_PROOF_DIGEST <SHA-256 of the proof, hex> bytes=<size>
  // The proof repeats across runs in every mode. Single-threaded and with
  // SERIAL_COMMITMENTS the commitments draw from the stream in domain order,
  // so the two give the same proof; on the pool each domain's commitment
  // draws from its own stream, seeded from the stream in domain order before
  // the dispatch (system.h), which gives another proof, one that does not
  // depend on the schedule. Without the seam the pool's commitments draw
  // from their threads' engines over OpenSSL's CSPRNG (threads.h).
  std::optional<uint64_t> fixed_seed;
  // The commitments' computations in domain order on the calling thread,
  // even in multi-threaded mode. The proof does not change.
  bool serial_commitments = false;
};

namespace internal {
inline ProveSeams &mutable_prove_seam_defaults() {
  static ProveSeams s;
  return s;
}
}  // namespace internal

// The defaults of every BasicProveOptions made after the call.
inline const ProveSeams &prove_seam_defaults() {
  return internal::mutable_prove_seam_defaults();
}
inline void set_prove_seam_defaults(const ProveSeams &s) {
  internal::mutable_prove_seam_defaults() = s;
}

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TEST_SEAMS_H_
