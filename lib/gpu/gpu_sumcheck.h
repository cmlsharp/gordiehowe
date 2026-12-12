// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Sumcheck rounds on the device backend (gpu_backend.h), over Goldilocks^2:
// the product sumcheck of two multilinear tables, whose rounds sum over
// pairs and then bind a variable. The tables stay on the device from round
// to round; each round returns its two field-valued sums to the host, which
// writes them to the transcript and draws the challenge before the fold, so
// a round costs one device completion.
//
// This is the measured building block of docs/gpu-prover.md's sumcheck
// section (gpu_kernel_bench --only sumcheck): no prover dispatches to it,
// because at the layer sizes of the present systems a round's device
// completion costs more than the round on a CPU core.

#ifndef PRIVACY_PROOFS_ZK_LIB_GPU_GPU_SUMCHECK_H_
#define PRIVACY_PROOFS_ZK_LIB_GPU_GPU_SUMCHECK_H_

#include <cstddef>
#include <cstdint>
#include <memory>

namespace proofs::gpu {

// An element of F_{p^2} is {re, im}, canonical residues: Fp64G2::Elt.
class Gl2Sumcheck {
 public:
  // Copies the tables A and B of N elements each to the device; N is a
  // power of two, at least 2.
  Gl2Sumcheck(const uint64_t* a, const uint64_t* b, size_t n);
  ~Gl2Sumcheck();
  Gl2Sumcheck(const Gl2Sumcheck&) = delete;
  Gl2Sumcheck& operator=(const Gl2Sumcheck&) = delete;

  size_t size() const { return n_; }
  // The current round's sums over the pairs (2i, 2i + 1):
  //   sums[0..1] = sum a[2i] b[2i],
  //   sums[2..3] = sum (a[2i+1] - a[2i]) (b[2i+1] - b[2i]).
  void round(uint64_t sums[4]);
  // Binds the round's variable at R: both tables halve.
  void fold(const uint64_t r[2]);
  // The current tables, back to the host (N elements each): the hand-over
  // to the CPU for the short late rounds.
  void read(uint64_t* a, uint64_t* b);

 private:
  struct State;
  std::unique_ptr<State> state_;
  size_t n_;
};

}  // namespace proofs::gpu

#endif  // PRIVACY_PROOFS_ZK_LIB_GPU_GPU_SUMCHECK_H_
