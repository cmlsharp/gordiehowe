// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The device backend of a build without GORDIEHOWE_MLX (gpu_backend.h):
// no device, so the mode is always off and no caller reaches an entry point.

#include "gpu/gpu_backend.h"
#include "gpu/gpu_sumcheck.h"

namespace proofs::gpu {
namespace {
[[noreturn]] void refuse() {
  throw DeviceError("gpu: this build has no device backend");
}
}  // namespace

bool compiled() { return false; }
Mode mode() { return Mode::kOff; }
void set_mode(Mode m) {
  if (m != Mode::kOff) refuse();
}
std::string description() { return ""; }
ScopedCpuOnly::ScopedCpuOnly() : previous_(false) {}
ScopedCpuOnly::~ScopedCpuOnly() {}
Stats stats() { return {}; }
void reset_stats() {}
Crossover crossover(bool) {
  return {SIZE_MAX, SIZE_MAX, SIZE_MAX, SIZE_MAX};
}
bool binary_arithmetic_pays() { return false; }
void binary_coset_fft(const BinaryCode&, const uint32_t*, size_t, size_t,
                      uint32_t*, size_t) {
  refuse();
}
void commit_columns(HashAlg, const TableView&, const uint8_t*, size_t, size_t,
                    uint8_t*) {
  refuse();
}
void merkle_tree(HashAlg, uint8_t*, size_t) { refuse(); }
void commit_messages(HashAlg, const uint8_t*, size_t, size_t, size_t,
                     uint8_t*) {
  refuse();
}
void hash_messages(HashAlg, const uint8_t*, size_t, size_t, size_t, uint8_t*) {
  refuse();
}
void extend_rows(const GoldilocksCode&, uint64_t*, size_t, size_t) { refuse(); }
void goldilocks_mul(const uint64_t*, const uint64_t*, size_t, uint64_t*,
                    size_t) {
  refuse();
}
void binary_mul(size_t, const uint32_t*, const uint32_t*, size_t, uint32_t*,
                size_t) {
  refuse();
}
struct Gl2Sumcheck::State {};
Gl2Sumcheck::Gl2Sumcheck(const uint64_t*, const uint64_t*, size_t n) : n_(n) {
  refuse();
}
Gl2Sumcheck::~Gl2Sumcheck() {}
void Gl2Sumcheck::round(uint64_t*) { refuse(); }
void Gl2Sumcheck::fold(const uint64_t*) { refuse(); }
void Gl2Sumcheck::read(uint64_t*, uint64_t*) { refuse(); }
}  // namespace proofs::gpu
