// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The device backend's entry points (gpu_backend.h) on the device, against
// the CPU code (gpu_backend_checks.h). Without a device backend
// (GORDIEHOWE_MLX=OFF) every test is skipped; kernel_host_test.cc runs the
// same checks on the kernels' host rendering in every build.

#include "gpu/gpu_backend.h"

#include "gpu/gpu_backend_checks.h"
#include "gpu/gpu_sumcheck.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

struct DeviceApi {
  void commit_columns(gpu::HashAlg alg, const gpu::TableView& t,
                      const uint8_t* prefix, size_t prefix_len,
                      size_t prefix_stride, uint8_t* heap) const {
    gpu::commit_columns(alg, t, prefix, prefix_len, prefix_stride, heap);
  }
  void merkle_tree(gpu::HashAlg alg, uint8_t* heap, size_t n) const {
    gpu::merkle_tree(alg, heap, n);
  }
  void commit_messages(gpu::HashAlg alg, const uint8_t* msgs, size_t msg_len,
                       size_t msg_stride, size_t n, uint8_t* heap) const {
    gpu::commit_messages(alg, msgs, msg_len, msg_stride, n, heap);
  }
  void hash_messages(gpu::HashAlg alg, const uint8_t* msgs, size_t msg_len,
                     size_t msg_stride, size_t n, uint8_t* digests) const {
    gpu::hash_messages(alg, msgs, msg_len, msg_stride, n, digests);
  }
  void extend_rows(const gpu::GoldilocksCode& c, uint64_t* rows, size_t nrows,
                   size_t row_stride) const {
    gpu::extend_rows(c, rows, nrows, row_stride);
  }
  void goldilocks_mul(const uint64_t* a, const uint64_t* b, size_t n,
                      uint64_t* out) const {
    gpu::goldilocks_mul(a, b, n, out);
  }
  void binary_mul(size_t limbs, const uint32_t* a, const uint32_t* b, size_t n,
                  uint32_t* out) const {
    gpu::binary_mul(limbs, a, b, n, out);
  }
  void binary_coset_fft(const gpu::BinaryCode& c, const uint32_t* coeffs,
                        size_t coeff_stride, size_t nrows, uint32_t* out,
                        size_t out_stride) const {
    gpu::binary_coset_fft(c, coeffs, coeff_stride, nrows, out, out_stride);
  }
  std::unique_ptr<gpu::Gl2Sumcheck> gl2_open(const uint64_t* a,
                                             const uint64_t* b,
                                             size_t n) const {
    return std::make_unique<gpu::Gl2Sumcheck>(a, b, n);
  }
};

class GpuBackend : public testing::Test {
 protected:
  void SetUp() override {
    if (!gpu::compiled()) GTEST_SKIP() << "built without GORDIEHOWE_MLX";
    gpu::set_mode(gpu::Mode::kForce);
  }
  void TearDown() override {
    if (gpu::compiled()) gpu::set_mode(gpu::Mode::kOff);
  }
  DeviceApi api;
};

TEST_F(GpuBackend, CommitMatchesHostOnProverLayouts) {
  gpu_checks::commit_matches_host(api);
}
TEST_F(GpuBackend, TreeShapes) { gpu_checks::tree_shapes(api); }
TEST_F(GpuBackend, TreeMatchesBasicMerkleTree) {
  gpu_checks::tree_matches_basic_merkle_tree(api);
}
TEST_F(GpuBackend, MessagesOfEveryLengthClass) {
  gpu_checks::messages_of_every_length_class(api);
}
TEST_F(GpuBackend, SerializedCommitMatchesHost) {
  gpu_checks::serialized_commit_matches_host(api);
}
TEST_F(GpuBackend, GoldilocksProducts) { gpu_checks::goldilocks_products(api); }
TEST_F(GpuBackend, BinaryFieldProducts) {
  gpu_checks::binary_field_products(api);
}
TEST_F(GpuBackend, ExtendRowsMatchesSubgroupReedSolomon) {
  gpu_checks::extend_rows_matches_subgroup_reed_solomon(api);
}
TEST_F(GpuBackend, BinaryCosetsMatchLch14) {
  gpu_checks::binary_cosets_match_lch14(api);
}

TEST_F(GpuBackend, Gl2SumcheckMatchesHost) {
  gpu_checks::gl2_sumcheck_matches_host(api);
}

TEST_F(GpuBackend, FieldMemoryIsEncoding) {
  EXPECT_TRUE(gpu::memory_is_encoding(GF2_128<>()));
  EXPECT_TRUE(gpu::memory_is_encoding(GF2_256<>()));
  EXPECT_TRUE(gpu::memory_is_encoding(goldilocks_base()));
  EXPECT_TRUE(gpu::memory_is_encoding(Fp64G2()));
  EXPECT_TRUE(gpu::memory_is_encoding(Fp64G4()));
}

TEST_F(GpuBackend, ScopedCpuOnlyTurnsTheDeviceOff) {
  EXPECT_TRUE(gpu::on());
  {
    gpu::ScopedCpuOnly cpu;
    EXPECT_FALSE(gpu::on());
  }
  EXPECT_TRUE(gpu::on());
}

}  // namespace
}  // namespace proofs
