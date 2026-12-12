// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The device backend's pipelines (pipelines.h) over the kernels' host
// rendering: gpu_kernel_emit writes every kernel (kernel_source.h) as a C++
// function in the CUDA dialect's spelling, and the executor below runs it
// once per device thread, over a grid rounded up to whole blocks of 256 as
// a CUDA launch is. The checks are the device's (gpu_backend_checks.h), so
// a build without a device, on any host, tests the kernels' logic, their
// grid guards and the pipelines around them.

#include <algorithm>
#include <cstdint>
#include <map>
#include <memory>
#include <vector>

#include "gpu/gpu_backend.h"
#include "gpu/gpu_backend_checks.h"
#include "gpu/kernel_source.h"
#include "gpu/pipelines.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

namespace host_kernels {
#include "host_kernels.inc"
}  // namespace host_kernels

class HostExec {
 public:
  // 64-bit storage, so that either element type is aligned.
  using Arr = std::shared_ptr<std::vector<uint64_t>>;

  template <class Fill>
  Arr alloc32(size_t n, Fill fill) {
    auto a = std::make_shared<std::vector<uint64_t>>((n + 1) / 2, 0);
    fill(reinterpret_cast<uint32_t*>(a->data()));
    return a;
  }
  template <class Fill>
  Arr alloc64(size_t n, Fill fill) {
    auto a = std::make_shared<std::vector<uint64_t>>(n, 0);
    fill(a->data());
    return a;
  }
  Arr wrap32(const uint32_t* p, size_t n) {
    return alloc32(n, [&](uint32_t* d) { std::copy_n(p, n, d); });
  }
  Arr run(gpu::kernels::Kernel k, std::vector<Arr> inputs, size_t threads,
          size_t out_values) {
    // A guard value past the output catches a write outside it.
    const size_t words = specs_[k].output == gpu::kernels::Ty::kU32
                             ? (out_values + 1) / 2
                             : out_values;
    auto out = std::make_shared<std::vector<uint64_t>>(words + 1, 0);
    (*out)[words] = kGuard;
    const uint32_t lim = static_cast<uint32_t>(threads);
    std::vector<const void*> in;
    for (const auto& a : inputs) in.push_back(a->data());
    in.push_back(&lim);
    const size_t launched = (threads + 255) / 256 * 256;
    for (size_t rank = 0; rank < launched; ++rank) {
      host_kernels::gh_thread_rank = static_cast<unsigned>(rank);
      host_kernels::gh_host_kernels[k](in.data(), out->data());
    }
    if ((*out)[words] != kGuard)
      throw gpu::DeviceError("host kernel wrote past its output");
    return out;
  }
  double eval(std::vector<Arr>&) { return 0; }
  const uint32_t* data32(const Arr& a) {
    return reinterpret_cast<const uint32_t*>(a->data());
  }
  const uint64_t* data64(const Arr& a) { return a->data(); }
  std::map<gpu::pipelines::TableKey, std::vector<Arr>>& tables() {
    return tables_;
  }

 private:
  static constexpr uint64_t kGuard = 0x6775617264ull;
  std::vector<gpu::kernels::KernelSpec> specs_ = gpu::kernels::kernel_specs();
  std::map<gpu::pipelines::TableKey, std::vector<Arr>> tables_;
};

// gpu_sumcheck.h's session over the host executor.
class HostSumcheck {
 public:
  HostSumcheck(HostExec& x, const uint64_t* a, const uint64_t* b, size_t n)
      : x_(x), n_(n) {
    const auto copy = [&](const uint64_t* src) {
      return x_.alloc64(2 * n, [&](uint64_t* d) {
        std::copy_n(src, 2 * n, d);
      });
    };
    a_ = copy(a);
    b_ = copy(b);
  }
  size_t size() const { return n_; }
  void round(uint64_t sums[4]) {
    gpu::pipelines::gl2_round(x_, a_, b_, n_, sums);
  }
  void fold(const uint64_t r[2]) {
    a_ = gpu::pipelines::gl2_fold(x_, a_, r, n_);
    b_ = gpu::pipelines::gl2_fold(x_, b_, r, n_);
    n_ /= 2;
  }
  void read(uint64_t* a, uint64_t* b) {
    std::copy_n(x_.data64(a_), 2 * n_, a);
    std::copy_n(x_.data64(b_), 2 * n_, b);
  }

 private:
  HostExec& x_;
  HostExec::Arr a_, b_;
  size_t n_;
};

struct HostApi {
  mutable HostExec x;
  std::unique_ptr<HostSumcheck> gl2_open(const uint64_t* a, const uint64_t* b,
                                         size_t n) const {
    return std::make_unique<HostSumcheck>(x, a, b, n);
  }
  void commit_columns(gpu::HashAlg alg, const gpu::TableView& t,
                      const uint8_t* prefix, size_t prefix_len,
                      size_t prefix_stride, uint8_t* heap) const {
    gpu::pipelines::commit_columns(x, alg, t, prefix, prefix_len,
                                   prefix_stride, heap);
  }
  void merkle_tree(gpu::HashAlg alg, uint8_t* heap, size_t n) const {
    gpu::pipelines::merkle_tree(x, alg, heap, n);
  }
  void commit_messages(gpu::HashAlg alg, const uint8_t* msgs, size_t msg_len,
                       size_t msg_stride, size_t n, uint8_t* heap) const {
    gpu::pipelines::commit_messages(x, alg, msgs, msg_len, msg_stride, n, heap);
  }
  void hash_messages(gpu::HashAlg alg, const uint8_t* msgs, size_t msg_len,
                     size_t msg_stride, size_t n, uint8_t* digests) const {
    gpu::pipelines::hash_messages(x, alg, msgs, msg_len, msg_stride, n,
                                  digests);
  }
  void extend_rows(const gpu::GoldilocksCode& c, uint64_t* rows, size_t nrows,
                   size_t row_stride) const {
    gpu::pipelines::extend_rows(x, c, rows, nrows, row_stride);
  }
  void goldilocks_mul(const uint64_t* a, const uint64_t* b, size_t n,
                      uint64_t* out) const {
    gpu::pipelines::goldilocks_mul(x, a, b, n, out);
  }
  void binary_mul(size_t limbs, const uint32_t* a, const uint32_t* b, size_t n,
                  uint32_t* out) const {
    gpu::pipelines::binary_mul(x, limbs, a, b, n, out);
  }
  void binary_coset_fft(const gpu::BinaryCode& c, const uint32_t* coeffs,
                        size_t coeff_stride, size_t nrows, uint32_t* out,
                        size_t out_stride) const {
    gpu::pipelines::binary_coset_fft(x, c, coeffs, coeff_stride, nrows, out,
                                     out_stride);
  }
};

TEST(KernelHost, CommitMatchesHostOnProverLayouts) {
  gpu_checks::commit_matches_host(HostApi());
}
TEST(KernelHost, TreeShapes) { gpu_checks::tree_shapes(HostApi()); }
TEST(KernelHost, TreeMatchesBasicMerkleTree) {
  gpu_checks::tree_matches_basic_merkle_tree(HostApi());
}
TEST(KernelHost, MessagesOfEveryLengthClass) {
  gpu_checks::messages_of_every_length_class(HostApi());
}
TEST(KernelHost, SerializedCommitMatchesHost) {
  gpu_checks::serialized_commit_matches_host(HostApi());
}
TEST(KernelHost, GoldilocksProducts) {
  gpu_checks::goldilocks_products(HostApi());
}
TEST(KernelHost, BinaryFieldProducts) {
  gpu_checks::binary_field_products(HostApi());
}
TEST(KernelHost, ExtendRowsMatchesSubgroupReedSolomon) {
  gpu_checks::extend_rows_matches_subgroup_reed_solomon(HostApi());
}
TEST(KernelHost, BinaryCosetsMatchLch14) {
  gpu_checks::binary_cosets_match_lch14(HostApi());
}

TEST(KernelHost, Gl2SumcheckMatchesHost) {
  gpu_checks::gl2_sumcheck_matches_host(HostApi());
}

}  // namespace
}  // namespace proofs
