// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Kernel microbenchmarks of the device backend (gpu_backend.h) against the
// CPU routines on one thread, at the provers' table shapes. Prints one
// GPU_KERNEL line per case:
//   GPU_KERNEL hash=<alg> layout=<row|col> nrow= ncol= elt_bytes= bytes=
//     cpu_ms= gpu_ms= gpu_host_ms= gpu_device_ms= speedup=
// cpu_ms is OpenSSL's hardware SHA through the same column gather the
// Ligero prover uses (32 elements per Update) and the CPU tree; gpu_ms is
// the wall time of commit_columns, of which gpu_host_ms packs inputs and
// converts outputs and gpu_device_ms waits for the kernels. Each figure is
// the median of --reps runs after one warm-up.
//
//   gpu_kernel_bench [--reps N] [--max-mib M]

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#include <openssl/sha.h>

#include "gpu/gpu_backend.h"

namespace {
using Clock = std::chrono::steady_clock;
using proofs::gpu::HashAlg;

double ms_since(Clock::time_point t) {
  return std::chrono::duration<double, std::milli>(Clock::now() - t).count();
}
double median(std::vector<double> v) {
  std::sort(v.begin(), v.end());
  return v[v.size() / 2];
}

void host_commit(HashAlg alg, const proofs::gpu::TableView& t,
                 const uint8_t* prefix, size_t plen, uint8_t* heap) {
  const size_t dig = proofs::gpu::digest_bytes(alg), n = t.ncol;
  const size_t eb = 4 * t.elt_words;
  std::vector<uint8_t> buf(32 * eb);
  for (size_t j = 0; j < n; ++j) {
    SHA256_CTX c256;
    SHA512_CTX c384;
    if (alg == HashAlg::kSha256) {
      SHA256_Init(&c256);
      SHA256_Update(&c256, prefix + j * plen, plen);
    } else {
      SHA384_Init(&c384);
      SHA384_Update(&c384, prefix + j * plen, plen);
    }
    for (size_t i = 0; i < t.nrow; i += 32) {
      const size_t m = std::min<size_t>(32, t.nrow - i);
      for (size_t k = 0; k < m; ++k)
        std::memcpy(&buf[k * eb],
                    t.words + (i + k) * t.row_stride + j * t.col_stride, eb);
      if (alg == HashAlg::kSha256)
        SHA256_Update(&c256, buf.data(), m * eb);
      else
        SHA384_Update(&c384, buf.data(), m * eb);
    }
    if (alg == HashAlg::kSha256)
      SHA256_Final(heap + (n + j) * dig, &c256);
    else
      SHA384_Final(heap + (n + j) * dig, &c384);
  }
  uint8_t msg[1 + 96];
  msg[0] = 0x02;
  for (size_t i = n; i-- > 1;) {
    std::memcpy(msg + 1, heap + 2 * i * dig, 2 * dig);
    if (alg == HashAlg::kSha256)
      SHA256(msg, 1 + 2 * dig, heap + i * dig);
    else
      SHA384(msg, 1 + 2 * dig, heap + i * dig);
  }
}

void run_case(HashAlg alg, bool column_major, size_t nrow, size_t ncol,
              size_t elt_words, size_t plen, int reps) {
  const size_t dig = proofs::gpu::digest_bytes(alg);
  std::vector<uint32_t> tab(nrow * ncol * elt_words);
  uint64_t x = 0x9e3779b97f4a7c15ull;
  for (auto& w : tab) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    w = static_cast<uint32_t>(x);
  }
  std::vector<uint8_t> prefix(ncol * plen, 0x01);
  proofs::gpu::TableView view{tab.data(), nrow, ncol, elt_words,
                              column_major ? elt_words : ncol * elt_words,
                              column_major ? nrow * elt_words : elt_words};
  std::vector<uint8_t> want(2 * ncol * dig, 0), got(2 * ncol * dig, 0);
  std::vector<double> cpu, gpu, host, dev;
  for (int r = 0; r <= reps; ++r) {
    auto t0 = Clock::now();
    host_commit(alg, view, prefix.data(), plen, want.data());
    const double c = ms_since(t0);
    proofs::gpu::reset_stats();
    t0 = Clock::now();
    proofs::gpu::commit_columns(alg, view, prefix.data(), plen, plen,
                                got.data());
    const double g = ms_since(t0);
    const auto s = proofs::gpu::stats();
    if (got != want) {
      std::fprintf(stderr, "MISMATCH\n");
      std::exit(1);
    }
    if (r == 0) continue;  // warm-up
    cpu.push_back(c); gpu.push_back(g);
    host.push_back(s.host_ms); dev.push_back(s.device_ms);
  }
  const size_t bytes = nrow * ncol * elt_words * 4;
  std::printf("GPU_KERNEL hash=%s layout=%s nrow=%zu ncol=%zu elt_bytes=%zu "
              "bytes=%zu cpu_ms=%.3f gpu_ms=%.3f gpu_host_ms=%.3f "
              "gpu_device_ms=%.3f speedup=%.2f\n",
              alg == HashAlg::kSha256 ? "sha256" : "sha384",
              column_major ? "col" : "row", nrow, ncol, 4 * elt_words, bytes,
              median(cpu), median(gpu), median(host), median(dev),
              median(cpu) / median(gpu));
  std::fflush(stdout);
}
}  // namespace

int main(int argc, char** argv) {
  int reps = 5;
  size_t max_mib = 600;
  for (int i = 1; i + 1 < argc; i += 2) {
    const std::string a = argv[i];
    if (a == "--reps") reps = std::atoi(argv[i + 1]);
    if (a == "--max-mib") max_mib = std::strtoull(argv[i + 1], nullptr, 10);
  }
  if (!proofs::gpu::compiled()) {
    std::fprintf(stderr, "built without GORDIEHOWE_MLX\n");
    return 2;
  }
  proofs::gpu::set_mode(proofs::gpu::Mode::kForce);
  std::printf("GPU_KERNEL_DEVICE %s\n", proofs::gpu::description().c_str());
  struct Case { bool col; size_t nrow, ncol, words, plen; };
  const std::vector<Case> cases = {
      // The signed payment's two commitments (V2 ROM).
      {false, 32, 3072, 4, 33}, {false, 56, 9142, 4, 33},
      // Row-major tableaux of growing width and height.
      {false, 64, 1 << 12, 4, 33}, {false, 64, 1 << 14, 4, 33},
      {false, 256, 1 << 14, 4, 33}, {false, 256, 1 << 16, 4, 33},
      {false, 1024, 1 << 16, 4, 33}, {false, 256, 1 << 16, 8, 49},
      // The outer prover's 16-row tables of 32-byte elements.
      {true, 16, 1 << 10, 8, 1}, {true, 16, 1 << 12, 8, 1},
      {true, 16, 1 << 14, 8, 1}, {true, 16, 1 << 16, 8, 1},
      {true, 16, 1 << 18, 8, 1}, {true, 16, 1 << 20, 8, 1}};
  for (HashAlg alg : {HashAlg::kSha256, HashAlg::kSha384})
    for (const auto& c : cases) {
      if (c.nrow * c.ncol * c.words * 4 > (max_mib << 20)) continue;
      run_case(alg, c.col, c.nrow, c.ncol, c.words, c.plen, reps);
    }
  return 0;
}
