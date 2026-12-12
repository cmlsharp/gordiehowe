// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Kernel microbenchmarks of the device backend (gpu_backend.h) against the
// CPU routines on one thread, at the provers' table shapes. Each figure is
// the median of --reps runs after one warm-up. One line per case:
//
//   GPU_KERNEL hash=<alg> layout=<row|col> nrow= ncol= elt_bytes= bytes=
//     cpu_ms= gpu_ms= gpu_host_ms= gpu_device_ms= speedup=
//       A commitment: cpu_ms is OpenSSL's hardware SHA through the column
//       gather the Ligero prover uses (32 elements per Update) and the CPU
//       tree; gpu_ms is the wall time of commit_columns, of which
//       gpu_host_ms packs inputs and converts outputs and gpu_device_ms
//       waits for the kernels.
//   GPU_MUL field=<name> n= cpu_mul_per_s= gpu_mul_per_s= ratio=
//       Elementwise products: the field class's mulf on one core against
//       the product kernel (device time only, 16 products per element so
//       that the dispatch does not dominate).
//   GPU_EXTEND field=<name> rows= n= m= cpu_ms= gpu_ms= speedup=
//       Reed-Solomon row extension: the encoder's interpolate on one core
//       against extend_rows (Goldilocks) or, for binary fields, the cosets
//       past the first by LCH14::FFT against binary_coset_fft.
//
//   GPU_SUMCHECK log_n= cpu_ms= gpu_ms= hybrid_ms= handover= speedup=
//       A whole product sumcheck of two tables of 2^log_n Goldilocks^2
//       elements (gpu_sumcheck.h): Fp64G2 on one core; every round on the
//       device; and the best hybrid, the device while a table has more
//       than 2^handover elements and the CPU after (speedup is the CPU's
//       time over the hybrid's). GPU_SUMCHECK_ROUND lines give one round
//       with its fold at each size, CPU against device.
//
//   gpu_kernel_bench [--reps N] [--max-mib M] [--only hash|mul|extend|sumcheck]

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#include <openssl/sha.h>

#include "algebra/fp_goldilocks.h"
#include "algebra/fp_goldilocks4.h"
#include "algebra/reed_solomon_fp.h"
#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gf2k/lch14.h"
#include "gpu/gpu_backend.h"
#include "gpu/gpu_sumcheck.h"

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
// One core's products per second: N elements, REPS passes of a *= b.
template <class F>
double cpu_mul_rate(const F& f, size_t n, int reps) {
  uint8_t c = 1;
  const auto fill = [&](size_t m, uint8_t* b) {
    for (size_t i = 0; i < m; ++i) b[i] = (c = c * 167 + 13);
  };
  std::vector<typename F::Elt> a(n), b(n);
  for (size_t i = 0; i < n; ++i) {
    a[i] = f.sample(fill);
    b[i] = f.sample(fill);
  }
  std::vector<double> t;
  for (int r = 0; r < reps; ++r) {
    const auto t0 = Clock::now();
    for (int k = 0; k < 16; ++k)
      for (size_t i = 0; i < n; ++i) f.mul(a[i], b[i]);
    t.push_back(ms_since(t0));
  }
  return 16.0 * n / (median(t) / 1e3);
}

void run_mul(int reps) {
  using namespace proofs;
  const size_t n = size_t{1} << 20;
  std::vector<uint64_t> a(n), b(n), out(n);
  uint64_t x = 0x9e3779b97f4a7c15ull;
  for (size_t i = 0; i < n; ++i) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    a[i] = x % Fp64G::kP;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    b[i] = x % Fp64G::kP;
  }
  const auto device_rate = [&](auto&& call, double per_call) {
    std::vector<double> t;
    for (int r = 0; r <= reps; ++r) {
      gpu::reset_stats();
      call();
      if (r) t.push_back(gpu::stats().device_ms);
    }
    return per_call / (median(t) / 1e3);
  };
  const auto report = [](const char* name, size_t count, double cpu,
                         double dev) {
    std::printf("GPU_MUL field=%s n=%zu cpu_mul_per_s=%.3e gpu_mul_per_s=%.3e "
                "ratio=%.2f\n", name, count, cpu, dev, dev / cpu);
    std::fflush(stdout);
  };
  report("Goldilocks", n, cpu_mul_rate(goldilocks_base(), n, reps),
         device_rate([&] { gpu::goldilocks_mul(a.data(), b.data(), n,
                                               out.data(), 16); }, 16.0 * n));
  for (size_t limbs : {size_t{4}, size_t{8}}) {
    std::vector<uint32_t> p(n * limbs), q(n * limbs), r(n * limbs);
    for (auto& w : p) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; w = uint32_t(x); }
    for (auto& w : q) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; w = uint32_t(x); }
    const double dev = device_rate(
        [&] { gpu::binary_mul(limbs, p.data(), q.data(), n, r.data(), 16); },
        16.0 * n);
    if (limbs == 4)
      report("GF(2^128)", n, cpu_mul_rate(GF2_128<>(), n, reps), dev);
    else
      report("GF(2^256)", n, cpu_mul_rate(GF2_256<>(), n, reps), dev);
  }
}

template <class Field, class Factory>
void run_goldilocks_extend(const char* name, const Factory& factory,
                           size_t comps, size_t rows, size_t n, size_t m,
                           int reps) {
  using Elt = typename Field::Elt;
  std::vector<Elt> base(rows * m), work;
  auto* raw = reinterpret_cast<uint64_t*>(base.data());
  uint64_t x = 0x243f6a8885a308d3ull;
  for (size_t i = 0; i < rows * m * comps; ++i) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    raw[i] = x % proofs::Fp64G::kP;
  }
  const auto interp = factory.make(n, m);
  const auto code = *interp->device_code();
  std::vector<double> cpu, dev;
  std::vector<Elt> want;
  for (int r = 0; r <= reps; ++r) {
    work = base;
    auto t0 = Clock::now();
    for (size_t i = 0; i < rows; ++i) interp->interpolate(&work[i * m]);
    const double c = ms_since(t0);
    want = work;
    work = base;
    t0 = Clock::now();
    proofs::gpu::extend_rows(code, reinterpret_cast<uint64_t*>(work.data()),
                             rows, m);
    const double g = ms_since(t0);
    if (std::memcmp(work.data(), want.data(), rows * m * sizeof(Elt)) != 0) {
      std::fprintf(stderr, "MISMATCH\n");
      std::exit(1);
    }
    if (r) { cpu.push_back(c); dev.push_back(g); }
  }
  std::printf("GPU_EXTEND field=%s rows=%zu n=%zu m=%zu cpu_ms=%.3f "
              "gpu_ms=%.3f speedup=%.2f\n", name, rows, n, m, median(cpu),
              median(dev), median(cpu) / median(dev));
  std::fflush(stdout);
}

template <class F>
void run_binary_cosets(const char* name, const F& f, size_t limbs, size_t rows,
                       unsigned l, size_t nc, int reps) {
  using Elt = typename F::Elt;
  const proofs::LCH14<F> fft(f);
  const size_t n = size_t{1} << l;
  unsigned bits = l + 1;
  while ((uint64_t{1} << bits) < ((1 + nc) << l)) ++bits;
  std::vector<Elt> what(l * bits);
  for (unsigned i = 0; i < l; ++i)
    for (unsigned j = 0; j < bits; ++j) what[i * bits + j] = fft.WHat_DEBUG(i, j);
  uint8_t c = 1;
  const auto fill = [&](size_t m, uint8_t* b) {
    for (size_t i = 0; i < m; ++i) b[i] = (c = c * 167 + 13);
  };
  std::vector<Elt> coeffs(rows * n), want(rows * nc * n), got(rows * nc * n);
  for (auto& e : coeffs) e = f.sample(fill);
  proofs::gpu::BinaryCode code;
  code.limbs = limbs; code.l = l; code.first = 1; code.nc = nc;
  code.bits = bits;
  code.what = reinterpret_cast<const uint32_t*>(what.data());
  std::vector<double> cpu, dev;
  for (int r = 0; r <= reps; ++r) {
    auto t0 = Clock::now();
    for (size_t i = 0; i < rows; ++i)
      for (size_t k = 0; k < nc; ++k) {
        std::copy_n(&coeffs[i * n], n, &want[(i * nc + k) * n]);
        fft.FFT(l, (1 + k) << l, &want[(i * nc + k) * n]);
      }
    const double cms = ms_since(t0);
    t0 = Clock::now();
    proofs::gpu::binary_coset_fft(
        code, reinterpret_cast<const uint32_t*>(coeffs.data()), n * limbs,
        rows, reinterpret_cast<uint32_t*>(got.data()), nc * n * limbs);
    const double g = ms_since(t0);
    if (std::memcmp(got.data(), want.data(), got.size() * sizeof(Elt)) != 0) {
      std::fprintf(stderr, "MISMATCH\n");
      std::exit(1);
    }
    if (r) { cpu.push_back(cms); dev.push_back(g); }
  }
  std::printf("GPU_EXTEND field=%s rows=%zu n=%zu m=%zu cpu_ms=%.3f "
              "gpu_ms=%.3f speedup=%.2f\n", name, rows, n, (1 + nc) * n,
              median(cpu), median(dev), median(cpu) / median(dev));
  std::fflush(stdout);
}

void run_extend(int reps) {
  using namespace proofs;
  const Fp64G& base = goldilocks_base();
  const SubgroupReedSolomonFactory<Fp64G> f1(goldilocks_root_2_32(), 32, base);
  const Fp64G2ReedSolomonFactory<SubgroupReedSolomonFactory<Fp64G>> f2(f1);
  const Fp64G4ReedSolomonFactory<SubgroupReedSolomonFactory<Fp64G>> f4(f1);
  // The signed payment's odd rows, then wider and taller tableaux.
  run_goldilocks_extend<Fp64G2>("Goldilocks^2", f2, 2, 32, 1024, 4095, reps);
  run_goldilocks_extend<Fp64G2>("Goldilocks^2", f2, 2, 64, 4096, 16383, reps);
  run_goldilocks_extend<Fp64G2>("Goldilocks^2", f2, 2, 128, 16384, 65535, reps);
  run_goldilocks_extend<Fp64G2>("Goldilocks^2", f2, 2, 256, 65536, 262143, reps);
  run_goldilocks_extend<Fp64G4>("Goldilocks^4", f4, 4, 64, 4096, 16383, reps);
  run_goldilocks_extend<Fp64G4>("Goldilocks^4", f4, 4, 128, 16384, 65535, reps);
  run_binary_cosets("GF(2^128)", GF2_128<>(), 4, 56, 11, 6, reps);
  run_binary_cosets("GF(2^128)", GF2_128<>(), 4, 256, 13, 3, reps);
  run_binary_cosets("GF(2^256)", GF2_256<>(), 8, 16, 14, 3, reps);
}
// The rounds of a product sumcheck on one core, from tables of N elements
// down to STOP (1 for the whole sumcheck); the challenges are fixed.
double cpu_sumcheck(const proofs::Fp64G2& f,
                    std::vector<proofs::Fp64G2::Elt>& a,
                    std::vector<proofs::Fp64G2::Elt>& b, size_t n, size_t stop,
                    uint64_t* check) {
  using Elt = proofs::Fp64G2::Elt;
  const Elt r{{0x123456789abcdefull}, {0xfedcba987654321ull}};
  const auto t0 = Clock::now();
  while (n > stop) {
    Elt s0 = f.zero(), s2 = f.zero();
    for (size_t i = 0; i < n / 2; ++i) {
      f.add(s0, f.mulf(a[2 * i], b[2 * i]));
      f.add(s2, f.mulf(f.subf(a[2 * i + 1], a[2 * i]),
                       f.subf(b[2 * i + 1], b[2 * i])));
    }
    *check ^= s0.re.n ^ s2.im.n;
    for (size_t i = 0; i < n / 2; ++i) {
      a[i] = f.addf(a[2 * i], f.mulf(r, f.subf(a[2 * i + 1], a[2 * i])));
      b[i] = f.addf(b[2 * i], f.mulf(r, f.subf(b[2 * i + 1], b[2 * i])));
    }
    n /= 2;
  }
  return ms_since(t0);
}

void run_sumcheck(int reps) {
  using namespace proofs;
  using Elt = Fp64G2::Elt;
  const Fp64G2 f;
  const uint64_t r[2] = {0x123456789abcdefull, 0xfedcba987654321ull};
  for (unsigned log_n : {12u, 14u, 16u, 18u, 20u, 22u}) {
    const size_t n = size_t{1} << log_n;
    std::vector<Elt> a0(n), b0(n);
    uint64_t x = 0x9e3779b97f4a7c15ull;
    for (size_t i = 0; i < n; ++i) {
      x ^= x << 13; x ^= x >> 7; x ^= x << 17;
      a0[i] = Elt{{x % Fp64G::kP}, {(x >> 7) % Fp64G::kP}};
      x ^= x << 13; x ^= x >> 7; x ^= x << 17;
      b0[i] = Elt{{x % Fp64G::kP}, {(x >> 9) % Fp64G::kP}};
    }
    // The device from 2^log_n down to 2^handover elements, then the CPU.
    const auto hybrid = [&](unsigned handover, uint64_t* check) {
      std::vector<Elt> a = a0, b = b0;
      const auto t0 = Clock::now();
      size_t size = n;
      if (handover < log_n) {
        gpu::Gl2Sumcheck s(reinterpret_cast<const uint64_t*>(a.data()),
                           reinterpret_cast<const uint64_t*>(b.data()), n);
        while (s.size() > (size_t{1} << handover)) {
          uint64_t sums[4];
          s.round(sums);
          *check ^= sums[0] ^ sums[3];
          s.fold(r);
        }
        size = s.size();
        if (size > 1)
          s.read(reinterpret_cast<uint64_t*>(a.data()),
                 reinterpret_cast<uint64_t*>(b.data()));
      }
      const double device = ms_since(t0);
      return device + cpu_sumcheck(f, a, b, size, 1, check);
    };
    std::vector<double> cpu, dev;
    std::vector<std::vector<double>> hyb(log_n + 1);
    uint64_t want = 0;
    for (int rep = 0; rep <= reps; ++rep) {
      std::vector<Elt> a = a0, b = b0;
      uint64_t c = 0;
      const double t = cpu_sumcheck(f, a, b, n, 1, &c);
      want = c;
      uint64_t d = 0;
      const double g = hybrid(0, &d);
      if (d != c) {
        std::fprintf(stderr, "MISMATCH\n");
        std::exit(1);
      }
      if (rep) { cpu.push_back(t); dev.push_back(g); }
      for (unsigned h = 8; h < log_n; h += 2) {
        uint64_t e = 0;
        const double v = hybrid(h, &e);
        if (e != want) {
          std::fprintf(stderr, "MISMATCH\n");
          std::exit(1);
        }
        if (rep) hyb[h].push_back(v);
      }
    }
    double best = median(cpu);
    unsigned best_h = log_n;
    for (unsigned h = 8; h < log_n; h += 2)
      if (median(hyb[h]) < best) {
        best = median(hyb[h]);
        best_h = h;
      }
    std::printf("GPU_SUMCHECK log_n=%u cpu_ms=%.3f gpu_ms=%.3f hybrid_ms=%.3f "
                "handover=%u speedup=%.2f\n", log_n, median(cpu), median(dev),
                best, best_h, median(cpu) / best);
    // One round with its fold at this size.
    std::vector<double> rc, rg;
    for (int rep = 0; rep <= reps; ++rep) {
      std::vector<Elt> a = a0, b = b0;
      uint64_t c = 0;
      const double t = cpu_sumcheck(f, a, b, n, n / 2, &c);
      gpu::Gl2Sumcheck s(reinterpret_cast<const uint64_t*>(a0.data()),
                         reinterpret_cast<const uint64_t*>(b0.data()), n);
      uint64_t sums[4];
      s.round(sums);  // the first completion also uploads the tables
      const auto t0 = Clock::now();
      s.fold(r);
      if (s.size() > 1) s.round(sums);
      const double g = ms_since(t0);
      if (rep) { rc.push_back(t); rg.push_back(g); }
    }
    std::printf("GPU_SUMCHECK_ROUND log_n=%u cpu_round_ms=%.4f "
                "gpu_fold_and_next_round_ms=%.4f\n", log_n, median(rc),
                median(rg));
    std::fflush(stdout);
  }
}
}  // namespace

int main(int argc, char** argv) {
  int reps = 5;
  size_t max_mib = 600;
  std::string only;
  for (int i = 1; i + 1 < argc; i += 2) {
    const std::string a = argv[i];
    if (a == "--reps") reps = std::atoi(argv[i + 1]);
    if (a == "--max-mib") max_mib = std::strtoull(argv[i + 1], nullptr, 10);
    if (a == "--only") only = argv[i + 1];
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
  if (only.empty() || only == "hash")
    for (HashAlg alg : {HashAlg::kSha256, HashAlg::kSha384})
      for (const auto& c : cases) {
        if (c.nrow * c.ncol * c.words * 4 > (max_mib << 20)) continue;
        run_case(alg, c.col, c.nrow, c.ncol, c.words, c.plen, reps);
      }
  if (only.empty() || only == "mul") run_mul(reps);
  if (only.empty() || only == "extend") run_extend(reps);
  if (only.empty() || only == "sumcheck") run_sumcheck(reps);
  return 0;
}
