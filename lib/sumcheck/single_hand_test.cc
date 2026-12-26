// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The kernels of the single-hand sumcheck (sumcheck/single_hand.h) against
// their definitions, over Fp24_6 (whose products go in batches,
// algebra/mul_batch.h) and a prime field (one product at a time), serially
// and in chunks on threads, at sizes on both sides of the batch width and
// the stage length:
//   monomials   mm[i] = prod_j z_j^(bit_j(i))
//   fold        dst[i] = src[2i] + z src[2i+1], an unpaired last entry copied
//   round_sums  c0 = sum q[2i] w[2i], p1 = sum (q[2i] + q[2i+1]) (w[2i] +
//               w[2i+1]), an unpaired last entry's q w added to both
//   combine     a[i] = mm[i] + alpha qr[i]
//   pass        out[o] = sum over the terms adding into o of k_t x[in_t],
//               k_t the gate weight, its multiple by a constant, or an
//               assertion weight; entries no term adds into are zero
// Each reference multiplies one pair at a time with the field's own mulf.

#include <stddef.h>

#include <array>
#include <cstdint>
#include <functional>
#include <random>
#include <thread>
#include <vector>

#include "algebra/fp.h"
#include "algebra/fp24.h"
#include "algebra/fp24_6.h"
#include "sumcheck/single_hand.h"
#include "util/parallel.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

const Fp24 base24(8380417);
const Fp24_6 ext24(base24, 7);
const Fp<1> fp64("18446744073709551557");

std::mt19937_64 gen(31);

Fp24_6::Elt sample(const Fp24_6& f) {
  std::array<uint64_t, 6> a;
  for (auto& c : a) c = gen() % 8380417;
  return f.of_scalar_field(a);
}
Fp<1>::Elt sample(const Fp<1>& f) { return f.of_scalar(gen() >> 1); }

template <class Field>
std::vector<typename Field::Elt> samples(size_t n, const Field& F) {
  std::vector<typename Field::Elt> v(n);
  for (auto& x : v) x = sample(F);
  return v;
}

class ThreadRunner : public parallel::Runner {
 public:
  void run(size_t n, const std::function<void(size_t)>& fn) override {
    std::vector<std::thread> th;
    for (size_t i = 1; i < n; ++i) th.emplace_back([&, i] { fn(i); });
    if (n > 0) fn(0);
    for (auto& t : th) t.join();
  }
};

// FN() serially, then under a runner.
template <class Fn>
void serial_and_threaded(Fn&& fn) {
  fn();
  ThreadRunner runner;
  parallel::Scope scope(&runner);
  fn();
}

const size_t kSizes[] = {1, 2, 3, 7, 8, 9, 15, 16, 17, 63, 64, 65,
                         129, 1000, 2047, 2048, 2049, 5000, 33333};

template <class Field>
void check_monomials(const Field& F) {
  using SH = SingleHand<Field>;
  using Elt = typename Field::Elt;
  for (size_t logn : {0, 1, 2, 3, 5, 6, 7, 11, 16}) {
    const std::vector<Elt> z = samples(logn, F);
    for (size_t n : {size_t(1) << logn, (size_t(1) << logn) - 1,
                     (size_t(1) << logn) / 2 + 1}) {
      if (n == 0) continue;
      serial_and_threaded([&] {
        parallel::Buffer<Elt> mm;
        SH::monomials(z, n, mm, F);
        ASSERT_EQ(mm.size(), n);
        for (size_t i = 0; i < n; ++i) {
          Elt want = F.one();
          for (size_t j = 0; j < logn; ++j)
            if ((i >> j) & 1) want = F.mulf(want, z[j]);
          ASSERT_EQ(mm[i], want) << "logn " << logn << " n " << n << " i " << i;
        }
      });
    }
  }
}

template <class Field>
void check_fold_and_round_sums(const Field& F) {
  using SH = SingleHand<Field>;
  using Elt = typename Field::Elt;
  for (size_t m : kSizes) {
    const std::vector<Elt> q = samples(m, F), w = samples(m, F);
    const Elt z = sample(F);
    serial_and_threaded([&] {
      // fold
      std::vector<Elt> dst((m + 1) / 2 + 1, F.zero());
      const Elt sentinel = sample(F);
      dst.back() = sentinel;
      SH::fold(q.data(), dst.data(), m, z, F);
      for (size_t i = 0; i < m / 2; ++i)
        ASSERT_EQ(dst[i], F.addf(q[2 * i], F.mulf(z, q[2 * i + 1])))
            << "m " << m << " i " << i;
      if (m % 2 == 1) ASSERT_EQ(dst[m / 2], q[m - 1]);
      ASSERT_EQ(dst.back(), sentinel);
      // round_sums
      Elt c0, p1;
      SH::round_sums(q.data(), w.data(), m, c0, p1, F);
      Elt want0 = F.zero(), want1 = F.zero();
      for (size_t i = 0; 2 * i + 1 < m; ++i) {
        F.add(want0, F.mulf(q[2 * i], w[2 * i]));
        F.add(want1, F.mulf(F.addf(q[2 * i], q[2 * i + 1]),
                            F.addf(w[2 * i], w[2 * i + 1])));
      }
      if (m % 2 == 1) {
        F.add(want0, F.mulf(q[m - 1], w[m - 1]));
        F.add(want1, F.mulf(q[m - 1], w[m - 1]));
      }
      ASSERT_EQ(c0, want0) << "m " << m;
      ASSERT_EQ(p1, want1) << "m " << m;
    });
  }
}

// Round sums past the lazy-sum bound of Fp24_6 (kLazy products) in one
// chunk, with factors near the modulus: both sums against the definition.
template <class Field>
void check_round_sums_long(const Field& F, const typename Field::Elt& big) {
  using SH = SingleHand<Field>;
  using Elt = typename Field::Elt;
  const size_t m = 2 * 3 * 4096 + 2 * 13 + 1;
  std::vector<Elt> q(m, big), w(m, big);
  for (size_t i = 0; i < m; i += 7) q[i] = sample(F);
  Elt c0, p1;
  SH::round_sums(q.data(), w.data(), m, c0, p1, F);
  Elt want0 = F.zero(), want1 = F.zero();
  for (size_t i = 0; 2 * i + 1 < m; ++i) {
    F.add(want0, F.mulf(q[2 * i], w[2 * i]));
    F.add(want1, F.mulf(F.addf(q[2 * i], q[2 * i + 1]),
                        F.addf(w[2 * i], w[2 * i + 1])));
  }
  F.add(want0, F.mulf(q[m - 1], w[m - 1]));
  F.add(want1, F.mulf(q[m - 1], w[m - 1]));
  EXPECT_EQ(c0, want0);
  EXPECT_EQ(p1, want1);
}

template <class Field>
void check_combine(const Field& F) {
  using SH = SingleHand<Field>;
  using Elt = typename Field::Elt;
  for (size_t n : kSizes) {
    const std::vector<Elt> m0 = samples(n, F), q0 = samples(n, F);
    const parallel::Buffer<Elt> mm(m0.begin(), m0.end()),
        qr(q0.begin(), q0.end());
    const Elt alpha = sample(F);
    serial_and_threaded([&] {
      std::vector<Elt> a(3, sample(F));
      SH::combine(a, mm, qr, alpha, F);
      ASSERT_EQ(a.size(), n);
      for (size_t i = 0; i < n; ++i)
        ASSERT_EQ(a[i], F.addf(mm[i], F.mulf(alpha, qr[i])))
            << "n " << n << " i " << i;
    });
  }
}

// Random terms over NOUT entries: one entry (HEAVY) takes about a third of
// them, so pieces begin inside its terms; every fifth entry has no term.
template <class Field>
void check_pass(const Field& F, size_t nterms, size_t nout) {
  using SH = SingleHand<Field>;
  using Elt = typename Field::Elt;
  using Term = typename SH::Term;
  const size_t ngate = 50, nin = 300, nconst = 9, nassert = nterms;
  const std::vector<Elt> a = samples(ngate, F), rho = samples(nassert, F),
                         kv = samples(nconst, F), x = samples(nin, F);
  const uint32_t heavy = uint32_t(nout / 2);
  std::vector<Term> t(nterms);
  uint32_t na = 0;
  for (auto& u : t) {
    uint32_t out = gen() % 3 == 0 ? heavy : uint32_t(gen() % nout);
    if (out % 5 == 4) out = heavy;
    u.out = out;
    u.in = uint32_t(gen() % nin);
    u.g = uint32_t(gen() % ngate);
    switch (gen() % 3) {
      case 0:
        u.k = SH::kUnit << SH::kKindShift;
        break;
      case 1:
        u.k = (SH::kScaled << SH::kKindShift) | uint32_t(gen() % nconst);
        break;
      default:
        u.k = (SH::kAssert << SH::kKindShift) | na++;
    }
  }
  std::vector<Elt> want(nout, F.zero());
  for (const Term& u : t) {
    const uint32_t kind = u.k >> SH::kKindShift, pl = u.k & SH::kPayload;
    const Elt k = kind == SH::kUnit     ? a[u.g]
                  : kind == SH::kScaled ? F.mulf(a[u.g], kv[pl])
                                        : rho[pl];
    F.add(want[u.out], F.mulf(k, x[u.in]));
  }
  const typename SH::Pass p = SH::sorted(t, nout);
  serial_and_threaded([&] {
    parallel::Buffer<Elt> out(nout + 5, sample(F));
    SH::pass(p, a.data(), rho.data(), kv.data(), x.data(), nout, out, F);
    ASSERT_EQ(out.size(), nout);
    for (size_t o = 0; o < nout; ++o)
      ASSERT_EQ(out[o], want[o]) << "terms " << nterms << " o " << o;
  });
}

template <class Field>
void check_all(const Field& F, const typename Field::Elt& big) {
  check_monomials(F);
  check_fold_and_round_sums(F);
  check_round_sums_long(F, big);
  check_combine(F);
  for (size_t nterms : {1, 7, 8, 9, 63, 64, 65, 200, 5000, 70000})
    for (size_t nout : {1, 10, 1000})
      check_pass(F, nterms, nout);
}

TEST(SingleHand, Fp24_6KernelsMatchDefinitions) {
  const Fp24_6::Elt big =
      ext24.of_scalar_field(std::array<uint64_t, 6>{
          8380416, 8380416, 8380416, 8380416, 8380416, 8380416});
  check_all(ext24, big);
}

TEST(SingleHand, PrimeFieldKernelsMatchDefinitions) {
  check_all(fp64, fp64.negf(fp64.one()));
}

}  // namespace
}  // namespace proofs
