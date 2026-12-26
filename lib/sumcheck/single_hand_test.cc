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
//   input weights  W = sum of tensors + a sparse part (InputWeights), by
//               entry, fill and scaled add over random runs, from monomial
//               and eq tables
//   replay      the input weights, per layer a' = mm + alpha qr from the
//               definitions above on the replay's challenges, on circuits
//               of an even and an odd number of layers whose largest layers
//               are neighbours, below and above the block's huge-page size,
//               and on wide last layers that few terms name; the sparse
//               part at the last layer's h[0] wires
// Each reference multiplies one pair at a time with the field's own mulf.

#include <stddef.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <random>
#include <set>
#include <thread>
#include <vector>

#include "algebra/fp.h"
#include "algebra/fp24.h"
#include "algebra/fp24_6.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "sumcheck/equad.h"
#include "sumcheck/quad_builder.h"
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
      SH::fold_into(q.data(), dst.data(), m, z, F);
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

// combine in place in QR's storage (at least N entries), which A then
// takes.
template <class Field>
void check_combine(const Field& F) {
  using SH = SingleHand<Field>;
  using Elt = typename Field::Elt;
  for (size_t n : kSizes) {
    const std::vector<Elt> m0 = samples(n, F), q0 = samples(n + 3, F);
    const Elt alpha = sample(F);
    serial_and_threaded([&] {
      typename SH::Weights a(3, sample(F)), qr(q0.begin(), q0.end());
      const Elt* const storage = qr.data();
      SH::combine(a, m0.data(), qr, n, alpha, F);
      ASSERT_EQ(a.size(), n);
      ASSERT_EQ(a.data(), storage);
      for (size_t i = 0; i < n; ++i)
        ASSERT_EQ(a[i], F.addf(m0[i], F.mulf(alpha, q0[i])))
            << "n " << n << " i " << i;
    });
  }
}

// A one-layer circuit of NTERMS random distinct terms over NW wires and
// NOUT gates: about a third of the terms have the constant wire 0 as a
// hand (the first column of the pass into h[0], which is cut into chunks
// with their own sums), every fifth wire is in no term, and the terms are
// unit, scaled and assertion terms. Both passes from the circuit's index
// (in Quad order, as the passes stream them) against their definitions,
// serially and threaded; an output buffer's stale entries are overwritten.
template <class Field>
void check_pass(const Field& F, size_t nterms, size_t nw) {
  using SH = SingleHand<Field>;
  using Elt = typename Field::Elt;
  using EC = typename EQuad<Field>::ecorner;
  using QC = typename EQuad<Field>::quad_corner_t;
  const size_t nout = 50, nconst = 9;
  const std::vector<Elt> a = samples(nout, F), kc = samples(nconst, F),
                         x = samples(nw, F);
  const auto wire = [&] {
    uint32_t w = uint32_t(gen() % nw);
    if (w % 5 == 4) w = 0;
    return w;
  };
  // Distinct (gate, h0, h1) with h0 <= h1, the coefficient by kind.
  std::vector<EC> terms;
  std::set<std::array<uint32_t, 3>> seen;
  for (size_t tries = 0; terms.size() < nterms && tries < 20 * nterms;
       ++tries) {
    uint32_t h0 = gen() % 3 == 0 ? 0 : wire(), h1 = wire();
    if (h0 > h1) std::swap(h0, h1);
    const uint32_t g = uint32_t(gen() % nout);
    if (!seen.insert({g, h0, h1}).second) continue;
    const size_t kind = gen() % 3;
    const Elt v = kind == 0 ? F.one() : kind == 1 ? kc[gen() % nconst]
                                                  : F.zero();
    terms.push_back(EC{QC(g), {QC(h0), QC(h1)}, v});
  }
  EQuad<Field> q(terms.size());
  for (size_t i = 0; i < terms.size(); ++i) q.ec_[i] = terms[i];
  q.canonicalize(F);
  Circuit<Field> c{};
  c.nv = corner_t(nout);
  c.logv = 6;
  c.nc = 1;
  c.logc = 0;
  c.nl = 1;
  c.ninputs = nw;
  size_t logw = 0;
  while ((size_t(1) << logw) < nw) ++logw;
  c.l.push_back(Layer<Field>{.nw = corner_t(nw), .logw = logw,
                             .quad = QuadBuilder<Field>::compress(&q, F)});
  const Quad<Field>& quad = *c.l[0].quad;
  // The assertion weights, one per assertion term in Quad order.
  size_t na = 0;
  for (const auto& ec : quad)
    if (ec.v == F.zero()) ++na;
  const std::vector<Elt> rho = samples(na, F);
  std::vector<Elt> want0(nw, F.zero()), want1(nw, F.zero());
  size_t ia = 0;
  for (const auto& ec : quad) {
    const Elt k = ec.v == F.zero() ? rho[ia++]
                  : ec.v == F.one() ? a[ec.g]
                                    : F.mulf(a[ec.g], ec.v);
    F.add(want0[ec.h[0]], F.mulf(k, x[ec.h[1]]));
    F.add(want1[ec.h[1]], F.mulf(k, x[ec.h[0]]));
  }
  const auto ix = SH::index(c, F);
  serial_and_threaded([&] {
    std::vector<Elt> o0(nw + 5, sample(F)), o1(nw + 5, sample(F));
    SH::template pass<0>(quad, ix->l[0], a.data(), rho.data(), x.data(),
                         o0.data(), F);
    SH::template pass<1>(quad, ix->l[0], a.data(), rho.data(), x.data(),
                         o1.data(), F);
    for (size_t o = 0; o < nw; ++o) {
      ASSERT_EQ(o0[o], want0[o]) << "terms " << nterms << " o " << o;
      ASSERT_EQ(o1[o], want1[o]) << "terms " << nterms << " o " << o;
    }
  });
}

// A circuit of layers of widths NW (layer 0's outputs NOUT0), each with
// about TERMS random distinct terms of every kind.
template <class Field>
Circuit<Field> layered(const Field& F, size_t nout0,
                       const std::vector<size_t>& nw, size_t terms) {
  using EC = typename EQuad<Field>::ecorner;
  using QC = typename EQuad<Field>::quad_corner_t;
  Circuit<Field> c{};
  c.nv = corner_t(nout0);
  c.logv = 0;
  while ((size_t(1) << c.logv) < nout0) ++c.logv;
  c.nc = 1;
  c.logc = 0;
  c.nl = nw.size();
  c.ninputs = nw.back();
  const std::vector<typename Field::Elt> kc = samples(5, F);
  for (size_t ly = 0; ly < nw.size(); ++ly) {
    const size_t nout = ly == 0 ? nout0 : nw[ly - 1], w = nw[ly];
    std::vector<EC> t;
    std::set<std::array<uint32_t, 3>> seen;
    for (size_t tries = 0; t.size() < terms && tries < 20 * terms; ++tries) {
      uint32_t h0 = uint32_t(gen() % w), h1 = uint32_t(gen() % w);
      if (h0 > h1) std::swap(h0, h1);
      const uint32_t g = uint32_t(gen() % nout);
      if (!seen.insert({g, h0, h1}).second) continue;
      const size_t kind = gen() % 3;
      t.push_back(EC{QC(g), {QC(h0), QC(h1)},
                     kind == 0   ? F.one()
                     : kind == 1 ? kc[gen() % kc.size()]
                                 : F.zero()});
    }
    EQuad<Field> q(t.size());
    for (size_t i = 0; i < t.size(); ++i) q.ec_[i] = t[i];
    q.canonicalize(F);
    size_t logw = 0;
    while ((size_t(1) << logw) < w) ++logw;
    c.l.push_back(Layer<Field>{.nw = corner_t(w), .logw = logw,
                               .quad = QuadBuilder<Field>::compress(&q, F)});
  }
  return c;
}

// The runs of W against its dense values A: W.fill over runs [b, e) and
// W.add with a scale and without, onto random sums.
template <class Field>
void check_runs(const InputWeights<Field>& w,
                const std::vector<typename Field::Elt>& a, const Field& F) {
  using Elt = typename Field::Elt;
  const size_t n = a.size();
  std::mt19937_64 gen(n);
  for (size_t k = 0; k < 40 && n > 0; ++k) {
    size_t b = gen() % n, e = b + 1 + gen() % (n - b);
    if (k == 0) b = 0, e = n;
    std::vector<Elt> got(e - b);
    w.fill(b, e, got.data(), F);
    for (size_t i = b; i < e; ++i) ASSERT_EQ(got[i - b], a[i]);
    const std::vector<Elt> base = samples(e - b, F);
    const Elt c = samples(1, F)[0];
    std::vector<Elt> scaled = base, plain = base;
    w.add(scaled.data(), b, e, &c, F);
    w.add(plain.data(), b, e, nullptr, F);
    for (size_t i = b; i < e; ++i) {
      ASSERT_EQ(scaled[i - b], F.addf(base[i - b], F.mulf(c, a[i])));
      ASSERT_EQ(plain[i - b], F.addf(base[i - b], a[i]));
    }
  }
  // One cursor over runs of one to 40 inputs with gaps, in increasing
  // order, then from the start again.
  if (n == 0) return;
  const Elt c = samples(1, F)[0];
  typename InputWeights<Field>::Cursor cur(&c);
  for (size_t pass = 0; pass < 2; ++pass) {
    std::vector<Elt> got(n, F.zero());
    std::vector<bool> read(n, false);
    for (size_t b = gen() % 3; b < n;) {
      const size_t e = std::min(n, b + 1 + gen() % 40);
      w.add(got.data() + b, b, e, cur, F);
      for (size_t i = b; i < e; ++i) read[i] = true;
      b = e + gen() % 3;
    }
    for (size_t i = 0; i < n; ++i)
      ASSERT_EQ(got[i], read[i] ? F.mulf(c, a[i]) : F.zero()) << "i " << i;
  }
}

// InputWeights against its definition: monomial and eq tables at sizes on
// both sides of a power of two, two tensors (eq0 + alpha eq1, alpha in
// eq1's high table) with a sparse part at a few positions (the first and
// the last among them, or neither), and a test's zeroed entries.
template <class Field>
void check_input_weights(const Field& F) {
  using IW = InputWeights<Field>;
  using Elt = typename Field::Elt;
  for (size_t logn : {0, 1, 2, 3, 5, 6, 7, 11, 13}) {
    const std::vector<Elt> z = samples(logn, F), q0 = samples(logn, F),
                           q1 = samples(logn, F);
    const Elt alpha = samples(1, F)[0];
    for (size_t n : {size_t(1) << logn, (size_t(1) << logn) - 1,
                     (size_t(1) << logn) / 2 + 1}) {
      if (n == 0) continue;
      // The monomials, and the eq tables' sum.
      std::vector<Elt> mono(n), eq(n);
      for (size_t i = 0; i < n; ++i) {
        Elt m = F.one(), e0 = F.one(), e1 = F.one();
        for (size_t j = 0; j < logn; ++j) {
          const bool bit = (i >> j) & 1;
          if (bit) m = F.mulf(m, z[j]);
          e0 = F.mulf(e0, bit ? q0[j] : F.subf(F.one(), q0[j]));
          e1 = F.mulf(e1, bit ? q1[j] : F.subf(F.one(), q1[j]));
        }
        mono[i] = m;
        eq[i] = F.addf(e0, F.mulf(alpha, e1));
      }
      IW m(n, IW::split(logn));
      m.add_tensor(IW::monomial_tables(z, n, F));
      for (bool ends : {false, true}) {
        std::vector<uint32_t> at;
        for (size_t i = ends ? 0 : 1; i + (ends ? 0 : 1) < n; i += 3)
          at.push_back(uint32_t(i));
        if (ends && at.back() != n - 1) at.push_back(uint32_t(n - 1));
        const std::vector<Elt> v = samples(at.size(), F);
        IW w = m;
        w.set_sparse(at, v);
        std::vector<Elt> want = mono;
        for (size_t j = 0; j < at.size(); ++j) F.add(want[at[j]], v[j]);
        check_runs(w, want, F);
        // Zeroed entries, with a sparse entry and without.
        for (size_t i : {size_t(0), n / 2, n - 1}) {
          w.zero(i, F);
          want[i] = F.zero();
        }
        check_runs(w, want, F);
      }
      IW e(n, IW::split(logn));
      e.add_tensor(IW::eq_tables(q0.data(), logn, n, F));
      typename IW::Tensor t1 = IW::eq_tables(q1.data(), logn, n, F);
      for (auto& x : t1.hi) F.mul(x, alpha);
      e.add_tensor(std::move(t1));
      check_runs(e, eq, F);
    }
  }
}

// The replay's input weights against the definitions, on random messages
// (the replay reads them only through its transcript): the transcript run
// again draws each layer's weights, the monomials and qr come from the
// Quad's terms in order, and a' = mm + alpha qr. The block is its two
// slots (layer 0's outputs and the odd layers' wires, the even layers'
// wires, a sparse last layer's h[0] wires in place of its wires) and MM
// (the widest layer but a sparse last), at least what a layer's pass holds
// at once (nw[l-1] + 2 nw[l], a sparse last layer's nw[l-1] + its h[0]
// wires) and
// exactly that when TIGHT (the widest layer holds the most at once); its
// storage lies on whole huge pages from kHugeBlock bytes on, else is its
// size.
template <class Field>
void check_replay(const Field& F, size_t nout0, const std::vector<size_t>& nw,
                  size_t terms, bool tight, int sparse = -1) {
  using SH = SingleHand<Field>;
  using Elt = typename Field::Elt;
  const Circuit<Field> c = layered(F, nout0, nw, terms);
  const auto ix = SH::index(c, F);
  // SPARSE (when set): whether the last layer takes the h[0]-wire pass.
  if (sparse >= 0) EXPECT_EQ(SH::sparse_last(c), sparse == 1);
  const std::vector<Elt> msg = samples(SH::message_size(c), F);
  std::vector<typename SH::LayerChallenges> ch;
  typename SH::Work work;
  InputWeights<Field> iw;
  {
    Transcript ts((uint8_t*)"replay", 6, Transcript::Seed{});
    SH::replay(c, *ix, msg.data(), ts, ch, &iw, F, &work);
  }
  const typename SH::Weights& w = work.a;
  const typename SH::ReplayBlock rb = SH::replay_block(c, *ix);
  size_t live = 0, slot[2] = {nout0, 0}, widest = 0;
  for (size_t ly = 0; ly < nw.size(); ++ly) {
    const size_t prev = ly == 0 ? nout0 : nw[ly - 1];
    if (ly + 1 == nw.size() && SH::sparse_last(c)) {
      const size_t h0 = ix->l[ly].h0_wires.size();
      live = std::max(live, prev + h0);
      slot[(ly + 1) % 2] = std::max(slot[(ly + 1) % 2], h0);
      continue;
    }
    live = std::max(live, prev + 2 * nw[ly]);
    slot[(ly + 1) % 2] = std::max(slot[(ly + 1) % 2], nw[ly]);
    widest = std::max(widest, nw[ly]);
  }
  EXPECT_EQ(rb.total, slot[0] + slot[1] + widest);
  EXPECT_GE(rb.total, live);
  if (tight) EXPECT_EQ(rb.total, live);
  // The last layer's wires take no array: a wide last layer that few
  // terms name leaves the block narrower than it.
  if (nw.back() > 1000 && SH::sparse_last(c)) EXPECT_LT(rb.total, nw.back());
  if (rb.total * sizeof(Elt) >= SH::kHugeBlock) {
    EXPECT_GE(w.capacity() * sizeof(Elt), parallel::kHugePage);
    EXPECT_EQ(reinterpret_cast<uintptr_t>(w.data()) % parallel::kHugePage,
              uintptr_t(0));
  } else {
    EXPECT_EQ(w.capacity(), rb.total);
  }
  Transcript ts((uint8_t*)"replay", 6, Transcript::Seed{});
  std::vector<Elt> a, rho;
  size_t at = 0;
  for (size_t ly = 0; ly < c.nl; ++ly) {
    const size_t logw = c.l[ly].logw, n = size_t(c.l[ly].nw);
    Elt alpha;
    typename SH::Weights first;
    SH::draw_weights(*ix, ly, ts, &alpha, first, rho, F);
    if (ly == 0) a.assign(first.begin(), first.end());
    for (size_t j = 0; j < logw; ++j) {
      ts.write(&msg[at], 1, 2, F);
      at += 2;
      ASSERT_EQ(ts.elt(F), ch[ly].z[j]);
    }
    ts.write(msg[at++], F);
    ASSERT_EQ(nonzero_challenge(ts, F), ch[ly].r);
    ts.write(&msg[at], 1, 2, F);
    at += 2;
    std::vector<Elt> mm(n), qr(n, F.zero());
    for (size_t i = 0; i < n; ++i) {
      mm[i] = F.one();
      for (size_t j = 0; j < logw; ++j)
        if ((i >> j) & 1) F.mul(mm[i], ch[ly].z[j]);
    }
    size_t assertion = 0;
    for (const auto& ec : *c.l[ly].quad) {
      const Elt k = ec.v == F.zero() ? rho[assertion++]
                                     : F.mulf(a[size_t(ec.g)], ec.v);
      F.add(qr[size_t(ec.h[0])], F.mulf(k, mm[size_t(ec.h[1])]));
    }
    a.resize(n);
    for (size_t i = 0; i < n; ++i)
      a[i] = F.addf(mm[i], F.mulf(ch[ly].alpha, qr[i]));
  }
  // The input weights: each entry, a fill of every run and C times every
  // run, against the dense definition; the sparse part's positions are
  // the last layer's h[0] wires, read from its terms.
  ASSERT_EQ(iw.size(), a.size());
  for (size_t i = 0; i < a.size(); ++i)
    ASSERT_EQ(iw.at(i, F), a[i]) << "i " << i;
  check_runs(iw, a, F);
  std::set<uint32_t> h0;
  for (const auto& ec : *c.l[c.nl - 1].quad) h0.insert(uint32_t(ec.h[0]));
  const auto& stored = ix->l[c.nl - 1].h0_wires;
  EXPECT_TRUE(std::equal(h0.begin(), h0.end(), stored.begin(), stored.end()));
  for (size_t ly = 0; ly + 1 < c.nl; ++ly)
    EXPECT_TRUE(ix->l[ly].h0_wires.empty());
}

template <class Field>
void check_replays(const Field& F) {
  // Even and odd layer counts whose largest layers are neighbours (tight
  // when the wider comes second), one whose layer 0 outputs are the
  // largest, and two above kHugeBlock.
  check_replay(F, 7, {12, 300, 290, 9}, 400, false);
  check_replay(F, 7, {12, 290, 300, 9}, 400, true);
  check_replay(F, 7, {12, 300, 290, 9, 40}, 400, false);
  check_replay(F, 7, {12, 290, 300, 9, 40}, 400, true);
  check_replay(F, 500, {20, 33, 5}, 200, false);
  const size_t big =
      SingleHand<Field>::kHugeBlock / sizeof(typename Field::Elt) / 3 + 1000;
  check_replay(F, 5, {100, big, big - 3, 60}, 3000, false);
  check_replay(F, 5, {100, big - 7, big, 60, 9}, 3000, true);
  // A wide last layer that few terms name: most inputs (the first and the
  // last among them, by the terms' sorted hands) have no sparse entry.
  // Its wires take no array: the block is the inner layers' and its h[0]
  // wires.
  check_replay(F, 7, {12, 30, 3000}, 200, false, 1);
  check_replay(F, 7, {12, 30, 3001}, 5, false, 1);
  // A last layer with more terms than an eighth of its wires takes the
  // full-width pass, its qr then moved to the h[0] wires' positions.
  check_replay(F, 7, {12, 30, 1000}, 400, false, 0);
}

template <class Field>
void check_all(const Field& F, const typename Field::Elt& big) {
  check_monomials(F);
  check_input_weights(F);
  check_fold_and_round_sums(F);
  check_round_sums_long(F, big);
  check_combine(F);
  serial_and_threaded([&] { check_replays(F); });
  for (size_t nterms : {1, 7, 8, 9, 63, 64, 65, 200, 5000, 70000})
    for (size_t nw : {1, 10, 1000, 40000})
      check_pass(F, nterms, nw);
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
