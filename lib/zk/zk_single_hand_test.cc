// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The masked single-hand sumcheck (sumcheck/single_hand.h) and its rows
// (zk/zk_single_hand.h), over GF(2^128), F_p256 and Goldilocks^2, on
// three-layer circuits with assertion terms in every layer, linear terms
// through the constant wire and layer widths that are no powers of two.
// The rows are checked against the committed values directly (the pads and
// the circuit's inputs), independently of any other prover:
//   - an honest proof satisfies every layer row and the input row, with
//     uniform pads and with zero pads, and the verifier's input weights are
//     the prover's;
//   - the rows under the prover's own weights (its replay) are the
//     verifier's;
//   - every message changed in turn, a committed p_AB that is no product,
//     a changed pad and a proof of an unsatisfied witness (a wrong product,
//     a failed assertion in each layer, a nonzero output) each violate a
//     row;
//   - the input weights are the layered weights computed from the
//     definition (dense, without the sorted passes);
//   - the terminal's challenge is never zero: the sampler skips zero draws;
//   - the proof under a runner is the serial proof.

#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <random>
#include <thread>
#include <vector>

#include "algebra/fp_goldilocks.h"
#include "arrays/dense.h"
#include "ec/p256.h"
#include "gf2k/gf2_128.h"
#include "gtest/gtest.h"
#include "random/random.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "sumcheck/equad.h"
#include "sumcheck/prover_layers.h"
#include "sumcheck/quad_builder.h"
#include "sumcheck/single_hand.h"
#include "util/parallel.h"
#include "zk/zk_single_hand.h"

namespace proofs {
namespace {

class TestRng : public RandomEngine {
 public:
  explicit TestRng(uint64_t seed) : gen_(seed) {}
  void bytes(uint8_t *buf, size_t n) override {
    for (size_t i = 0; i < n; ++i) buf[i] = uint8_t(gen_());
  }

 private:
  std::mt19937_64 gen_;
};

// An engine whose first ZEROS bytes are zero.
class ZeroFirstRng : public RandomEngine {
 public:
  ZeroFirstRng(size_t zeros, uint64_t seed) : zeros_(zeros), rest_(seed) {}
  void bytes(uint8_t *buf, size_t n) override {
    read += n;
    rest_.bytes(buf, n);
    for (size_t i = 0; i < n && zeros_ > 0; ++i, --zeros_) buf[i] = 0;
  }
  size_t read = 0;

 private:
  size_t zeros_;
  TestRng rest_;
};

// An engine of zero bytes alone whose stream is exhausted once more than
// BOUND bytes have been read, as a challenge point past its stream budget.
class BoundedZeroRng : public RandomEngine {
 public:
  explicit BoundedZeroRng(size_t bound) : bound_(bound) {}
  void bytes(uint8_t *buf, size_t n) override {
    read += n;
    for (size_t i = 0; i < n; ++i) buf[i] = 0;
  }
  bool exhausted() const { return read > bound_; }
  size_t read = 0;

 private:
  size_t bound_;
};

class ThreadRunner : public parallel::Runner {
 public:
  void run(size_t n, const std::function<void(size_t)> &fn) override {
    std::vector<std::thread> th;
    for (size_t i = 1; i < n; ++i) th.emplace_back([&, i] { fn(i); });
    if (n > 0) fn(0);
    for (auto &t : th) t.join();
  }
};

template <class F>
struct Fixture {
  using Elt = typename F::Elt;
  using EC = typename EQuad<F>::ecorner;
  using QC = typename EQuad<F>::quad_corner_t;
  using SH = SingleHand<F>;
  using Llc = LigeroLinearConstraint<F>;

  const F &f;
  size_t n, nu;
  TestRng rng;
  std::unique_ptr<Circuit<F>> circ;
  std::unique_ptr<typename SH::Index> ix;
  std::vector<Elt> inputs;

  Fixture(const F &field, size_t triples, size_t extra, uint64_t seed)
      : f(field), n(triples), nu(extra), rng(seed) {
    build();
    ix = SH::index(*circ, f);
    witness();
  }

  static size_t clog2(size_t x) {
    size_t l = 0;
    while ((size_t(1) << l) < x) ++l;
    return l;
  }
  Elt nonzero() { return nonzero_challenge(rng, f); }

  // Inputs: the constant one; x_i, y_i, z_i = x_i y_i (i < n); t = 0; u_j
  // (j < nu). Layer 2 computes e_i = x_i y_i - z_i (zero) and p_j, layer 1
  // f_i (zero, from the e) and s_j, layer 0 the outputs (zero, from the
  // f). Each layer asserts products with a zero wire.
  void build() {
    const size_t N = 2 + 3 * n + nu, nm = 1 + n + nu;
    const size_t x0 = 1, y0 = 1 + n, z0 = 1 + 2 * n, t = 1 + 3 * n,
                 u0 = 2 + 3 * n;
    const auto term = [](size_t g, size_t a, size_t b, const Elt &v) {
      return EC{QC(g), {QC(a), QC(b)}, v};
    };
    const auto quad = [&](std::vector<EC> terms) {
      EQuad<F> q(terms.size());
      for (size_t i = 0; i < terms.size(); ++i) q.ec_[i] = terms[i];
      q.canonicalize(f);
      check(q.n_ == terms.size(), "test circuit: distinct terms");
      return QuadBuilder<F>::compress(&q, f);
    };
    std::vector<EC> l2, l1, l0;
    l2.push_back(term(0, 0, 0, f.one()));
    for (size_t i = 0; i < n; ++i) {
      l2.push_back(term(1 + i, x0 + i, y0 + i, f.one()));
      l2.push_back(term(1 + i, 0, z0 + i, f.mone()));
    }
    for (size_t j = 0; j < nu; ++j) {
      l2.push_back(term(1 + n + j, u0 + j, u0 + (j + 1) % nu, nonzero()));
      l2.push_back(term(1 + n + j, 0, x0 + j % n, nonzero()));
      l2.push_back(term(1 + n + j, t, u0 + j, f.zero()));
    }
    // Layer 1 reads the wires [1, e_i, p_j].
    const size_t e0 = 1, p0 = 1 + n;
    l1.push_back(term(0, 0, 0, f.one()));
    for (size_t i = 0; i < n; ++i) {
      l1.push_back(term(1 + i, e0 + i, p0 + i % nu, nonzero()));
      l1.push_back(term(1 + i, 0, e0 + (i + 1) % n, nonzero()));
      l1.push_back(term(1 + i, e0 + i, p0 + (i + 1) % nu, f.zero()));
    }
    for (size_t j = 0; j < nu; ++j)
      l1.push_back(term(1 + n + j, p0 + j, p0 + (j + 1) % nu, nonzero()));
    // Layer 0 reads the wires [1, f_i, s_j].
    for (size_t i = 0; i < n; ++i) {
      l0.push_back(term(i, e0 + i, p0 + i % nu, nonzero()));
      l0.push_back(term(i, 0, e0 + (i + 1) % n, nonzero()));
      l0.push_back(term(i, e0 + i, p0 + (i + 1) % nu, f.zero()));
    }
    circ = std::make_unique<Circuit<F>>();
    circ->nv = corner_t(n);
    circ->logv = clog2(n);
    circ->nc = 1;
    circ->logc = 0;
    circ->nl = 3;
    circ->ninputs = N;
    circ->npub_in = 0;
    circ->l.push_back(Layer<F>{.nw = corner_t(nm), .logw = clog2(nm),
                               .quad = quad(l0)});
    circ->l.push_back(Layer<F>{.nw = corner_t(nm), .logw = clog2(nm),
                               .quad = quad(l1)});
    circ->l.push_back(Layer<F>{.nw = corner_t(N), .logw = clog2(N),
                               .quad = quad(l2)});
  }

  void witness() {
    const size_t N = circ->ninputs;
    inputs.assign(N, f.zero());
    inputs[0] = f.one();
    for (size_t i = 0; i < n; ++i) {
      inputs[1 + i] = rng.elt(f);
      inputs[1 + n + i] = rng.elt(f);
      inputs[1 + 2 * n + i] = f.mulf(inputs[1 + i], inputs[1 + n + i]);
    }
    for (size_t j = 0; j < nu; ++j) inputs[2 + 3 * n + j] = nonzero();
  }

  std::vector<Elt> uniform_pads() {
    std::vector<Elt> pads(SH::pad_size(*circ));
    size_t at = 0;
    for (size_t ly = 0; ly < circ->nl; ++ly) {
      const size_t logw = circ->l[ly].logw;
      for (size_t i = 0; i < SH::pads(logw); ++i) pads[at + i] = rng.elt(f);
      pads[at + SH::pad_ab(logw)] = f.mulf(pads[at + SH::pad_a(logw)],
                                           pads[at + SH::pad_b(logw)]);
      at += SH::pads(logw);
    }
    return pads;
  }

  struct Run {
    std::vector<Elt> msg, weights;
    bool satisfied;
  };
  // The prover on witness X with pads PADS.
  Run prove(const std::vector<Elt> &x, const std::vector<Elt> &pads) {
    auto W = std::make_unique<Dense<F>>(1, circ->ninputs);
    for (size_t i = 0; i < x.size(); ++i) W->v_[i] = x[i];
    ProverLayers<F> pl(f);
    pl.require_satisfied = false;
    typename ProverLayers<F>::inputs in;
    auto V = pl.eval_circuit(&in, circ.get(), std::move(W), f);
    check(V != nullptr, "test circuit: evaluation");
    Run r;
    r.satisfied = true;
    for (size_t i = 0; i < circ->nv; ++i)
      r.satisfied = r.satisfied && V->v_[i] == f.zero();
    Transcript ts((uint8_t *)"single-hand", 11, Transcript::Seed{});
    SH::prove(*circ, *ix, in, pads.data(), r.msg, r.weights, ts, f,
              /*require_satisfied=*/false);
    return r;
  }

  struct Rows {
    std::vector<Llc> a;
    std::vector<Elt> b;
    typename ZkSingleHand<F>::InputClaim in;
  };
  Rows rows(const std::vector<Elt> &msg, const std::vector<Elt> *aux) {
    Rows r;
    size_t ci = 0;
    Transcript ts((uint8_t *)"single-hand", 11, Transcript::Seed{});
    r.in = ZkSingleHand<F>::constraints(*circ, *ix, msg.data(), aux, r.a,
                                        r.b, ts, /*pi=*/0, f, ci);
    EXPECT_EQ(ci, circ->nl);
    EXPECT_EQ(r.b.size(), circ->nl);
    return r;
  }
  // The rows violated by the pads PADS and the inputs X: the layers', then
  // the input row (index nl).
  std::vector<size_t> violated(const Rows &r, const std::vector<Elt> &pads,
                               const std::vector<Elt> &x) {
    std::vector<Elt> lhs(r.b.size(), f.zero());
    for (const auto &t : r.a) f.add(lhs[t.c], f.mulf(t.k, pads[t.w]));
    std::vector<size_t> bad;
    for (size_t i = 0; i < lhs.size(); ++i)
      if (lhs[i] != r.b[i]) bad.push_back(i);
    Elt in = f.zero();
    for (size_t i = 0; i < x.size(); ++i)
      f.add(in, f.mulf(r.in.weights[i], x[i]));
    for (const auto &[at, k] : r.in.pads) f.add(in, f.mulf(k, pads[at]));
    if (in != r.in.known) bad.push_back(lhs.size());
    return bad;
  }

  // The verifier's rows read only the pass both parties compute: on a
  // fresh index they build no prover pass and accept the proof, and the
  // prover's first run builds its pass for every layer and sends the same
  // messages; so does a prover whose load built it (prepare_prover).
  void verifier_builds_no_prover_pass() {
    const std::vector<Elt> pads = uniform_pads();
    const Run run = prove(inputs, pads);
    std::unique_ptr<typename SH::Index> fresh = SH::index(*circ, f);
    std::swap(ix, fresh);
    const Rows v = rows(run.msg, nullptr);
    EXPECT_TRUE(ix->by_l.empty());
    EXPECT_TRUE(violated(v, pads, inputs).empty());
    const Run again = prove(inputs, pads);
    EXPECT_EQ(ix->by_l.size(), size_t(circ->nl));
    EXPECT_TRUE(again.msg == run.msg);
    std::unique_ptr<typename SH::Index> loaded = SH::index(*circ, f);
    SH::prepare_prover(*circ, *loaded, f);
    EXPECT_EQ(loaded->by_l.size(), size_t(circ->nl));
    std::swap(ix, loaded);
    EXPECT_TRUE(prove(inputs, pads).msg == run.msg);
    std::swap(ix, loaded);
    std::swap(ix, fresh);
  }

  void complete() {
    for (bool zero : {false, true}) {
      std::vector<Elt> pads = uniform_pads();
      if (zero) pads.assign(pads.size(), f.zero());
      const Run run = prove(inputs, pads);
      ASSERT_TRUE(run.satisfied);
      EXPECT_EQ(run.msg.size(), SH::message_size(*circ));
      const Rows v = rows(run.msg, nullptr);
      EXPECT_TRUE(violated(v, pads, inputs).empty());
      ASSERT_EQ(v.in.weights.size(), run.weights.size());
      for (size_t i = 0; i < run.weights.size(); ++i)
        EXPECT_EQ(v.in.weights[i], run.weights[i]);
      // The prover's replay.
      const Rows p = rows(run.msg, &run.weights);
      ASSERT_EQ(p.a.size(), v.a.size());
      for (size_t i = 0; i < v.a.size(); ++i) {
        EXPECT_EQ(p.a[i].c, v.a[i].c);
        EXPECT_EQ(p.a[i].w, v.a[i].w);
        EXPECT_EQ(p.a[i].k, v.a[i].k);
      }
      for (size_t i = 0; i < v.b.size(); ++i) EXPECT_EQ(p.b[i], v.b[i]);
      EXPECT_EQ(p.in.known, v.in.known);
      // Each layer's row reads its own pads, p_AB and p_D among them, and
      // the two claim pads of the layer above.
      size_t at = 0;
      for (size_t ly = 0; ly < circ->nl; ++ly) {
        const size_t logw = circ->l[ly].logw;
        size_t terms = 0;
        bool ab = false, d = false;
        for (const auto &t : v.a) {
          if (t.c != ly) continue;
          ++terms;
          ab = ab || t.w == at + SH::pad_ab(logw);
          d = d || t.w == at + SH::pad_d(logw);
          EXPECT_NE(t.w, at + SH::pad_a(logw));
          EXPECT_NE(t.w, at + SH::pad_b(logw));
        }
        EXPECT_TRUE(ab && d);
        EXPECT_EQ(terms, 2 * logw + 2 + (ly > 0 ? 2 : 0));
        at += SH::pads(logw);
      }
      EXPECT_EQ(v.in.pads.size(), size_t(2));
    }
  }

  void rejects() {
    const std::vector<Elt> pads = uniform_pads();
    const Run run = prove(inputs, pads);
    ASSERT_TRUE(violated(rows(run.msg, nullptr), pads, inputs).empty());
    // Every message changed in turn.
    for (size_t i = 0; i < run.msg.size(); ++i) {
      std::vector<Elt> m = run.msg;
      f.add(m[i], f.one());
      EXPECT_FALSE(violated(rows(m, nullptr), pads, inputs).empty())
          << "message " << i;
    }
    // A committed p_AB that is no product violates its layer's row, and
    // only that row; any other pad changed violates a row too.
    size_t at = 0;
    for (size_t ly = 0; ly < circ->nl; ++ly) {
      const size_t logw = circ->l[ly].logw;
      std::vector<Elt> p = pads;
      f.add(p[at + SH::pad_ab(logw)], f.one());
      const auto bad = violated(rows(run.msg, nullptr), p, inputs);
      ASSERT_EQ(bad.size(), size_t(1));
      EXPECT_EQ(bad[0], ly);
      for (size_t i = 0; i < SH::pads(logw); ++i) {
        std::vector<Elt> q = pads;
        f.add(q[at + i], f.one());
        EXPECT_FALSE(violated(rows(run.msg, nullptr), q, inputs).empty())
            << "layer " << ly << " pad " << i;
      }
      at += SH::pads(logw);
    }
    // An input other than the committed one.
    for (size_t i : {size_t(0), size_t(1), circ->ninputs - 1}) {
      std::vector<Elt> x = inputs;
      f.add(x[i], f.one());
      const auto bad = violated(rows(run.msg, nullptr), pads, x);
      ASSERT_EQ(bad.size(), size_t(1));
      EXPECT_EQ(bad[0], circ->nl);
    }
    // Unsatisfied witnesses, proved without the prover's own checks: a
    // wrong product (a nonzero e, which reaches an assertion of layer 1,
    // then the outputs), and a nonzero t (an assertion of layer 2 alone:
    // every output stays zero).
    {
      std::vector<Elt> x = inputs;
      f.add(x[1 + 2 * n], f.one());
      const Run bad = prove(x, pads);
      EXPECT_FALSE(bad.satisfied);
      EXPECT_FALSE(violated(rows(bad.msg, nullptr), pads, x).empty());
    }
    {
      std::vector<Elt> x = inputs;
      x[1 + 3 * n] = f.one();
      const Run bad = prove(x, pads);
      EXPECT_TRUE(bad.satisfied);
      EXPECT_FALSE(violated(rows(bad.msg, nullptr), pads, x).empty());
    }
  }

  // The input weights from the definition: per layer the dense weights
  // a' = mm + alpha qr with qr[r] = sum_t k_t mm[l_t] over the layer's
  // terms in their own order, on the challenges of a replay.
  void weights_by_definition() {
    const std::vector<Elt> pads = uniform_pads();
    const Run run = prove(inputs, pads);
    std::vector<typename SH::LayerChallenges> ch;
    std::vector<Elt> w;
    {
      Transcript ts((uint8_t *)"single-hand", 11, Transcript::Seed{});
      SH::replay(*circ, *ix, run.msg.data(), ts, ch, w, nullptr, f);
    }
    // The same transcript again, for the weights it draws.
    Transcript ts((uint8_t *)"single-hand", 11, Transcript::Seed{});
    std::vector<Elt> a, rho;
    size_t at = 0;
    for (size_t ly = 0; ly < circ->nl; ++ly) {
      const size_t logw = circ->l[ly].logw, nw = size_t(circ->l[ly].nw);
      Elt alpha;
      std::vector<Elt> first;
      SH::draw_weights(*ix, ly, ts, &alpha, first, rho, f);
      if (ly == 0) a = first;
      for (size_t j = 0; j < logw; ++j) {
        ts.write(&run.msg[at], 1, 2, f);
        at += 2;
        EXPECT_EQ(ts.elt(f), ch[ly].z[j]);
      }
      ts.write(run.msg[at++], f);
      const Elt r = nonzero_challenge(ts, f);
      EXPECT_EQ(r, ch[ly].r);
      EXPECT_NE(r, f.zero());
      ts.write(&run.msg[at], 1, 2, f);
      at += 2;
      parallel::Buffer<Elt> mm;
      SH::monomials(ch[ly].z, nw, mm, f);
      for (size_t i = 0; i < nw; ++i) {
        Elt want = f.one();
        for (size_t j = 0; j < logw; ++j)
          if ((i >> j) & 1) f.mul(want, ch[ly].z[j]);
        EXPECT_EQ(mm[i], want);
      }
      std::vector<Elt> qr(nw, f.zero());
      size_t assertion = 0;
      for (const auto &ec : *circ->l[ly].quad) {
        const Elt k = ec.v == f.zero() ? rho[assertion++]
                                       : f.mulf(a[size_t(ec.g)], ec.v);
        f.add(qr[size_t(ec.h[0])], f.mulf(k, mm[size_t(ec.h[1])]));
      }
      EXPECT_EQ(assertion, ix->l[ly].nassert);
      std::vector<Elt> next(nw);
      for (size_t i = 0; i < nw; ++i)
        next[i] = f.addf(mm[i], f.mulf(ch[ly].alpha, qr[i]));
      a = next;
    }
    ASSERT_EQ(a.size(), w.size());
    for (size_t i = 0; i < a.size(); ++i) EXPECT_EQ(a[i], w[i]);
  }

  void parallel_agrees() {
    const std::vector<Elt> pads = uniform_pads();
    const Run serial = prove(inputs, pads);
    ThreadRunner runner;
    parallel::Scope scope(&runner);
    const Run pooled = prove(inputs, pads);
    ASSERT_EQ(serial.msg.size(), pooled.msg.size());
    for (size_t i = 0; i < serial.msg.size(); ++i)
      EXPECT_EQ(serial.msg[i], pooled.msg[i]);
    ASSERT_EQ(serial.weights.size(), pooled.weights.size());
    for (size_t i = 0; i < serial.weights.size(); ++i)
      EXPECT_EQ(serial.weights[i], pooled.weights[i]);
    const Rows v = rows(pooled.msg, nullptr);
    EXPECT_TRUE(violated(v, pads, inputs).empty());
  }
};

template <class F>
void small(const F &f) {
  for (const auto &[n, nu] : std::vector<std::pair<size_t, size_t>>{
           {3, 3}, {5, 4}, {8, 7}, {13, 3}}) {
    Fixture<F> fx(f, n, nu, 1000 + 17 * n + nu);
    fx.complete();
    fx.rejects();
    fx.weights_by_definition();
    fx.verifier_builds_no_prover_pass();
  }
}

template <class F>
void large(const F &f) {
  // Enough terms that the passes run in several pieces and the rounds in
  // several chunks. The constant wire is a hand of every linear term, so
  // the pieces' cuts fall inside its terms: the weights by definition check
  // the partial sums the pieces keep apart and the monomial table's
  // products.
  Fixture<F> fx(f, 6000, 5000, 99);
  fx.complete();
  fx.parallel_agrees();
  fx.weights_by_definition();
  {
    ThreadRunner runner;
    parallel::Scope scope(&runner);
    fx.weights_by_definition();
  }
}

TEST(SingleHand, Gf2_128) {
  const GF2_128<> f;
  small(f);
}
TEST(SingleHand, P256) { small(p256_base); }
TEST(SingleHand, Goldilocks2) {
  const Fp64G2 f;
  small(f);
}
TEST(SingleHand, LargeGf2_128) {
  const GF2_128<> f;
  large(f);
}
TEST(SingleHand, LargeP256) { large(p256_base); }
TEST(SingleHand, LargeGoldilocks2) {
  const Fp64G2 f;
  large(f);
}

// The terminal challenge's sampler returns no zero: after ZEROS zero
// elements it draws again.
template <class F>
void nonzero_sampler(const F &f) {
  for (size_t zeros : {size_t(0), size_t(1), size_t(3)}) {
    ZeroFirstRng rng(zeros * F::kBytes, 5);
    const auto r = nonzero_challenge(rng, f);
    EXPECT_NE(r, f.zero());
    EXPECT_GE(rng.read, (zeros + 1) * F::kBytes);
  }
  // The engine's zero bytes are the zero element.
  ZeroFirstRng z(F::kBytes, 5);
  EXPECT_EQ(z.elt(f), f.zero());
  EXPECT_EQ(z.read, size_t(F::kBytes));
  // A stream of zero draws alone, with a bound of four elements: the
  // sampler stops at the read that passes the bound, with the stream
  // exhausted (the proof is then rejected); it returns no nonzero element
  // of its own making.
  BoundedZeroRng all(4 * F::kBytes);
  const auto last = nonzero_challenge(all, f);
  EXPECT_TRUE(all.exhausted());
  EXPECT_EQ(last, f.zero());
  EXPECT_GT(all.read, 4 * size_t(F::kBytes));
  EXPECT_LE(all.read, 5 * size_t(F::kBytes));
  // Within the bound nothing is exhausted.
  BoundedZeroRng none(4 * F::kBytes);
  (void)none.elt(f);
  EXPECT_FALSE(none.exhausted());
}
TEST(SingleHand, NonzeroChallenge) {
  const GF2_128<> g;
  nonzero_sampler(g);
  nonzero_sampler(p256_base);
  const Fp64G2 q;
  nonzero_sampler(q);
}

}  // namespace
}  // namespace proofs
