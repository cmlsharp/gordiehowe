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
//     definition (dense, over the Quad's terms in order, without the
//     index's lanes);
//   - the large circuits' passes run in several lanes and cut the first
//     column into several chunks, whose own sums the definition checks;
//   - the terminal's challenge is never zero: the sampler skips zero draws;
//   - the proof under a runner is the serial proof.

#include <cstddef>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <functional>
#include <span>
#include <tuple>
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
#include "util/aligned_bytes.h"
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
  size_t n, nu, unread;
  TestRng rng;
  std::unique_ptr<Circuit<F>> circ;
  // The compile's index, and a verifier's read from the shared block of
  // its stored form alone.
  std::unique_ptr<typename SH::Index> ix, vix;
  std::vector<Elt> inputs;

  // UNREAD: inputs past the others that no term reads, so that a large
  // count makes the last layer sparse (SingleHand::sparse_last).
  Fixture(const F &field, size_t triples, size_t extra, uint64_t seed,
          size_t unread = 0)
      : f(field), n(triples), nu(extra), unread(unread), rng(seed) {
    build();
    ix = SH::index(*circ, f);
    vix = SH::view(*circ, copy(ix->shared), AlignedBytes());
    witness();
  }

  static size_t clog2(size_t x) {
    size_t l = 0;
    while ((size_t(1) << l) < x) ++l;
    return l;
  }
  Elt nonzero() { return nonzero_challenge(rng, f); }

  // Inputs: the constant one; x_i, y_i, z_i = x_i y_i (i < n); t = 0; u_j
  // (j < nu); then UNREAD zeros no term reads. Layer 2 computes e_i = x_i y_i - z_i (zero) and p_j, layer 1
  // f_i (zero, from the e) and s_j, layer 0 the outputs (zero, from the
  // f). Each layer asserts products with a zero wire.
  void build() {
    const size_t N = 2 + 3 * n + nu + unread, nm = 1 + n + nu;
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
    std::vector<Elt> msg;
    InputWeights<F> weights;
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
  Rows rows(const std::vector<Elt> &msg, const InputWeights<F> *aux) {
    Rows r;
    size_t ci = 0;
    Transcript ts((uint8_t *)"single-hand", 11, Transcript::Seed{});
    // The verifier's rows (no AUX) on its own index.
    const auto &x = aux == nullptr ? *vix : *ix;
    r.in = ZkSingleHand<F>::constraints(*circ, x, msg.data(), aux, r.a,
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
      f.add(in, f.mulf(r.in.input_weights().at(i, f), x[i]));
    for (const auto &[at, k] : r.in.pads) f.add(in, f.mulf(k, pads[at]));
    if (in != r.in.known) bad.push_back(lhs.size());
    return bad;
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
        EXPECT_EQ(v.in.weights.at(i, f), run.weights.at(i, f));
      // The prover's replay, which reads its weights in place.
      const Rows p = rows(run.msg, &run.weights);
      EXPECT_EQ(&p.in.input_weights(), &run.weights);
      EXPECT_EQ(p.in.weights.size(), size_t(0));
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
    InputWeights<F> w;
    {
      Transcript ts((uint8_t *)"single-hand", 11, Transcript::Seed{});
      SH::replay(*circ, *ix, run.msg.data(), ts, ch, &w, f);
    }
    // The same transcript again, for the weights it draws.
    Transcript ts((uint8_t *)"single-hand", 11, Transcript::Seed{});
    std::vector<Elt> a, rho;
    size_t at = 0;
    for (size_t ly = 0; ly < circ->nl; ++ly) {
      const size_t logw = circ->l[ly].logw, nw = size_t(circ->l[ly].nw);
      Elt alpha;
      typename SH::Weights first;
      SH::draw_weights(*ix, ly, ts, &alpha, first, rho, f);
      if (ly == 0) a.assign(first.begin(), first.end());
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
    for (size_t i = 0; i < a.size(); ++i) EXPECT_EQ(a[i], w.at(i, f));
  }

  // Some layer's pass into h[0] cuts its first column into chunks and
  // runs lanes, and some layer's pass into h[1] runs lanes.
  void schedules_split() {
    bool chunks = false, lanes0 = false, lanes1 = false;
    for (const auto &li : ix->l) {
      chunks = chunks || li.into_h0.shared.size() > 2;
      lanes0 = lanes0 || li.into_h0.at.size() > 2;
      lanes1 = lanes1 || li.into_h1.at.size() > 2;
    }
    EXPECT_TRUE(chunks);
    EXPECT_TRUE(lanes0);
    EXPECT_TRUE(lanes1);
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
      EXPECT_EQ(serial.weights.at(i, f), pooled.weights.at(i, f));
    const Rows v = rows(pooled.msg, nullptr);
    EXPECT_TRUE(violated(v, pads, inputs).empty());
  }

  static AlignedBytes copy(const AlignedBytes &b) {
    AlignedBytes c(b.size());
    if (!b.empty()) std::memcpy(c.data(), b.data(), b.size());
    return c;
  }
  static AlignedBytes prefix(const AlignedBytes &b, size_t n) {
    AlignedBytes c(n);
    if (n > 0) std::memcpy(c.data(), b.data(), n);
    return c;
  }
  // The stored form: every array 64-byte aligned, the blocks read back
  // into the same arrays, a verifier's index without the passes into h[1],
  // and every truncated or tampered block refused.
  void stored_form() {
    ASSERT_NE(vix, nullptr);
    const auto aligned = [](const void *p) {
      return reinterpret_cast<uintptr_t>(p) % AlignedBytes::kAlign == 0;
    };
    auto back = SH::view(*circ, copy(ix->shared), copy(ix->prover));
    ASSERT_NE(back, nullptr);
    for (size_t ly = 0; ly < circ->nl; ++ly) {
      const auto &a = ix->l[ly], &b = back->l[ly], &v = vix->l[ly];
      EXPECT_TRUE(aligned(a.kind.data()) && aligned(a.entries.data()) &&
                  aligned(a.into_h0.order.data()) &&
                  aligned(a.into_h1.lo.data()));
      EXPECT_EQ(a.nassert, b.nassert);
      EXPECT_EQ(a.w0, b.w0);
      EXPECT_TRUE(std::equal(a.kind.begin(), a.kind.end(), b.kind.begin(),
                             b.kind.end()));
      ASSERT_EQ(a.entries.size(), b.entries.size());
      EXPECT_EQ(std::memcmp(a.entries.data(), b.entries.data(),
                            a.entries.size_bytes()),
                0);
      const auto same = [](std::span<const uint32_t> x,
                           std::span<const uint32_t> y) {
        return std::equal(x.begin(), x.end(), y.begin(), y.end());
      };
      for (const auto &[x, y] :
           {std::pair{&a.into_h0, &b.into_h0}, std::pair{&a.into_h1, &b.into_h1}})
        EXPECT_TRUE(same(x->order, y->order) && same(x->shared, y->shared) &&
                    same(x->at, y->at) && same(x->lo, y->lo));
      EXPECT_TRUE(same(a.h0_wires, b.h0_wires) && same(a.h0_wires, v.h0_wires));
      EXPECT_EQ(a.h0_wires.empty(), ly + 1 < circ->nl);
      EXPECT_TRUE(v.into_h1.shared.empty());
      EXPECT_EQ(v.entries.size(), a.entries.size());
    }
    // Truncations, at every line and in the last line byte by byte.
    for (const AlignedBytes *blk : {&ix->shared, &ix->prover}) {
      const size_t n = blk->size();
      for (size_t k = 0; k < n; k += (k + 64 < n ? 64 : 1)) {
        const bool sh = blk == &ix->shared;
        auto t = sh ? SH::view(*circ, prefix(*blk, k), copy(ix->prover))
                    : SH::view(*circ, copy(ix->shared), prefix(*blk, k));
        if (!sh && k == 0) {
          // An empty prover block is a verifier's index.
          EXPECT_NE(t, nullptr);
        } else {
          EXPECT_EQ(t, nullptr) << (sh ? "shared " : "prover ") << k;
        }
      }
    }
    // Tampered words: the layer count, a layer's wire count, an entry's
    // start past the terms, an order index past the entries.
    const auto tampered = [&](size_t off, uint32_t v) {
      AlignedBytes b = copy(ix->shared);
      std::memcpy(b.data() + off, &v, 4);
      return SH::view(*circ, std::move(b), copy(ix->prover)) == nullptr;
    };
    EXPECT_TRUE(tampered(0, uint32_t(circ->nl + 1)));
    EXPECT_TRUE(tampered(8 + 8 * 2, uint32_t(circ->l[0].nw + 1)));
    const auto &l0 = ix->l[0];
    const size_t entries =
        reinterpret_cast<const uint8_t *>(l0.entries.data()) -
        ix->shared.data();
    EXPECT_TRUE(tampered(entries + sizeof(typename SH::Entry) *
                                       (l0.entries.size() - 1),
                         uint32_t(circ->l[0].quad->size() + 1)));
    const size_t order =
        reinterpret_cast<const uint8_t *>(l0.into_h0.order.data()) -
        ix->shared.data();
    ASSERT_FALSE(l0.into_h0.order.empty());
    EXPECT_TRUE(tampered(order, uint32_t(l0.entries.size())));
    // The last layer's h[0] wires: one past the wires, one out of order,
    // and a count on another layer.
    const auto &ll = ix->l[circ->nl - 1];
    const size_t h0 = reinterpret_cast<const uint8_t *>(ll.h0_wires.data()) -
                      ix->shared.data();
    ASSERT_GE(ll.h0_wires.size(), size_t(2));
    EXPECT_TRUE(tampered(h0, uint32_t(ll.nw)));
    EXPECT_TRUE(tampered(h0 + 4, ll.h0_wires[0]));
    EXPECT_TRUE(tampered(8 + 8 * 9, 1));
  }
};

template <class F>
void small(const F &f) {
  for (const auto &[n, nu] : std::vector<std::pair<size_t, size_t>>{
           {3, 3}, {5, 4}, {8, 7}, {13, 3}}) {
    Fixture<F> fx(f, n, nu, 1000 + 17 * n + nu);
    EXPECT_FALSE(SingleHand<F>::sparse_last(*fx.circ));
    fx.stored_form();
    fx.complete();
    fx.rejects();
    fx.weights_by_definition();
  }
  // A last layer whose terms are few against its wires takes the
  // h[0]-wire pass: 16 terms over 214 inputs, and 56 over 564.
  for (const auto &[n, nu, unread] :
       std::vector<std::tuple<size_t, size_t, size_t>>{{3, 3, 200},
                                                       {8, 13, 525}}) {
    Fixture<F> fx(f, n, nu, 2000 + n, unread);
    EXPECT_TRUE(SingleHand<F>::sparse_last(*fx.circ));
    fx.stored_form();
    fx.complete();
    fx.rejects();
    fx.weights_by_definition();
  }
}

template <class F>
void large(const F &f) {
  // Enough terms that the passes run in several lanes and the rounds in
  // several chunks. The constant wire is a hand of every linear term, so
  // the first column of the pass into h[0] holds many terms and is cut
  // into chunks: the weights by definition check the chunks' own sums and
  // the monomial table's products.
  Fixture<F> fx(f, 6000, 5000, 99);
  EXPECT_FALSE(SingleHand<F>::sparse_last(*fx.circ));
  fx.stored_form();
  fx.schedules_split();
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
