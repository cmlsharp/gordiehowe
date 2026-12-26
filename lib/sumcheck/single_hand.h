// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The single-hand layered sumcheck with a linear terminal, for one circuit
// without copies whose layer relation is
//
//     V[g] = sum_t v_t W[r_t] W[l_t]            (terms t of gate g, v_t != 0)
//     W[r_t] W[l_t] = 0                         (assertion terms, v_t = 0)
//
// with every output of the circuit zero. The protocol is the projective
// single-hand sumcheck of Longfellow's v2 runtime (rust/runtime/v2/sumcheck;
// the monomial-basis formulation of ePrint 2026/762), on one circuit and with
// the assertion terms of Circuit<Field> as its assertion weights.
//
// The state between layers is a weight vector a over the layer's outputs
// and a claim C = <a, V>. Layer by layer, from the outputs:
//
//   1. Weights. One challenge point gives, at layer 0, one weight per
//      output of the circuit (a) and one per assertion term of the layer
//      (rho); at a later layer, the previous layer's combination challenge
//      alpha and then the layer's assertion weights. A term's coefficient is
//      k_t = a[g_t] v_t, or rho_t for an assertion term, so
//          C = sum_l q[l] W[l],   q[l] = sum_{t : l_t = l} k_t W[r_t].
//   2. Rounds, one per bit of the wire index, low bit first. The prover
//      sends c0 = sum_i q[2i] W[2i] and c1 = sum_i (q[2i] + q[2i+1]) (W[2i]
//      + W[2i+1]) - C, each minus its pad; the challenge z folds both
//      arrays, v[i] <- v[2i] + z v[2i+1] (an unpaired last entry is paired
//      with zero), and C <- z^2 C + (1 - z^2) c0 + z c1.
//   3. Terminal. With A = W(u) and B = q(u) the folded scalars (C = A B),
//      the prover sends d = A p_B + B p_A - p_D, receives r uniform in the
//      field without zero, and sends m_A = A + r p_A, m_B = B + r p_B. The
//      layer's check
//          C + r (d + p_D) + r^2 p_AB - m_A m_B = 0
//      is affine in the pads (p_AB = p_A p_B is committed and needs no
//      constraint).
//   4. Combination. With mm[i] = prod_j u_j^(bit_j(i)) the monomial weights
//      of the round challenges and qr[r] = sum_{t : r_t = r} k_t mm[l_t]
//      (public), A = <mm, W> and B = <qr, W>: the next layer's weights are
//      a = mm + alpha qr and its claim is A + alpha B.
//
// After the last layer a is the weight vector of the circuit's inputs.
//
// Messages per layer: 2 logw + 3 field elements (the rounds' pairs, d, m_A,
// m_B). Pads per layer: 2 logw + 4 (a pair per round, p_A, p_B, p_AB, p_D).
// Errors per challenge, for a fixed witness: a round 2/|F| (degree 2); the
// terminal 2/(|F| - 1) (two nonzero roots); the point of alpha and the
// assertion weights 2/|F| (alpha: one value; the weights: one linear
// condition).
//
// The hand bound by the rounds is a term's larger wire index h[1] (l above);
// the other, h[0], is r.

#ifndef PRIVACY_PROOFS_ZK_LIB_SUMCHECK_SINGLE_HAND_H_
#define PRIVACY_PROOFS_ZK_LIB_SUMCHECK_SINGLE_HAND_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <mutex>
#include <utility>
#include <vector>

#include "algebra/mul_batch.h"
#include "arrays/dense.h"
#include "random/issued_rounds.h"
#include "random/random.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "sumcheck/quad.h"
#include "util/panic.h"
#include "util/parallel.h"

namespace proofs {

// Whether the engine E's stream has been read past its bound: a transcript's
// open challenge point past its stream budget (BasicTranscript::exhausted);
// never, for an engine without a bound.
template <class E>
auto stream_exhausted(const E &e, int) -> decltype(bool(e.exhausted())) {
  return e.exhausted();
}
template <class E>
bool stream_exhausted(const E &, long) {
  return false;
}

// A challenge uniform in the field without zero, by rejection: whole field
// draws (rng.elt) on consecutive bytes of RNG's stream, one challenge point
// of a transcript, until one is nonzero. No write falls between the
// attempts, so every attempt reads the same point's stream. The attempts
// are bounded by the point's stream budget (random/transcript.h's
// fs_stream_budget, k + kFSStreamExtraBytes bytes with the point's grants):
// the read that passes it marks the transcript exhausted, the sampler stops
// drawing, and the proof is then refused by the prover and rejected by the
// verifier (gordiehowe/system.h, after the branches' join), whatever the
// element returned. There is no fallback element: an exhausted sampler's
// value decides nothing.
template <class Field, class Engine>
typename Field::Elt nonzero_challenge(Engine &rng, const Field &F) {
  typename Field::Elt r = rng.elt(F);
  while (r == F.zero() && !stream_exhausted(rng, 0)) r = rng.elt(F);
  return r;
}

template <class Field>
class SingleHand {
 public:
  using Elt = typename Field::Elt;
  using Accum = typename Field::Accum;

  // --------------------------------------------------------------------
  // Layout of a layer's pads and messages.
  // --------------------------------------------------------------------
  // Pads: (s0, s1) per round, then p_A, p_B, p_AB, p_D.
  static size_t pads(size_t logw) { return 2 * logw + 4; }
  static size_t pad_a(size_t logw) { return 2 * logw; }
  static size_t pad_b(size_t logw) { return 2 * logw + 1; }
  static size_t pad_ab(size_t logw) { return 2 * logw + 2; }
  static size_t pad_d(size_t logw) { return 2 * logw + 3; }
  // Messages: (c0 - s0, c1 - s1) per round, then d, m_A, m_B.
  static size_t messages(size_t logw) { return 2 * logw + 3; }

  static size_t pad_size(const Circuit<Field> &c) {
    size_t n = 0;
    for (size_t i = 0; i < c.nl; ++i) n += pads(c.l[i].logw);
    return n;
  }
  static size_t message_size(const Circuit<Field> &c) {
    size_t n = 0;
    for (size_t i = 0; i < c.nl; ++i) n += messages(c.l[i].logw);
    return n;
  }

  // --------------------------------------------------------------------
  // The circuit's terms, decoded once.
  // --------------------------------------------------------------------
  // A term's coefficient kind, in the top bits of Term::k: the gate's
  // weight (coefficient one), the gate's weight times constant k, or the
  // weight of assertion k of the layer (in the order of the layer's terms).
  static constexpr uint32_t kUnit = 0, kScaled = 1, kAssert = 2;
  static constexpr uint32_t kKindShift = 30;
  static constexpr uint32_t kPayload = (uint32_t(1) << kKindShift) - 1;
  struct Term {
    // The index a pass adds into, the index it reads, the gate.
    uint32_t out, in, g, k;
  };
  // The terms sorted by OUT (stable), cut into pieces of about equal
  // length: piece p is terms [cuts[p], cuts[p + 1]). A cut may fall inside
  // the terms of one entry (the constant wire is a hand of every linear
  // term, so one entry can hold a large share of a layer's terms): the
  // piece that holds an entry's first term writes the entry, and a piece
  // that begins inside an entry's terms keeps its partial sum of them
  // apart, added to the entry after the pieces have run (pass).
  struct Pass {
    std::vector<Term> terms;
    std::vector<size_t> cuts;
  };
  struct LayerIndex {
    // BY_R adds into the hand the rounds do not bind (qr), which prover and
    // verifier both compute.
    Pass by_r;
    size_t nassert = 0;
    // The layer's outputs: the wires of the layer above, or the circuit's.
    size_t nout = 0;
  };
  struct Index {
    std::vector<LayerIndex> l;
    // The elements the first point of each layer draws besides alpha.
    size_t weights(size_t ly) const {
      return l[ly].nassert + (ly == 0 ? l[0].nout : 0);
    }
    // Per layer the pass that adds into the bound hand (q), which only the
    // prover computes: built from the circuit by prepare_prover (a
    // prover's load) or else its first bound_hand (by one thread), so a
    // verifier never builds it.
    mutable std::once_flag by_l_once;
    mutable std::vector<Pass> by_l;
  };

  // A piece holds at least kPieceTerms terms (the grain of the passes
  // under a runner: products are cheap in characteristic two), and a pass
  // has at most kPieces pieces.
  static constexpr size_t kPieceTerms =
      Field::kCharacteristicTwo ? 4096 : 1024;
  static constexpr size_t kPieces = 64;

  // Builds the index's prover-only pass (Index::by_l) of circuit C, once:
  // a prover calls it at its load; bound_hand calls it otherwise.
  static void prepare_prover(const Circuit<Field> &c, const Index &ix,
                             const Field &F) {
    std::call_once(ix.by_l_once, [&] {
      ix.by_l.resize(c.nl);
      for (size_t k = 0; k < c.nl; ++k) {
        LayerIndex li;
        ix.by_l[k] = sorted(layer_terms(c, k, F, li), size_t(c.l[k].nw));
      }
    });
  }

  static std::unique_ptr<Index> index(const Circuit<Field> &c,
                                      const Field &F) {
    check(c.logc == 0 && c.nc == 1, "single-hand sumcheck: one copy");
    auto ix = std::make_unique<Index>();
    ix->l.resize(c.nl);
    for (size_t ly = 0; ly < c.nl; ++ly) {
      LayerIndex &li = ix->l[ly];
      std::vector<Term> t = layer_terms(c, ly, F, li);
      for (auto &x : t) std::swap(x.out, x.in);
      li.by_r = sorted(t, size_t(c.l[ly].nw));
    }
    return ix;
  }

  // --------------------------------------------------------------------
  // The challenges of one layer and the verifier's replay.
  // --------------------------------------------------------------------
  struct LayerChallenges {
    std::vector<Elt> z;
    Elt r, alpha;
  };

  // The working vectors of prove and replay: the layer weights A and RHO,
  // the round challenges Z, the monomial weights MM and the other hand QR,
  // and the prover's bound hand Q and its fold targets QS, WS and WS2. A
  // caller that keeps one from run to run (gordiehowe/compiler/
  // prover_scratch.h) writes pages the process already holds; each vector
  // is resized and written before it is read, so a run reads nothing an
  // earlier run left. WEIGHTS, the runs' result, trades its storage with
  // A's.
  struct Work {
    std::vector<Elt> a, rho, z;
    parallel::Buffer<Elt> mm, qr, q, qs, ws, ws2;
  };

  // The first point of layer LY on TS: the previous layer's alpha (LY > 0;
  // into ALPHA), then the output weights (layer 0; into A) and the layer's
  // assertion weights (into RHO).
  template <class Hash>
  static void draw_weights(const Index &ix, size_t ly,
                           BasicTranscript<Hash> &ts, Elt *alpha,
                           std::vector<Elt> &a, std::vector<Elt> &rho,
                           const Field &F) {
    ts.extend_point_budget_for(ix.weights(ly) + 1, F);
    if (ly > 0) *alpha = ts.elt(F);
    if (ly == 0) {
      a.resize(ix.l[0].nout);
      for (auto &x : a) x = ts.elt(F);
    }
    rho.resize(ix.l[ly].nassert);
    for (auto &x : rho) x = ts.elt(F);
  }

  // The verifier's transcript on the messages MSG (message_size(c) of
  // them): the challenges of every layer into CH and the input weights
  // into WEIGHTS (one per wire of the last layer). With AUX (the prover's
  // replay of its own proof) the input weights are AUX and no weight
  // vector is computed. WORK: the working vectors, when the caller keeps
  // them.
  template <class Hash>
  static void replay(const Circuit<Field> &c, const Index &ix, const Elt *msg,
                     BasicTranscript<Hash> &ts,
                     std::vector<LayerChallenges> &ch,
                     std::vector<Elt> &weights, const std::vector<Elt> *aux,
                     const Field &F, Work *work = nullptr,
                     IssuedRounds *cut = nullptr) {
    // CUT (the verifier's, a 16-byte field with SHA-256 only): the rounds
    // replayed for an aggregate (replay_issued), whose obligations CUT
    // records or, when its segment is replayed, takes. Without a cut, or
    // when the cut replay fails, the ordinary replay runs with the
    // transcript marked exhausted, so no proof is accepted.
    if (cut) {
      if constexpr (std::is_same_v<Hash, SHA256> && Field::kBytes == 16) {
        if (!aux && replay_issued(c, ix, msg, ts, ch, weights, F, *cut)) return;
      }
      ts.absorb_exhausted(true);
    }
    ch.assign(c.nl, LayerChallenges{});
    Work own;
    Work &wk = work != nullptr ? *work : own;
    std::vector<Elt> &a = wk.a, &rho = wk.rho;
    parallel::Buffer<Elt> &mm = wk.mm, &qr = wk.qr;
    size_t at = 0;
    for (size_t ly = 0; ly < c.nl; ++ly) {
      const size_t logw = c.l[ly].logw;
      draw_weights(ix, ly, ts, ly > 0 ? &ch[ly - 1].alpha : nullptr, a, rho,
                   F);
      if (ly > 0 && aux == nullptr) combine(a, mm, qr, ch[ly - 1].alpha, F);
      LayerChallenges &lc = ch[ly];
      lc.z.resize(logw);
      for (size_t j = 0; j < logw; ++j) {
        ts.write(&msg[at], 1, 2, F);
        at += 2;
        lc.z[j] = ts.elt(F);
      }
      ts.write(msg[at++], F);
      lc.r = nonzero_challenge(ts, F);
      ts.write(&msg[at], 1, 2, F);
      at += 2;
      if (aux == nullptr) other_hand(c, ix, ly, a, rho, lc.z, mm, qr, F);
    }
    if (c.nl > 0) {
      ch[c.nl - 1].alpha = ts.elt(F);
      if (aux == nullptr) combine(a, mm, qr, ch[c.nl - 1].alpha, F);
    }
    weights.swap(a);
    if (aux != nullptr) {
      parallel::reserve_large(weights, aux->size());
      weights.assign(aux->begin(), aux->end());
    }
  }

  // --------------------------------------------------------------------
  // The prover.
  // --------------------------------------------------------------------
  // Proves C on the wires IN (IN[ly] the inputs of layer ly, which the
  // rounds only read) with the pads PADS (pad_size(c), in layout order):
  // the masked messages into MSG and the input weights into WEIGHTS.
  // INPUT, when given, is the last layer's input in place of IN's (which
  // is then null: ProverLayers::eval_circuit on a kept input).
  // REQUIRE_SATISFIED checks each layer's claim against its terminal
  // values; a test clears it to prove an unsatisfied circuit. WORK: the
  // working vectors, when the caller keeps them.
  template <class Hash>
  static void prove(const Circuit<Field> &c, const Index &ix,
                    const std::vector<std::unique_ptr<Dense<Field>>> &in,
                    const Elt *pads, std::vector<Elt> &msg,
                    std::vector<Elt> &weights, BasicTranscript<Hash> &ts,
                    const Field &F, bool require_satisfied = true,
                    const Dense<Field> *input = nullptr,
                    Work *work = nullptr) {
    msg.clear();
    msg.reserve(message_size(c));
    Work own;
    Work &wk = work != nullptr ? *work : own;
    std::vector<Elt> &a = wk.a, &rho = wk.rho, &z = wk.z;
    parallel::Buffer<Elt> &mm = wk.mm, &qr = wk.qr, &q = wk.q, &qs = wk.qs,
                          &ws = wk.ws, &ws2 = wk.ws2;
    Elt alpha = F.zero();
    // The previous layer's terminal values; the claim <a, V> is zero on
    // the circuit's outputs.
    Elt A = F.zero(), B = F.zero();
    for (size_t ly = 0; ly < c.nl; ++ly) {
      const size_t logw = c.l[ly].logw, nw = size_t(c.l[ly].nw);
      draw_weights(ix, ly, ts, &alpha, a, rho, F);
      if (ly > 0) combine(a, mm, qr, alpha, F);
      Elt claim = ly > 0 ? F.addf(A, F.mulf(alpha, B)) : F.zero();
      const Dense<Field> *layer =
          input != nullptr && ly + 1 == c.nl ? input : in.at(ly).get();
      check(layer != nullptr && layer->v_.size() >= nw,
            "single-hand sumcheck: layer wires");
      const Elt *const w = layer->v_.data();
      bound_hand(c, ix, ly, a, rho, w, q, F);
      // The rounds. Q folds from its storage into a scratch of half the
      // size, and back; the wires fold out of their layer into two
      // scratches of a half and a quarter, so the layer is only read.
      if (logw > 0) {
        qs.resize((nw + 1) / 2);
        ws.resize((nw + 1) / 2);
        ws2.resize((nw + 3) / 4);
      }
      const Elt *qc = q.data(), *wc = w;
      size_t m = nw;
      z.resize(logw);
      for (size_t j = 0; j < logw; ++j) {
        Elt c0, p1;
        round_sums(qc, wc, m, c0, p1, F);
        const Elt c1 = F.subf(p1, claim);
        const Elt out[2] = {F.subf(c0, pads[2 * j]),
                            F.subf(c1, pads[2 * j + 1])};
        msg.push_back(out[0]);
        msg.push_back(out[1]);
        ts.write(out, 1, 2, F);
        z[j] = ts.elt(F);
        // C <- z^2 C + (1 - z^2) c0 + z c1.
        const Elt z2 = F.mulf(z[j], z[j]);
        claim = F.addf(
            F.addf(F.mulf(z2, claim), F.mulf(F.subf(F.one(), z2), c0)),
            F.mulf(z[j], c1));
        Elt *const qn = j % 2 == 0 ? qs.data() : q.data();
        Elt *const wn = j % 2 == 0 ? ws.data() : ws2.data();
        fold(qc, qn, m, z[j], F);
        fold(wc, wn, m, z[j], F);
        qc = qn;
        wc = wn;
        m = (m + 1) / 2;
      }
      check(m == 1, "single-hand sumcheck: the rounds bind every wire");
      A = wc[0];
      B = qc[0];
      check(!require_satisfied || claim == F.mulf(A, B),
            "single-hand sumcheck: claim == W(u) q(u)");
      const Elt &pa = pads[pad_a(logw)], &pb = pads[pad_b(logw)];
      const Elt d = F.subf(F.addf(F.mulf(A, pb), F.mulf(B, pa)),
                           pads[pad_d(logw)]);
      msg.push_back(d);
      ts.write(d, F);
      const Elt r = nonzero_challenge(ts, F);
      const Elt m_ab[2] = {F.addf(A, F.mulf(r, pa)), F.addf(B, F.mulf(r, pb))};
      msg.push_back(m_ab[0]);
      msg.push_back(m_ab[1]);
      ts.write(m_ab, 1, 2, F);
      other_hand(c, ix, ly, a, rho, z, mm, qr, F);
      pads += SingleHand::pads(logw);
    }
    if (c.nl > 0) {
      alpha = ts.elt(F);
      combine(a, mm, qr, alpha, F);
    }
    weights.swap(a);
  }

  // The monomial weights mm[i] = prod_j z_j^(bit_j(i)) for i < N, as the
  // products lo[i mod 2^s] hi[i div 2^s] of the monomials of the low s =
  // floor(|z| / 2) challenges and of the others: the two tables, of about
  // sqrt(N) entries, by doubling on the calling thread, and the N products
  // in chunks under a runner (a doubling of the whole table would run its
  // short early steps on one thread and wait for each step's chunks before
  // the next). A doubling step scales the table's first half by one
  // challenge in one batch (algebra/mul_batch.h); where the field batches,
  // the N products are runs of LO, each scaled by one entry of HI in one
  // batch, and every other field multiplies entry by entry (measured:
  // staging costs GF(2^128) time). Field products are exact, so the
  // entries are the doubling's.
  static void monomials(const std::vector<Elt> &z, size_t n,
                        parallel::Buffer<Elt> &mm, const Field &F) {
    mm.resize(n);
    if (n == 0) return;
    check(z.size() >= 64 || ((n - 1) >> z.size()) == 0,
          "single-hand sumcheck: monomial weights");
    const size_t s = z.size() / 2;
    const size_t mask = (size_t(1) << s) - 1;
    const size_t nlo = std::min(n, mask + 1);
    const size_t nhi = ((n - 1) >> s) + 1;
    // T[i] = prod_j zs[j]^(bit_j(i)) for i < M.
    const auto table = [&F](const Elt *zs, size_t m) {
      std::vector<Elt> t(m);
      t[0] = F.one();
      size_t len = 1;
      for (size_t j = 0; len < m; ++j) {
        const size_t top = std::min(len, m - len);
        std::copy(t.begin(), t.begin() + top, t.begin() + len);
        scale_batch(F, t.data() + len, zs[j], top);
        len += top;
      }
      return t;
    };
    const std::vector<Elt> lo = table(z.data(), nlo);
    const std::vector<Elt> hi = table(z.data() + s, nhi);
    const size_t grain = std::max<size_t>(
        kRoundGrain, parallel::grain_for(n, parallel::kChunks));
    Elt *const out = mm.data();
    parallel::for_chunks(n, grain, [&, out](size_t b, size_t e) {
      if constexpr (kMulBatch<Field> > 1) {
        for (size_t i = b; i < e;) {
          const size_t run = std::min(e, ((i >> s) + 1) << s) - i;
          std::copy_n(lo.data() + (i & mask), run, out + i);
          scale_batch(F, out + i, hi[i >> s], run);
          i += run;
        }
      } else {
        for (size_t i = b; i < e; ++i)
          out[i] = F.mulf(lo[i & mask], hi[i >> s]);
      }
    });
  }

 private:
  // Reproduce the same weights while exporting the private round messages
  // to an aggregate transcript. A cut is only available for the V2 fields.
  // The caller must prove each prefix digest, XOF head and replacement.
  template <class Hash>
  static bool replay_issued(const Circuit<Field> &c, const Index &ix,
                            const Elt *msg, BasicTranscript<Hash> &ts,
                            std::vector<LayerChallenges> &ch,
                            std::vector<Elt> &weights, const Field &f,
                            IssuedRounds &cut) {
    using Point = IssuedRounds::Point;
    const bool replay = cut.segment.replay;
    if (!c.nl || (!replay && (!cut.points.empty() || !cut.payload.empty())))
      return false;
    std::vector<Elt> a, rho;
    parallel::Buffer<Elt> mm, qr;
    ch.assign(c.nl, LayerChallenges{});
    draw_weights(ix, 0, ts, nullptr, a, rho, f);
    ts.close_open_point();
    auto branch = ts.clone();
    size_t at = 0, which = 0;
    auto point = [&](Point::Kind kind) -> Point * {
      if (!replay) cut.add(kind);
      if (which >= cut.points.size()) return nullptr;
      auto &p = cut.points[which++];
      if (p.kind != kind || p.writeback() + 32 > cut.payload.size())
        return nullptr;
      if (!replay || kind == Point::kMasked) {
        for (size_t j = 0; j < p.width() / 16; ++j)
          f.to_bytes_field(cut.payload.data() + p.start() + 16 * j, msg[at + j]);
      }
      if (!replay) {
        if (kind == Point::kD)
          branch.write(msg[at], f);
        else
          branch.write(msg + at, 1, 2, f);
        branch.get(p.key.data());
      }
      if (!replay || kind == Point::kMasked) {
        FSXOF xof(p.key.data(), 32, ts.seed().bytes, 32, 32);
        xof.bytes(p.head.data(), 32);
        std::copy(p.head.begin(), p.head.end(),
                  cut.payload.begin() + p.writeback());
      }
      if (kind == Point::kMasked && replay) branch.pending_point(p.key);
      at += p.width() / 16;
      return &p;
    };
    for (size_t ly = 0; ly < c.nl; ++ly) {
      if (ly) {
        draw_weights(ix, ly, branch, &ch[ly - 1].alpha, a, rho, f);
        combine(a, mm, qr, ch[ly - 1].alpha, f);
      }
      auto &lc = ch[ly];
      // m_A from the preceding layer is the part of the incoming
      // claim absent when the aggregate replays a zero in that slot.
      Elt contribution = ly && !replay ? msg[at - 2] : f.zero();
      for (size_t j = 0; j < c.l[ly].logw; ++j) {
        const auto *p = point(Point::kPair);
        if (!p) return false;
        const auto z = f.of_bytes_field(p->head.data());
        if (!z || (!replay && branch.elt(f) != *z)) return false;
        lc.z.push_back(*z);
        if (!replay) {
          const Elt sq = f.mulf(*z, *z);
          f.mul(contribution, sq);
          f.add(contribution, f.mulf(f.subf(f.one(), sq), msg[at - 2]));
          f.add(contribution, f.mulf(*z, msg[at - 1]));
        }
      }
      auto *p = point(Point::kD);
      if (!p) return false;
      const auto r = f.of_bytes_field(p->head.data());
      if (!r || *r == f.zero() || (!replay && branch.elt(f) != *r)) return false;
      lc.r = *r;
      // Account for the missing product m_A*m_B at this terminal too.
      // The last pair stays public, preserving the input claim.
      if (!replay) {
        if (ly + 1 < c.nl) f.sub(contribution, f.mulf(msg[at], msg[at + 1]));
        f.to_bytes_field(
            p->replacement.data(),
            f.addf(msg[at - 1], f.mulf(contribution, f.invertf(*r))));
      }
      if (!point(Point::kMasked)) return false;
      other_hand(c, ix, ly, a, rho, lc.z, mm, qr, f);
    }
    ch.back().alpha = branch.elt(f);
    combine(a, mm, qr, ch.back().alpha, f);
    weights = std::move(a);
    return which == cut.points.size() && !branch.exhausted() &&
           ts.pending_segment(cut.segment, cut.payload);
  }

  // The terms of layer LY of C in the order of its Quad, each with OUT its
  // bound hand h[1] and IN the other h[0]; sets LI's output count and
  // assertion count (an assertion term's payload numbers it in this order).
  static std::vector<Term> layer_terms(const Circuit<Field> &c, size_t ly,
                                       const Field &F, LayerIndex &li) {
    const Layer<Field> &layer = c.l[ly];
    const Quad<Field> &quad = *layer.quad;
    li.nout = ly == 0 ? size_t(c.nv) : size_t(c.l[ly - 1].nw);
    li.nassert = 0;
    const size_t nw = size_t(layer.nw), n = size_t(quad.size());
    check((nw >> layer.logw) == 0 || nw == (size_t(1) << layer.logw),
          "single-hand sumcheck: nw <= 2^logw");
    const auto &dt = quad.deltas();
    const auto &vc = quad.delta_indices();
    const auto &kv = quad.constants();
    check(kv.size() <= kPayload, "single-hand sumcheck: constants");
    std::vector<Term> t(n);
    uint32_t g = 0, h0 = 0, h1 = 0;
    for (size_t i = 0; i < n; ++i) {
      const auto &d = dt[vc[i]];
      g += uint32_t(d.dg);
      h0 += uint32_t(d.dh[0]);
      h1 += uint32_t(d.dh[1]);
      check(size_t(g) < li.nout && size_t(h0) < nw && size_t(h1) < nw,
            "single-hand sumcheck: a term's wires");
      uint32_t k;
      if (kv[d.vi] == F.zero()) {
        check(li.nassert < kPayload, "single-hand sumcheck: assertions");
        k = (kAssert << kKindShift) | uint32_t(li.nassert++);
      } else if (kv[d.vi] == F.one()) {
        k = kUnit << kKindShift;
      } else {
        k = (kScaled << kKindShift) | d.vi;
      }
      t[i] = Term{h1, h0, g, k};
    }
    return t;
  }

 public:
  // --------------------------------------------------------------------
  // The kernels of the layers (sumcheck/single_hand_test.cc checks them
  // against their definitions).
  // --------------------------------------------------------------------
  // T sorted by OUT (a stable counting sort over NW indices), with its
  // pieces.
  static Pass sorted(const std::vector<Term> &t, size_t nw) {
    Pass p;
    const size_t n = t.size();
    std::vector<size_t> at(nw + 1, 0);
    for (const Term &x : t) ++at[size_t(x.out) + 1];
    for (size_t i = 0; i < nw; ++i) at[i + 1] += at[i];
    p.terms.resize(n);
    for (const Term &x : t) p.terms[at[x.out]++] = x;
    const size_t target = std::max(kPieceTerms, (n + kPieces - 1) / kPieces);
    p.cuts.push_back(0);
    for (size_t i = target; i < n; i += target) p.cuts.push_back(i);
    p.cuts.push_back(n);
    return p;
  }

  // A term's coefficient: the gate's weight (times its constant), or its
  // assertion weight.
  static Elt coefficient(const Term &t, const Elt *a, const Elt *rho,
                         const Elt *kv, const Field &F) {
    const uint32_t kind = t.k >> kKindShift;
    if (kind == kUnit) return a[t.g];
    if (kind == kScaled) return F.mulf(a[t.g], kv[t.k & kPayload]);
    return rho[t.k & kPayload];
  }

  // OUT[o] = sum of coefficient(t) X[t.in] over the terms of PASS adding
  // into o, for o < N: the pieces under a runner (util/parallel.h), one
  // piece per task. A piece writes the entries whose first term it holds;
  // its partial sum of an entry begun in an earlier piece goes to HEAD and
  // is added to the entry afterwards, in piece order. Field sums are exact,
  // so the result does not depend on the cuts. OUT is written once: a
  // piece also zeroes the entries no term adds into, from its first output
  // (0 for the first piece) to the next piece's (N after the last). Where
  // the field batches, a piece forms its terms' products in stages of
  // kBatchStage terms, one batch per stage (algebra/mul_batch.h), and adds
  // them up entry by entry; every other field sums each entry's products
  // lazily (Accum), term by term.
  static void pass(const Pass &p, const Elt *a, const Elt *rho, const Elt *kv,
                   const Elt *x, size_t n, parallel::Buffer<Elt> &out,
                   const Field &F) {
    out.resize(n);
    const size_t np = p.cuts.size() - 1, nt = p.terms.size();
    const Term *const t = p.terms.data();
    Elt *const o = out.data();
    std::vector<Elt> head(np, F.zero());
    Elt *const h = head.data();
    parallel::for_each(np, 1, [&](size_t pc) {
      size_t i = p.cuts[pc];
      const size_t e = p.cuts[pc + 1];
      const size_t stop = e < nt ? size_t(t[e].out) : n;
      size_t next = pc == 0 || i >= nt ? 0 : size_t(t[i].out);
      const Elt zero = F.zero();
      bool continued = i > 0 && i < e && t[i].out == t[i - 1].out;
      // Entry AT's sum: written to OUT, or to HEAD for the piece's first
      // entry when an earlier piece began it; the entries before it that
      // no term adds into are zeroed.
      const auto write = [&](uint32_t at, const Elt &sum) {
        for (; next < at; ++next) o[next] = zero;
        next = size_t(at) + 1;
        (continued ? h[pc] : o[at]) = sum;
        continued = false;
      };
      if constexpr (kMulBatch<Field> > 1) {
        constexpr size_t kS = kBatchStage<Field>;
        Elt k[kS], v[kS];
        uint32_t at = i < e ? t[i].out : 0;
        Elt sum = zero;
        for (size_t sb = i; sb < e; sb += kS) {
          const size_t ns = std::min(kS, e - sb);
          for (size_t j = 0; j < ns; ++j) {
            k[j] = coefficient(t[sb + j], a, rho, kv, F);
            v[j] = x[t[sb + j].in];
          }
          mul_batch(F, k, v, ns);
          for (size_t j = 0; j < ns; ++j) {
            if (t[sb + j].out != at) {
              write(at, sum);
              at = t[sb + j].out;
              sum = k[j];
            } else {
              F.add(sum, k[j]);
            }
          }
        }
        if (i < e) write(at, sum);
      } else {
        while (i < e) {
          const uint32_t at = t[i].out;
          Accum acc{};
          for (; i < e && t[i].out == at; ++i)
            F.mac(acc, coefficient(t[i], a, rho, kv, F), x[t[i].in]);
          write(at, F.reduce(acc));
        }
      }
      for (; next < stop; ++next) o[next] = zero;
    });
    for (size_t pc = 1; pc < np; ++pc) {
      const size_t i = p.cuts[pc];
      if (i < p.cuts[pc + 1] && t[i].out == t[i - 1].out)
        F.add(o[t[i].out], h[pc]);
    }
  }

  // q[l] = sum_{t : l_t = l} k_t W[r_t].
  static void bound_hand(const Circuit<Field> &c, const Index &ix, size_t ly,
                         const std::vector<Elt> &a, const std::vector<Elt> &rho,
                         const Elt *w, parallel::Buffer<Elt> &q,
                         const Field &F) {
    prepare_prover(c, ix, F);
    pass(ix.by_l[ly], a.data(), rho.data(),
         c.l[ly].quad->constants().data(), w, size_t(c.l[ly].nw), q, F);
  }

  // MM, the monomial weights of the layer's round challenges Z, and
  // qr[r] = sum_{t : r_t = r} k_t mm[l_t].
  static void other_hand(const Circuit<Field> &c, const Index &ix, size_t ly,
                         const std::vector<Elt> &a, const std::vector<Elt> &rho,
                         const std::vector<Elt> &z, parallel::Buffer<Elt> &mm,
                         parallel::Buffer<Elt> &qr, const Field &F) {
    const size_t nw = size_t(c.l[ly].nw);
    monomials(z, nw, mm, F);
    pass(ix.l[ly].by_r, a.data(), rho.data(),
         c.l[ly].quad->constants().data(), mm.data(), nw, qr, F);
  }

  // The next layer's weights a = mm + alpha qr: where the field batches,
  // in stages of kBatchStage entries, qr's entries scaled by alpha in one
  // batch (algebra/mul_batch.h), then mm added; every other field entry by
  // entry (measured: staging costs GF(2^128) time).
  static void combine(std::vector<Elt> &a, const parallel::Buffer<Elt> &mm,
                      const parallel::Buffer<Elt> &qr, const Elt &alpha,
                      const Field &F) {
    const size_t n = mm.size();
    parallel::reserve_large(a, n);
    a.resize(n);
    Elt *const o = a.data();
    parallel::for_chunks(
        n, parallel::grain_for(n, parallel::kChunks), [&](size_t b, size_t e) {
          if constexpr (kMulBatch<Field> > 1) {
            constexpr size_t kS = kBatchStage<Field>;
            for (size_t i = b; i < e;) {
              const size_t k = std::min(kS, e - i);
              std::copy_n(qr.data() + i, k, o + i);
              scale_batch(F, o + i, alpha, k);
              for (size_t j = i; j < i + k; ++j) F.add(o[j], mm[j]);
              i += k;
            }
          } else {
            for (size_t i = b; i < e; ++i)
              o[i] = F.addf(mm[i], F.mulf(alpha, qr[i]));
          }
        });
  }

  // The pairs per chunk below which splitting a round does not pay: the
  // two-hand prover's measured grain of its round sums (prover_layers.h's
  // kEvalsGrain), 1024 in odd characteristic and 4096 in characteristic
  // two.
  static constexpr size_t kRoundGrain =
      Field::kCharacteristicTwo ? 4096 : 1024;

  // C0 = sum_i q[2i] w[2i] and P1 = sum_i (q[2i] + q[2i+1]) (w[2i] +
  // w[2i+1]) over the M entries, an unpaired last entry paired with zero:
  // one pair of partial sums per chunk, added in chunk order. Where the
  // field batches, a chunk gathers the factors of kBatchStage pairs at a
  // time and sums each stage's products in batches (algebra/mul_batch.h);
  // every other field multiplies pair by pair (measured: staging costs
  // GF(2^128) time).
  static void round_sums(const Elt *q, const Elt *w, size_t m, Elt &c0,
                         Elt &p1, const Field &F) {
    const size_t half = m / 2;
    const size_t grain = std::max<size_t>(
        kRoundGrain, parallel::grain_for(half, parallel::kChunks));
    std::vector<std::array<Elt, 2>> part(parallel::chunks(half, grain));
    parallel::for_chunks(half, grain, [&](size_t b, size_t e) {
      Accum s0{}, s1{};
      if constexpr (kMulBatch<Field> > 1) {
        constexpr size_t kS = kBatchStage<Field>;
        Elt q0[kS], w0[kS], qp[kS], wp[kS];
        for (size_t i = b; i < e;) {
          const size_t k = std::min(kS, e - i);
          for (size_t j = 0; j < k; ++j) {
            const Elt *const qi = q + 2 * (i + j), *const wi = w + 2 * (i + j);
            q0[j] = qi[0];
            w0[j] = wi[0];
            qp[j] = F.addf(qi[0], qi[1]);
            wp[j] = F.addf(wi[0], wi[1]);
          }
          mac_batch(F, s0, q0, w0, k);
          mac_batch(F, s1, qp, wp, k);
          i += k;
        }
      } else {
        for (size_t i = b; i < e; ++i) {
          F.mac(s0, q[2 * i], w[2 * i]);
          F.mac(s1, F.addf(q[2 * i], q[2 * i + 1]),
                F.addf(w[2 * i], w[2 * i + 1]));
        }
      }
      part[b / grain] = {F.reduce(s0), F.reduce(s1)};
    });
    c0 = F.zero();
    p1 = F.zero();
    for (const auto &x : part) {
      F.add(c0, x[0]);
      F.add(p1, x[1]);
    }
    if (m % 2 == 1) {
      const Elt last = F.mulf(q[m - 1], w[m - 1]);
      F.add(c0, last);
      F.add(p1, last);
    }
  }

  // DST[i] = SRC[2i] + z SRC[2i+1] over the M entries of SRC, an unpaired
  // last entry copied. Where the field batches, in stages of kBatchStage
  // outputs, the odd entries gathered into DST and scaled by z in one batch
  // (algebra/mul_batch.h), then the even entries added; every other field
  // entry by entry (measured: staging costs GF(2^128) time). SRC and DST
  // do not overlap.
  static void fold(const Elt *src, Elt *dst, size_t m, const Elt &z,
                   const Field &F) {
    const size_t half = m / 2;
    const size_t grain = std::max<size_t>(
        kRoundGrain, parallel::grain_for(half, parallel::kChunks));
    parallel::for_chunks(half, grain, [&](size_t b, size_t e) {
      if constexpr (kMulBatch<Field> > 1) {
        constexpr size_t kS = kBatchStage<Field>;
        for (size_t i = b; i < e;) {
          const size_t k = std::min(kS, e - i);
          for (size_t j = i; j < i + k; ++j) dst[j] = src[2 * j + 1];
          scale_batch(F, dst + i, z, k);
          for (size_t j = i; j < i + k; ++j) F.add(dst[j], src[2 * j]);
          i += k;
        }
      } else {
        for (size_t i = b; i < e; ++i)
          dst[i] = F.addf(src[2 * i], F.mulf(z, src[2 * i + 1]));
      }
    });
    if (m % 2 == 1) dst[half] = src[m - 1];
  }
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_SUMCHECK_SINGLE_HAND_H_
