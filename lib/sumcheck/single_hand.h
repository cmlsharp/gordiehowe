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
// After the last layer a is the weight vector of the circuit's inputs,
// held as its parts (InputWeights): the last round challenges' monomial
// tables and alpha qr at the last layer's h[0] wires, the only wires where
// qr may be nonzero, which the index stores.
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
#include <bit>
#include <cstdint>
#include <cstring>
#include <memory>
#include <span>
#include <utility>
#include <vector>

#include "algebra/mul_batch.h"
#include "arrays/dense.h"
#include "random/issued_rounds.h"
#include "random/random.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "sumcheck/input_weights.h"
#include "sumcheck/quad.h"
#include "util/aligned_bytes.h"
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
  // The circuit's layers, indexed once.
  // --------------------------------------------------------------------
  // A pass reads a layer's terms in the order of its Quad (sorted by the
  // Morton order of the hands, then the gate; EQuad::canonicalize) and
  // decodes them from its deltas as it goes. The layer's index is a
  // directory of places where the decoder may resume. Each place is an
  // entry: a run of consecutive terms of one Morton block (both hands'
  // wire indices fixed above the layer's block shift), with the decoder's
  // state before its first term. A pass adds each term into the hand it
  // writes, h[0] or h[1], so all of an entry's terms write one column (a
  // block of 2^shift outputs). The pass's lanes are runs of whole columns,
  // each the only writer of its outputs, and run in parallel. The first
  // column holds the constant wire 0, a hand of every linear term, so it
  // can hold a large share of a layer's terms: its entries are cut into
  // chunks that run in parallel too, each into its own sums of the first
  // column's outputs, added together after the lanes.
  //
  // A term's coefficient kind, by the index of its constant in the Quad:
  // the weight of the layer's next assertion term (constant zero), the
  // gate's weight (constant one), or the gate's weight times the constant.
  static constexpr uint8_t kAssert = 0, kUnit = 1, kScaled = 2;
  // A directory entry: the terms [start, next entry's start) of the Quad,
  // and the decoder's state before term START: the gate and the hands of
  // term START - 1 (zero before term 0) and the assertion terms before it.
  struct Entry {
    uint32_t start, g, h0, h1, nassert;
  };
  static_assert(sizeof(Entry) == 20 && alignof(Entry) == 4,
                "an entry is five 32-bit words, as the stored index holds it");
  // A pass's schedule over the entries. ORDER lists the entries by the
  // column of the hand the pass writes, in Quad order within a column. The
  // first column's entries are ORDER[shared[j], shared[j + 1]), one chunk
  // per j (at least one chunk, possibly empty). Lane j runs the entries
  // ORDER[at[j], at[j + 1]) and writes the outputs [lo[j], lo[j + 1]);
  // at[0] is the first column's end, lo[0] the first column's width and
  // lo.back() the layer's wire count. The arrays are in place in the
  // index's bytes (Index).
  struct Lanes {
    std::span<const uint32_t> order, shared, at, lo;
  };
  struct LayerIndex {
    size_t nassert = 0;
    // The layer's outputs: the wires of the layer above, or the circuit's.
    size_t nout = 0;
    // The layer's wires, and the width of its first column.
    size_t nw = 0, w0 = 0;
    std::span<const uint8_t> kind;
    // The entries in Quad order, then one closing entry (start the term
    // count).
    std::span<const Entry> entries;
    // The pass into h[0] (qr, which prover and verifier both compute) and
    // the pass into h[1] (q, the prover's; empty in a verifier's index).
    Lanes into_h0, into_h1;
    // The last layer's wires that some term names as h[0], increasing: the
    // positions where qr, and so the input weights' sparse part, may be
    // nonzero (InputWeights). Empty on every other layer.
    std::span<const uint32_t> h0_wires;
  };
  // The index's stored form is two blocks of bytes, which a runtime file
  // holds as they are and the index reads in place (view): SHARED, what
  // both parties read, and PROVER, the passes into h[1] (empty in a
  // verifier's index). Each block is a header of 64-bit words, the layer
  // count and per layer its fields (kSharedFields or kProverFields), then
  // per layer its arrays in the order below, each at a 64-byte aligned
  // offset and the block's length a whole number of 64-byte lines. The
  // shared block's fields are a layer's nassert, nout, nw, w0, its kind,
  // entry, order, chunk and lane counts (the lanes' at and lo arrays have
  // one count) and its h[0] wire count, and its arrays kind, entries, the
  // pass into h[0]'s order, shared, at and lo, and h0_wires. The prover
  // block's fields are the order,
  // chunk and lane counts of the pass into h[1], and its arrays that
  // pass's order, shared, at and lo. Integers are little-endian.
  static constexpr size_t kSharedFields = 10, kProverFields = 3;
  struct Index {
    std::vector<LayerIndex> l;
    AlignedBytes shared, prover;
    // The elements the first point of each layer draws besides alpha.
    size_t weights(size_t ly) const {
      return l[ly].nassert + (ly == 0 ? l[0].nout : 0);
    }
  };

  // The grain of a lane or a chunk (products are cheap in characteristic
  // two), the most lanes and first-column chunks of a pass, and the most
  // terms of one entry, so that a heavy Morton block still splits.
  static constexpr size_t kLaneTerms =
      Field::kCharacteristicTwo ? 4096 : 1024;
  static constexpr size_t kLanes = 64;
  static constexpr size_t kFirstChunks = 16;
  static constexpr size_t kEntryTerms = 4096;
  // A layer of N wires has columns of 2^shift wires: at most about 2^8
  // columns, and at least 2^6 wires to a column.
  static constexpr unsigned kColumnBits = 8, kMinShift = 6;

  // The index of C, built from its Quads (the compile's), in its stored
  // form, with the passes into h[1].
  static std::unique_ptr<Index> index(const Circuit<Field> &c,
                                      const Field &F) {
    check(c.logc == 0 && c.nc == 1, "single-hand sumcheck: one copy");
    std::vector<LayerDraft> d(c.nl);
    for (size_t ly = 0; ly < c.nl; ++ly) d[ly] = layer_index(c, ly, F);
    auto ix = view(c, pack_shared(d), pack_prover(d));
    check(ix != nullptr, "single-hand sumcheck: the index's stored form");
    return ix;
  }

  // The index of C in its stored form (SHARED and PROVER, the latter empty
  // for a verifier's index), its arrays read in place; null when the
  // blocks' sizes or counts do not fit C or the arrays do not form
  // schedules over the entries. The entries' decoder states are trusted
  // (the runtime file is, runtime_file.h).
  static std::unique_ptr<Index> view(const Circuit<Field> &c,
                                     AlignedBytes shared,
                                     AlignedBytes prover) {
    static_assert(std::endian::native == std::endian::little,
                  "the stored index's integers are little-endian");
    if (c.logc != 0 || c.nc != 1) return nullptr;
    auto ix = std::make_unique<Index>();
    ix->shared = std::move(shared);
    ix->prover = std::move(prover);
    const size_t nl = c.nl;
    Reader rs(ix->shared), rp(ix->prover);
    if (!rs.header(nl, kSharedFields)) return nullptr;
    const bool with_prover = !ix->prover.empty();
    if (with_prover && !rp.header(nl, kProverFields)) return nullptr;
    ix->l.resize(nl);
    for (size_t ly = 0; ly < nl; ++ly) {
      LayerIndex &li = ix->l[ly];
      const Layer<Field> &layer = c.l[ly];
      if (layer.quad == nullptr) return nullptr;
      const Quad<Field> &quad = *layer.quad;
      li.nassert = rs.field(ly, 0);
      li.nout = rs.field(ly, 1);
      li.nw = rs.field(ly, 2);
      li.w0 = rs.field(ly, 3);
      const size_t nk = rs.field(ly, 4), ne = rs.field(ly, 5);
      if (li.nout != (ly == 0 ? size_t(c.nv) : size_t(c.l[ly - 1].nw)) ||
          li.nw != size_t(layer.nw) || li.w0 > li.nw ||
          nk != quad.constants().size() || ne == 0)
        return nullptr;
      if (!rs.array(li.kind, nk) || !rs.array(li.entries, ne) ||
          !rs.lanes(li.into_h0, ly, 6) ||
          !rs.array(li.h0_wires, rs.field(ly, 9)))
        return nullptr;
      // Only the last layer's h[0] wires are stored; they index the input
      // weights, so each is checked to be a wire, increasing.
      if (ly + 1 < nl && !li.h0_wires.empty()) return nullptr;
      for (size_t j = 0; j < li.h0_wires.size(); ++j)
        if (li.h0_wires[j] >= li.nw ||
            (j > 0 && li.h0_wires[j] <= li.h0_wires[j - 1]))
          return nullptr;
      if (with_prover && !rp.lanes(li.into_h1, ly, 0)) return nullptr;
      for (uint8_t k : li.kind)
        if (k > kScaled) return nullptr;
      if (li.entries[0].start != 0 ||
          li.entries.back().start != size_t(quad.size()) ||
          li.entries.back().nassert != li.nassert)
        return nullptr;
      for (size_t e = 1; e < ne; ++e)
        if (li.entries[e].start < li.entries[e - 1].start) return nullptr;
      if (!schedule(li.into_h0, li) ||
          (with_prover && !schedule(li.into_h1, li)))
        return nullptr;
    }
    if (!rs.done() || (with_prover && !rp.done())) return nullptr;
    return ix;
  }

  // --------------------------------------------------------------------
  // The challenges of one layer and the verifier's replay.
  // --------------------------------------------------------------------
  struct LayerChallenges {
    std::vector<Elt> z;
    Elt r, alpha;
  };

  // A weight vector: the layer weights a, a layer's hands.
  using Weights = parallel::Buffer<Elt>;

  // The working vectors of prove and replay: the assertion weights RHO,
  // the round challenges Z, and arrays of a layer's width at most.
  //   A     the prover's layer weights a; the replay's arrays in one block
  //         (ReplayBlock), when it computes the input weights.
  //   Q     the prover's bound hand, folded by the rounds into FOLD's first
  //         half and back; after the rounds, the monomial weights mm.
  //   FOLD  the prover's fold targets of Q (its first half) and of the
  //         wires (its second half); after the rounds the other hand qr,
  //         which the combination overwrites with the next layer's
  //         weights and then trades with A.
  //   WS2   the prover's second fold target of the wires (a quarter).
  //   MM    the prover's replay's layer 0 output weights, unused.
  // So the prover holds a, two arrays of a layer's width and a quarter.
  // A caller that keeps one from run to run (gordiehowe/compiler/
  // prover_scratch.h) writes pages the process already holds; each array
  // is sized and written before it is read, so a run reads nothing an
  // earlier run left.
  struct Work {
    std::vector<Elt> rho, z;
    Weights q, fold, ws2, mm, a;
  };

  // The first point of layer LY on TS: the previous layer's alpha (LY > 0;
  // into ALPHA), then the output weights (layer 0; into A) and the layer's
  // assertion weights (into RHO).
  template <class Hash>
  static void draw_weights(const Index &ix, size_t ly,
                           BasicTranscript<Hash> &ts, Elt *alpha, Weights &a,
                           std::vector<Elt> &rho, const Field &F) {
    if (ly == 0) size_to(a, ix.l[0].nout);
    draw_weights(ix, ly, ts, alpha, a.data(), rho, F);
  }
  // DRAW_WEIGHTS with layer 0's output weights into A[0, nout).
  template <class Hash>
  static void draw_weights(const Index &ix, size_t ly,
                           BasicTranscript<Hash> &ts, Elt *alpha, Elt *a,
                           std::vector<Elt> &rho, const Field &F) {
    ts.extend_point_budget_for(ix.weights(ly) + 1, F);
    if (ly > 0) *alpha = ts.elt(F);
    if (ly == 0)
      for (size_t i = 0; i < ix.l[0].nout; ++i) a[i] = ts.elt(F);
    rho.resize(ix.l[ly].nassert);
    for (auto &x : rho) x = ts.elt(F);
  }

  // Whether the last layer's passes run over its h[0] wires alone
  // (pass_h0_wires): when its terms are few against its wires, the
  // circuit's inputs (kSparseLast). Each term then forms the monomial
  // weight it reads and finds its output among the h[0] wires, so the
  // full-width monomial weights and other hand take no array (SLH-DSA's
  // last layer reads about 5,854 of 6.1 million inputs). A dense last layer
  // runs the full-width pass, whose per-term work is a load. The circuit
  // alone decides, so prover and verifier agree.
  // kSparseLast is a cost per term against a cost per wire, measured at
  // one thread in GF(2^128): the h[0]-wire pass takes 24 to 39 ns a term
  // (SLH-DSA, PQ mDL), the full-width pass 6.4 ns a wire (SLH-DSA SHA2 and
  // SHAKE), so the h[0]-wire pass gains from about 4 to 6 wires a term on,
  // and 8 leaves a margin. The applications' last layers have at most 1.4
  // wires a term (ML-DSA, Falcon, ECDSA and PQ mDL) or at least 414
  // (SLH-DSA).
  static constexpr size_t kSparseLast = 8;
  static bool sparse_last(const Circuit<Field> &c) {
    const auto &l = c.l[c.nl - 1];
    return size_t(l.quad->size()) * kSparseLast <= size_t(l.nw);
  }

  // The replay's arrays in one block: the monomial weights mm (a layer's
  // width) and two slots that the weights a and the other hand qr take in
  // turn. At layer ly, a (the layer's outputs) is in slot ly mod 2 and qr
  // (its wires) in the other; the combination writes the next weights over
  // qr, which then becomes a. A sparse last layer's qr holds its h[0] wires
  // only, and its monomial weights are formed where its pass reads them
  // (pass_h0_wires), so its wires, the circuit's inputs, take no array;
  // a dense last layer's take mm and its slot like an inner layer's. So
  // slot 0 holds layer 0's outputs and the odd layers' wires, slot 1 the
  // even layers' wires, and the three arrays take the widest such layer's
  // nw + the two slots' maxima: at least what a layer's pass holds at
  // once (its a, mm and qr) at the largest, and exactly that when the
  // widest layer's pass holds the most. Slot 0 comes first, then slot 1,
  // then mm.
  struct ReplayBlock {
    size_t slot[2] = {0, 0}, m = 0;
    size_t at[2] = {0, 0}, mm = 0, total = 0;
  };
  static ReplayBlock replay_block(const Circuit<Field> &c, const Index &ix) {
    ReplayBlock b;
    if (c.nl == 0) return b;
    b.slot[0] = ix.l[0].nout;
    for (size_t ly = 0; ly < c.nl; ++ly) {
      const bool sparse = ly + 1 == c.nl && sparse_last(c);
      const size_t nw =
          sparse ? ix.l[ly].h0_wires.size() : size_t(c.l[ly].nw);
      b.slot[(ly + 1) % 2] = std::max(b.slot[(ly + 1) % 2], nw);
      if (!sparse) b.m = std::max(b.m, nw);
    }
    b.at[0] = 0;
    b.at[1] = b.slot[0];
    b.mm = b.slot[0] + b.slot[1];
    b.total = b.mm + b.m;
    return b;
  }
  // A block of at least kHugeBlock bytes lies on whole 2 MiB pages with
  // the huge-page advice (parallel::allocate_large), so its first touch
  // faults a few huge pages in place of one 4 KiB page at a time; a
  // smaller one is plain storage.
  static constexpr size_t kHugeBlock = size_t(1) << 20;
  // W sized to N elements as the block's storage, its capacity a whole
  // huge page at least when N elements take kHugeBlock bytes or more.
  static size_t block_capacity(size_t n) {
    return n * sizeof(Elt) >= kHugeBlock
               ? std::max(n, (parallel::kHugePage + sizeof(Elt) - 1) /
                                 sizeof(Elt))
               : n;
  }
  static Elt *block_storage(Weights &w, size_t n) {
    if (w.capacity() < n) {
      Weights().swap(w);
      w.reserve(block_capacity(n));
    }
    w.resize(n);
    return w.data();
  }
  // The bytes of the replay's block of C (replay_block, block_storage).
  static size_t replay_bytes(const Circuit<Field> &c, const Index &ix) {
    return block_capacity(replay_block(c, ix).total) * sizeof(Elt);
  }

  // The verifier's transcript on the messages MSG (message_size(c) of
  // them): the challenges of every layer into CH and, when OUT is set, the
  // input weights into OUT (input_weights). The prover's replay of its own
  // proof leaves OUT null: its input weights are prove's, so no pass runs.
  // The layer weights and the passes' arrays are one block in WORK's A
  // (ReplayBlock). WORK: the working vectors, when the caller keeps them.
  template <class Hash>
  static void replay(const Circuit<Field> &c, const Index &ix, const Elt *msg,
                     BasicTranscript<Hash> &ts,
                     std::vector<LayerChallenges> &ch,
                     InputWeights<Field> *out, const Field &F,
                     Work *work = nullptr, IssuedRounds *cut = nullptr) {
    Work own;
    Work &wk = work != nullptr ? *work : own;
    // CUT (the verifier's, a 16-byte field with SHA-256 only): the rounds
    // replayed for an aggregate (replay_issued), whose obligations CUT
    // records or, when its segment is replayed, takes. Without a cut, or
    // when the cut replay fails, the ordinary replay runs with the
    // transcript marked exhausted, so no proof is accepted.
    if (cut) {
      if constexpr (std::is_same_v<Hash, SHA256> && Field::kBytes == 16) {
        if (out != nullptr &&
            replay_issued(c, ix, msg, ts, ch, *out, wk.a, F, *cut))
          return;
      }
      ts.absorb_exhausted(true);
    }
    ch.assign(c.nl, LayerChallenges{});
    std::vector<Elt> &rho = wk.rho;
    // With OUT the arrays are WK.A's block (ReplayBlock): A and QR point
    // into its slots and trade them at each combination. Without, only
    // layer 0's output weights are drawn, into MM.
    const ReplayBlock rb = replay_block(c, ix);
    Elt *a = nullptr, *qr = nullptr, *mm = nullptr;
    if (out != nullptr) {
      Elt *const base = block_storage(wk.a, rb.total);
      a = base + rb.at[0];
      qr = base + rb.at[1];
      mm = base + rb.mm;
      check(c.nl == 0 || ix.l[0].nout <= rb.slot[0],
            "single-hand sumcheck: layer 0's outputs fit their slot");
    } else {
      size_to(wk.mm, c.nl > 0 ? ix.l[0].nout : 0);
      a = wk.mm.data();
    }
    typename InputWeights<Field>::Tensor tables;
    size_t at = 0;
    for (size_t ly = 0; ly < c.nl; ++ly) {
      const size_t logw = c.l[ly].logw, nw = size_t(c.l[ly].nw);
      draw_weights(ix, ly, ts, ly > 0 ? &ch[ly - 1].alpha : nullptr, a, rho,
                   F);
      if (ly > 0 && out != nullptr) {
        combine(mm, qr, size_t(c.l[ly - 1].nw), ch[ly - 1].alpha, F);
        std::swap(a, qr);
      }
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
      if (out != nullptr) {
        tables = InputWeights<Field>::monomial_tables(lc.z, nw, F);
        layer_pass(c, ix, ly, rb, tables, a, rho.data(), mm, qr, F);
      }
    }
    if (c.nl > 0) {
      ch[c.nl - 1].alpha = ts.elt(F);
      if (out != nullptr)
        *out = input_weights(c, ix, std::move(tables), qr, ch[c.nl - 1].alpha,
                             F);
    }
  }

  // A replay's pass of layer LY into QR from its weights A and RHO, its
  // monomial weights those of the tables T: an inner layer's into MM
  // first, over its wires; the last layer's at its h[0] wires only
  // (pass_h0_wires).
  static void layer_pass(const Circuit<Field> &c, const Index &ix, size_t ly,
                         const ReplayBlock &rb,
                         const typename InputWeights<Field>::Tensor &t,
                         const Elt *a, const Elt *rho, Elt *mm, Elt *qr,
                         const Field &F) {
    const size_t split = InputWeights<Field>::split(c.l[ly].logw);
    if (ly + 1 == c.nl && sparse_last(c)) {
      check(ix.l[ly].h0_wires.size() <= rb.slot[(ly + 1) % 2],
            "single-hand sumcheck: the last layer's h[0] wires fit their slot");
      pass_h0_wires(*c.l[ly].quad, ix.l[ly], a, rho, t, split, qr, F);
      return;
    }
    const size_t nw = size_t(c.l[ly].nw);
    check(nw <= rb.slot[(ly + 1) % 2] && nw <= rb.m,
          "single-hand sumcheck: a layer's wires fit their slot");
    monomials(t, split, nw, mm, F);
    pass<0>(*c.l[ly].quad, ix.l[ly], a, rho, mm, qr, F);
    // A dense last layer's qr moves to its h[0] wires' positions among
    // themselves, as pass_h0_wires writes it (h0_wires ascend, so
    // h0_wires[j] >= j and the forward copy reads before it writes).
    if (ly + 1 == c.nl) {
      const auto &h0 = ix.l[ly].h0_wires;
      for (size_t j = 0; j < h0.size(); ++j) qr[j] = qr[h0[j]];
    }
  }

  // The input weights mm + alpha qr of C's last layer (InputWeights): T,
  // its monomial tables, and alpha qr at its h[0] wires (Index), where
  // alone qr may be nonzero, QR holding qr there in their order
  // (pass_h0_wires).
  static InputWeights<Field> input_weights(const Circuit<Field> &c,
                                           const Index &ix,
                                           typename InputWeights<Field>::Tensor t,
                                           const Elt *qr, const Elt &alpha,
                                           const Field &F) {
    const size_t ly = c.nl - 1;
    InputWeights<Field> w(size_t(c.l[ly].nw),
                          InputWeights<Field>::split(c.l[ly].logw));
    w.add_tensor(std::move(t));
    const auto &h0 = ix.l[ly].h0_wires;
    std::vector<uint32_t> at(h0.begin(), h0.end());
    std::vector<Elt> v(qr, qr + at.size());
    scale_batch(F, v.data(), alpha, v.size());
    w.set_sparse(std::move(at), std::move(v));
    return w;
  }

  // --------------------------------------------------------------------
  // The prover.
  // --------------------------------------------------------------------
  // Proves C on the wires IN (IN[ly] the inputs of layer ly, which the
  // rounds only read) with the pads PADS (pad_size(c), in layout order):
  // the masked messages into MSG and the input weights into OUT
  // (input_weights).
  // INPUT, when given, is the last layer's input in place of IN's (which
  // is then null: ProverLayers::eval_circuit on a kept input).
  // REQUIRE_SATISFIED checks each layer's claim against its terminal
  // values; a test clears it to prove an unsatisfied circuit. WORK: the
  // working vectors, when the caller keeps them.
  template <class Hash>
  static void prove(const Circuit<Field> &c, const Index &ix,
                    const std::vector<std::unique_ptr<Dense<Field>>> &in,
                    const Elt *pads, std::vector<Elt> &msg,
                    InputWeights<Field> &out, BasicTranscript<Hash> &ts,
                    const Field &F, bool require_satisfied = true,
                    const Dense<Field> *input = nullptr,
                    Work *work = nullptr) {
    msg.clear();
    msg.reserve(message_size(c));
    Work own;
    Work &wk = work != nullptr ? *work : own;
    std::vector<Elt> &rho = wk.rho, &z = wk.z;
    // The layer weights live in A; the monomial weights in Q's storage and
    // the other hand in FOLD's (Work).
    Weights &a = wk.a, &q = wk.q, &fold = wk.fold, &ws2 = wk.ws2, &mm = q;
    Elt alpha = F.zero();
    // The previous layer's terminal values; the claim <a, V> is zero on
    // the circuit's outputs.
    Elt A = F.zero(), B = F.zero();
    for (size_t ly = 0; ly < c.nl; ++ly) {
      const size_t logw = c.l[ly].logw, nw = size_t(c.l[ly].nw);
      draw_weights(ix, ly, ts, &alpha, a, rho, F);
      if (ly > 0) combine(a, mm.data(), fold, size_t(c.l[ly - 1].nw), alpha, F);
      Elt claim = ly > 0 ? F.addf(A, F.mulf(alpha, B)) : F.zero();
      const Dense<Field> *layer =
          input != nullptr && ly + 1 == c.nl ? input : in.at(ly).get();
      check(layer != nullptr && layer->v_.size() >= nw,
            "single-hand sumcheck: layer wires");
      const Elt *const w = layer->v_.data();
      bound_hand(c, ix, ly, a, rho, w, q, F);
      // The rounds. Q folds from its storage into FOLD's first half, and
      // back; the wires fold out of their layer into FOLD's second half
      // and WS2 (a quarter), so the layer is only read. FOLD's two halves
      // hold the NW entries of the other hand after the rounds.
      const size_t half = (nw + 1) / 2;
      size_to(fold, 2 * half);
      if (logw > 0) size_to(ws2, (nw + 3) / 4);
      Elt *const qs = fold.data(), *const ws = fold.data() + half;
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
        Elt *const qn = j % 2 == 0 ? qs : q.data();
        Elt *const wn = j % 2 == 0 ? ws : ws2.data();
        fold_into(qc, qn, m, z[j], F);
        fold_into(wc, wn, m, z[j], F);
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
      // A sparse last layer's other hand, at its h[0] wires only, below.
      if (ly + 1 < c.nl || !sparse_last(c))
        other_hand(c, ix, ly, a, rho, z, mm, fold.data(), F);
      pads += SingleHand::pads(logw);
    }
    if (c.nl > 0) {
      alpha = ts.elt(F);
      const size_t ly = c.nl - 1;
      auto t = InputWeights<Field>::monomial_tables(z, size_t(c.l[ly].nw), F);
      const auto &h0 = ix.l[ly].h0_wires;
      std::vector<Elt> at_h0(h0.size());
      if (sparse_last(c)) {
        pass_h0_wires(*c.l[ly].quad, ix.l[ly], a.data(), rho.data(), t,
                      InputWeights<Field>::split(z.size()), at_h0.data(), F);
      } else {
        for (size_t j = 0; j < h0.size(); ++j) at_h0[j] = fold[h0[j]];
      }
      out = input_weights(c, ix, std::move(t), at_h0.data(), alpha, F);
    }
  }

  // The monomial weights mm[i] = prod_j z_j^(bit_j(i)) for i < N, as the
  // products lo[i mod 2^s] hi[i div 2^s] of the monomial tables of the low
  // s = floor(|z| / 2) challenges and of the others (InputWeights::
  // monomial_tables), in chunks under a runner (a doubling of the whole
  // table would run its short early steps on one thread and wait for each
  // step's chunks before the next). Where the field batches, the N
  // products are runs of LO, each scaled by one entry of HI in one batch,
  // and every other field multiplies entry by entry (measured: staging
  // costs GF(2^128) time). Field products are exact, so the entries are
  // the doubling's.
  static void monomials(const std::vector<Elt> &z, size_t n, Weights &mm,
                        const Field &F) {
    size_to(mm, n);
    if (n == 0) return;
    monomials(InputWeights<Field>::monomial_tables(z, n, F),
              InputWeights<Field>::split(z.size()), n, mm.data(), F);
  }
  // MONOMIALS into OUT[0, n) from the tables T of S low bits.
  static void monomials(const typename InputWeights<Field>::Tensor &t,
                        size_t s, size_t n, Elt *out, const Field &F) {
    if (n == 0) return;
    const size_t mask = (size_t(1) << s) - 1;
    const std::vector<Elt> &lo = t.lo, &hi = t.hi;
    const size_t grain = std::max<size_t>(
        kRoundGrain, parallel::grain_for(n, parallel::kChunks));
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
                            InputWeights<Field> &out, Weights &block,
                            const Field &f, IssuedRounds &cut) {
    using Point = IssuedRounds::Point;
    const bool replay = cut.segment.replay;
    if (!c.nl || (!replay && (!cut.points.empty() || !cut.payload.empty())))
      return false;
    // The arrays are BLOCK, as in replay.
    const ReplayBlock rb = replay_block(c, ix);
    Elt *const base = block_storage(block, rb.total);
    Elt *a = base + rb.at[0], *qr = base + rb.at[1], *const mm = base + rb.mm;
    check(ix.l[0].nout <= rb.slot[0],
          "single-hand sumcheck: layer 0's outputs fit their slot");
    std::vector<Elt> rho;
    typename InputWeights<Field>::Tensor tables;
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
        combine(mm, qr, size_t(c.l[ly - 1].nw), ch[ly - 1].alpha, f);
        std::swap(a, qr);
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
      tables = InputWeights<Field>::monomial_tables(
          lc.z, size_t(c.l[ly].nw), f);
      layer_pass(c, ix, ly, rb, tables, a, rho.data(), mm, qr, f);
    }
    ch.back().alpha = branch.elt(f);
    out = input_weights(c, ix, std::move(tables), qr, ch.back().alpha, f);
    return which == cut.points.size() && !branch.exhausted() &&
           ts.pending_segment(cut.segment, cut.payload);
  }

  // A layer's index as the compile builds it, before it is packed into
  // the stored form (Index).
  struct LanesDraft {
    std::vector<uint32_t> order, shared, at, lo;
  };
  struct LayerDraft {
    size_t nassert = 0, nout = 0, nw = 0, w0 = 0;
    std::vector<uint8_t> kind;
    std::vector<Entry> entries;
    LanesDraft into_h0, into_h1;
    std::vector<uint32_t> h0_wires;
  };

  // Lays out a block of the stored form (Index): with P null it only
  // counts the block's length (AT after the last array), with P it writes
  // the block there.
  struct Writer {
    uint8_t *p;
    size_t fields, at;
    Writer(uint8_t *q, size_t nl, size_t nf)
        : p(q), fields(nf), at(AlignedBytes::round_up(8 + 8 * nf * nl)) {
      put(0, nl);
    }
    void put(size_t off, uint64_t v) {
      if (p != nullptr) std::memcpy(p + off, &v, 8);
    }
    void field(size_t ly, size_t k, size_t v) {
      put(8 + 8 * (fields * ly + k), v);
    }
    template <class T>
    void array(const std::vector<T> &v) {
      if (p != nullptr && !v.empty())
        std::memcpy(p + at, v.data(), v.size() * sizeof(T));
      at += AlignedBytes::round_up(v.size() * sizeof(T));
    }
    void lanes(const LanesDraft &L, size_t ly, size_t k) {
      field(ly, k, L.order.size());
      field(ly, k + 1, L.shared.size());
      field(ly, k + 2, L.at.size());
      array(L.order);
      array(L.shared);
      array(L.at);
      array(L.lo);
    }
  };
  static void write_shared(Writer &w, const std::vector<LayerDraft> &d) {
    for (size_t ly = 0; ly < d.size(); ++ly) {
      const LayerDraft &x = d[ly];
      w.field(ly, 0, x.nassert);
      w.field(ly, 1, x.nout);
      w.field(ly, 2, x.nw);
      w.field(ly, 3, x.w0);
      w.field(ly, 4, x.kind.size());
      w.field(ly, 5, x.entries.size());
      w.field(ly, 9, x.h0_wires.size());
      w.array(x.kind);
      w.array(x.entries);
      w.lanes(x.into_h0, ly, 6);
      w.array(x.h0_wires);
    }
  }
  static void write_prover(Writer &w, const std::vector<LayerDraft> &d) {
    for (size_t ly = 0; ly < d.size(); ++ly) w.lanes(d[ly].into_h1, ly, 0);
  }
  template <void (*Write)(Writer &, const std::vector<LayerDraft> &)>
  static AlignedBytes pack(const std::vector<LayerDraft> &d, size_t nf) {
    Writer count(nullptr, d.size(), nf);
    Write(count, d);
    AlignedBytes b(count.at);
    Writer w(b.data(), d.size(), nf);
    Write(w, d);
    return b;
  }
  static AlignedBytes pack_shared(const std::vector<LayerDraft> &d) {
    return pack<write_shared>(d, kSharedFields);
  }
  static AlignedBytes pack_prover(const std::vector<LayerDraft> &d) {
    return pack<write_prover>(d, kProverFields);
  }

  // Reads a block of the stored form in place, each read refusing (false)
  // what does not fit the block.
  class Reader {
   public:
    explicit Reader(const AlignedBytes &b) : p_(b.data()), n_(b.size()) {}
    bool header(size_t nl, size_t fields) {
      fields_ = fields;
      if (n_ < 8 || word(0) != nl || nl > (n_ - 8) / (8 * fields))
        return false;
      at_ = AlignedBytes::round_up(8 + 8 * fields * nl);
      return at_ <= n_;
    }
    size_t field(size_t ly, size_t k) const {
      return size_t(word(8 + 8 * (fields_ * ly + k)));
    }
    template <class T>
    bool array(std::span<const T> &s, size_t n) {
      if (n > (n_ - at_) / sizeof(T)) return false;
      s = std::span<const T>(reinterpret_cast<const T *>(p_ + at_), n);
      at_ += AlignedBytes::round_up(n * sizeof(T));
      return at_ <= n_;
    }
    bool lanes(Lanes &L, size_t ly, size_t k) {
      const size_t na = field(ly, k + 2);
      return array(L.order, field(ly, k)) &&
             array(L.shared, field(ly, k + 1)) && array(L.at, na) &&
             array(L.lo, na);
    }
    bool done() const { return at_ == n_; }

   private:
    uint64_t word(size_t off) const {
      uint64_t v;
      std::memcpy(&v, p_ + off, 8);
      return v;
    }
    const uint8_t *p_;
    size_t n_, fields_ = 0, at_ = 0;
  };

  // Whether L is a schedule over the entries of LI (Lanes): every entry
  // once in ORDER's range, the chunks covering the first column's entries
  // and the lanes the rest, the outputs from the first column's width up.
  static bool schedule(const Lanes &L, const LayerIndex &li) {
    const size_t ne = li.entries.size() - 1;
    if (L.order.size() != ne || L.shared.size() < 2 || L.at.empty() ||
        L.shared[0] != 0 || L.shared.back() != L.at[0] ||
        L.at.back() != ne || L.lo[0] != li.w0 || L.lo.back() > li.nw ||
        (L.at.size() > 1 && L.lo.back() != li.nw))
      return false;
    for (uint32_t e : L.order)
      if (e >= ne) return false;
    for (size_t j = 1; j < L.shared.size(); ++j)
      if (L.shared[j] < L.shared[j - 1]) return false;
    for (size_t j = 1; j < L.at.size(); ++j)
      if (L.at[j] < L.at[j - 1] || L.lo[j] < L.lo[j - 1]) return false;
    return true;
  }

  // The index of layer LY of C (Index above), from one read of its Quad.
  static LayerDraft layer_index(const Circuit<Field> &c, size_t ly,
                                const Field &F) {
    const Layer<Field> &layer = c.l[ly];
    const Quad<Field> &quad = *layer.quad;
    LayerDraft li;
    li.nout = ly == 0 ? size_t(c.nv) : size_t(c.l[ly - 1].nw);
    li.nw = size_t(layer.nw);
    const size_t nw = li.nw, n = size_t(quad.size());
    check((nw >> layer.logw) == 0 || nw == (size_t(1) << layer.logw),
          "single-hand sumcheck: nw <= 2^logw");
    check(n < (size_t(1) << 32) && nw < (size_t(1) << 32) &&
              li.nout < (size_t(1) << 32),
          "single-hand sumcheck: 32-bit terms and wires");
    const auto &dt = quad.deltas();
    const auto &kv = quad.constants();
    li.kind.resize(kv.size());
    for (size_t i = 0; i < kv.size(); ++i)
      li.kind[i] = kv[i] == F.zero() ? kAssert
                   : kv[i] == F.one() ? kUnit
                                      : kScaled;
    unsigned bits = 0;
    while (bits < 32 && (size_t(1) << bits) < nw) ++bits;
    const unsigned shift = std::max(kMinShift, bits > kColumnBits
                                                   ? bits - kColumnBits
                                                   : 0u);
    li.w0 = std::min(size_t(1) << shift, nw);
    const size_t ncol = nw == 0 ? 0 : ((nw - 1) >> shift) + 1;
    // Per entry, the columns of its two hands and its terms; on the last
    // layer, the wires some term names as h[0].
    std::vector<uint32_t> col0, col1, len;
    const bool last = ly + 1 == c.nl;
    std::vector<bool> named(last ? nw : 0, false);
    uint32_t g = 0, h0 = 0, h1 = 0, nassert = 0, begin = 0;
    quad.with_indices([&](const auto *vc) {
    for (size_t i = 0; i < n; ++i) {
      const auto &d = dt[vc[i]];
      const uint32_t ng = g + uint32_t(d.dg), n0 = h0 + uint32_t(d.dh[0]),
                     n1 = h1 + uint32_t(d.dh[1]);
      check(size_t(ng) < li.nout && size_t(n0) < nw && size_t(n1) < nw &&
                d.vi < kv.size(),
            "single-hand sumcheck: a term's wires");
      const uint32_t c0 = n0 >> shift, c1 = n1 >> shift;
      if (i == 0 || c0 != col0.back() || c1 != col1.back() ||
          i - begin >= kEntryTerms) {
        if (i > 0) len.push_back(uint32_t(i) - begin);
        li.entries.push_back(Entry{uint32_t(i), g, h0, h1, nassert});
        col0.push_back(c0);
        col1.push_back(c1);
        begin = uint32_t(i);
      }
      g = ng;
      h0 = n0;
      h1 = n1;
      if (last) named[n0] = true;
      if (li.kind[d.vi] == kAssert) {
        check(nassert != UINT32_MAX, "single-hand sumcheck: assertions");
        ++nassert;
      }
    }
    });
    if (n > 0) len.push_back(uint32_t(n) - begin);
    li.entries.push_back(Entry{uint32_t(n), g, h0, h1, nassert});
    li.nassert = nassert;
    li.into_h0 = lanes(col0, len, ncol, shift, nw, li.w0);
    li.into_h1 = lanes(col1, len, ncol, shift, nw, li.w0);
    for (size_t w = 0; w < named.size(); ++w)
      if (named[w]) li.h0_wires.push_back(uint32_t(w));
    return li;
  }

  // The schedule (Lanes) of a pass whose entries write the columns COL, of
  // LEN terms each, over NCOL columns of 2^SHIFT of the NW outputs (the
  // first W0 wide): the entries sorted by column (a stable counting sort),
  // the first column cut into at most kFirstChunks chunks and the others into
  // at most about kLanes lanes, each of about equal terms.
  static LanesDraft lanes(const std::vector<uint32_t> &col,
                     const std::vector<uint32_t> &len, size_t ncol,
                     unsigned shift, size_t nw, size_t w0) {
    LanesDraft L;
    const size_t ne = col.size();
    std::vector<uint32_t> first(ncol + 1, 0);
    std::vector<size_t> terms(ncol, 0);
    size_t total = 0;
    for (size_t e = 0; e < ne; ++e) {
      ++first[col[e] + 1];
      terms[col[e]] += len[e];
      total += len[e];
    }
    for (size_t k = 0; k < ncol; ++k) first[k + 1] += first[k];
    L.order.resize(ne);
    {
      std::vector<uint32_t> at(first.begin(), first.end() - 1);
      for (size_t e = 0; e < ne; ++e) L.order[at[col[e]]++] = uint32_t(e);
    }
    const size_t target =
        std::max(kLaneTerms, (total + kLanes - 1) / kLanes);
    const uint32_t end0 = ncol > 0 ? first[1] : 0;
    const size_t chunk =
        ncol > 0 ? std::max(target, (terms[0] + kFirstChunks - 1) /
                                        kFirstChunks)
                 : target;
    L.shared.push_back(0);
    size_t acc = 0;
    for (uint32_t j = 0; j < end0; ++j) {
      acc += len[L.order[j]];
      if (acc >= chunk && j + 1 < end0) {
        L.shared.push_back(j + 1);
        acc = 0;
      }
    }
    L.shared.push_back(end0);
    L.at.push_back(end0);
    L.lo.push_back(w0);
    acc = 0;
    for (size_t k = 1; k < ncol; ++k) {
      acc += terms[k];
      if (acc >= target && k + 1 < ncol) {
        L.at.push_back(first[k + 1]);
        L.lo.push_back((k + 1) << shift);
        acc = 0;
      }
    }
    if (ncol > 1) {
      L.at.push_back(uint32_t(ne));
      L.lo.push_back(nw);
    }
    return L;
  }

 public:
  // --------------------------------------------------------------------
  // The kernels of the layers (sumcheck/single_hand_test.cc checks them
  // against their definitions).
  // --------------------------------------------------------------------
  // O[o] = sum of k_t X[the other hand] over the terms t of layer LY whose
  // hand h[H] is o, for o < nw, k_t the term's coefficient: the gate's
  // weight in A (times its constant) or its assertion weight in RHO. The
  // first column's chunks and the lanes run as one task each under a runner
  // (util/parallel.h). Each lane writes its outputs once, zeroes first;
  // the first chunk writes the first column and the others their own sums,
  // added to it after the tasks. Field sums are exact, so O does not
  // depend on the schedule. O holds the layer's NW wires.
  template <int H>
  static void pass(const Quad<Field> &quad, const LayerIndex &li,
                   const Elt *a, const Elt *rho, const Elt *x, Elt *o,
                   const Field &F) {
    const EveryWire in{x};
    quad.with_indices([&](const auto *vc) {
      pass<H>(quad, vc, li, a, rho, in, o, F);
    });
  }
  // The last layer's pass into h[0] over its h[0] wires only: O[j] is
  // PASS's O at the j-th wire of li.h0_wires (the only outputs a term
  // names), and X, read at the wires the terms name as h[1], is the
  // monomial weights of the tables T (S low bits), each formed where it is
  // read. Neither array is as wide as the layer: the wires, the last
  // layer's the circuit's inputs, may be many more than its terms read.
  static void pass_h0_wires(const Quad<Field> &quad, const LayerIndex &li,
                            const Elt *a, const Elt *rho,
                            const typename InputWeights<Field>::Tensor &t,
                            size_t s, Elt *o, const Field &F) {
    const Monomials in{t.lo.data(), t.hi.data(), s, li.h0_wires, &F};
    quad.with_indices([&](const auto *vc) {
      pass<0>(quad, vc, li, a, rho, in, o, F);
    });
  }

 private:
  // A pass's reads of the other hand and its outputs' positions: the
  // other hand's array and every wire (EveryWire), or the monomial weights
  // formed from their tables and the h[0] wires' positions among them
  // (Monomials, pass_h0_wires).
  struct EveryWire {
    const Elt *x;
    Elt at(uint32_t i) const { return x[i]; }
    uint32_t out(uint32_t w) const { return w; }
    size_t below(size_t w) const { return w; }
  };
  struct Monomials {
    const Elt *lo, *hi;
    size_t s;
    std::span<const uint32_t> wires;
    const Field *F;
    Elt at(uint32_t i) const {
      return F->mulf(lo[i & ((size_t(1) << s) - 1)], hi[i >> s]);
    }
    uint32_t out(uint32_t w) const { return uint32_t(below(w)); }
    size_t below(size_t w) const {
      return size_t(std::lower_bound(wires.begin(), wires.end(), w) -
                    wires.begin());
    }
  };

 public:
  // PASS on the term indices VC (16- or 32-bit, Quad::with_indices), its
  // reads and outputs through IN (EveryWire or Monomials).
  template <int H, class I, class In>
  static void pass(const Quad<Field> &quad, const I *vc, const LayerIndex &li,
                   const Elt *a, const Elt *rho, const In &x, Elt *o,
                   const Field &F) {
    const Lanes &L = H == 0 ? li.into_h0 : li.into_h1;
    check(!L.shared.empty(),
          "single-hand sumcheck: a verifier's index has no pass into h[1]");
    const size_t w0 = x.below(li.w0);
    const size_t nchunk = L.shared.size() - 1, nlane = L.at.size() - 1;
    std::vector<Elt> own((nchunk - 1) * w0);
    const typename Quad<Field>::delta_corner *const dt = quad.deltas().data();
    const Elt *const kv = quad.constants().data();
    const uint8_t *const kind = li.kind.data();
    const Entry *const en = li.entries.data();
    const uint32_t *const order = L.order.data();
    // RUN takes these pointers by value and DST as restrict (O overlaps
    // none of A, RHO and X), so that its stores to DST do not make the
    // compiler reload them per term.
    // Adds the terms of ORDER[from, to) into DST (indexed by output), each
    // term's product k_t X[the other hand] added to DST[h[H]]. Where the
    // field batches, the products go in stages of kBatchStage terms, one
    // batch per stage (algebra/mul_batch.h), each then added to its
    // output; a stage spans entries, and terms of one output need not be
    // consecutive, since every product is added to DST itself. Every other
    // field multiplies term by term.
    const auto run = [dt, kv, kind, en, order, vc, a, rho, &x, &F](
                         uint32_t from, uint32_t to, Elt *__restrict dst) {
      [[maybe_unused]] constexpr size_t kS =
          kMulBatch<Field> > 1 ? kBatchStage<Field> : 1;
      [[maybe_unused]] Elt k[kS], v[kS];
      [[maybe_unused]] uint32_t at[kS];
      [[maybe_unused]] size_t ns = 0;
      for (uint32_t j = from; j < to; ++j) {
        const Entry &e = en[order[j]];
        const uint32_t stop = en[order[j] + 1].start;
        uint32_t g = e.g, h0 = e.h0, h1 = e.h1, na = e.nassert;
        for (uint32_t i = e.start; i < stop; ++i) {
          const auto &d = dt[vc[i]];
          g += uint32_t(d.dg);
          h0 += uint32_t(d.dh[0]);
          h1 += uint32_t(d.dh[1]);
          const uint8_t kd = kind[d.vi];
          const Elt c = kd == kAssert ? rho[na++]
                        : kd == kUnit ? a[g]
                                      : F.mulf(a[g], kv[d.vi]);
          const uint32_t out = H == 0 ? h0 : h1, in = H == 0 ? h1 : h0;
          if constexpr (kMulBatch<Field> > 1) {
            k[ns] = c;
            v[ns] = x.at(in);
            at[ns] = x.out(out);
            if (++ns == kS) {
              mul_batch(F, k, v, ns);
              for (size_t t = 0; t < ns; ++t) F.add(dst[at[t]], k[t]);
              ns = 0;
            }
          } else {
            F.add(dst[x.out(out)], F.mulf(c, x.at(in)));
          }
        }
      }
      if constexpr (kMulBatch<Field> > 1) {
        if (ns > 0) mul_batch(F, k, v, ns);
        for (size_t t = 0; t < ns; ++t) F.add(dst[at[t]], k[t]);
      }
    };
    parallel::for_each(nchunk + nlane, 1, [&](size_t t) {
      const Elt zero = F.zero();
      if (t < nchunk) {
        Elt *const dst = t == 0 ? o : own.data() + (t - 1) * w0;
        for (size_t i = 0; i < w0; ++i) dst[i] = zero;
        run(L.shared[t], L.shared[t + 1], dst);
        return;
      }
      const size_t j = t - nchunk;
      for (size_t i = x.below(L.lo[j]); i < x.below(L.lo[j + 1]); ++i)
        o[i] = zero;
      run(L.at[j], L.at[j + 1], o);
    });
    for (size_t t = 1; t < nchunk; ++t)
      for (size_t i = 0; i < w0; ++i) F.add(o[i], own[(t - 1) * w0 + i]);
  }

  // q[l] = sum_{t : l_t = l} k_t W[r_t].
  static void bound_hand(const Circuit<Field> &c, const Index &ix, size_t ly,
                         const Weights &a, const std::vector<Elt> &rho,
                         const Elt *w, Weights &q, const Field &F) {
    size_to(q, size_t(c.l[ly].nw));
    pass<1>(*c.l[ly].quad, ix.l[ly], a.data(), rho.data(), w, q.data(), F);
  }

  // MM, the monomial weights of the layer's round challenges Z, and
  // qr[r] = sum_{t : r_t = r} k_t mm[l_t] into QR (the layer's NW wires).
  static void other_hand(const Circuit<Field> &c, const Index &ix, size_t ly,
                         const Weights &a, const std::vector<Elt> &rho,
                         const std::vector<Elt> &z, Weights &mm, Elt *qr,
                         const Field &F) {
    monomials(z, size_t(c.l[ly].nw), mm, F);
    pass<0>(*c.l[ly].quad, ix.l[ly], a.data(), rho.data(), mm.data(), qr, F);
  }
  // The next layer's weights a = mm + alpha qr over the N entries of QR
  // (at least N), in place; then A takes QR's storage and QR A's, so no
  // array is allocated. Where the field batches, in stages of kBatchStage
  // entries, qr's entries scaled by alpha in one batch (algebra/
  // mul_batch.h), then mm added; every other field entry by entry
  // (measured: staging costs GF(2^128) time).
  static void combine(Weights &a, const Elt *mm, Weights &qr, size_t n,
                      const Elt &alpha, const Field &F) {
    check(qr.size() >= n, "single-hand sumcheck: the other hand");
    combine(mm, qr.data(), n, alpha, F);
    qr.resize(n);
    a.swap(qr);
  }
  // O[i] = mm[i] + alpha O[i] for i < N, in place: COMBINE's arithmetic.
  static void combine(const Elt *mm, Elt *o, size_t n, const Elt &alpha,
                      const Field &F) {
    parallel::for_chunks(
        n, parallel::grain_for(n, parallel::kChunks), [&](size_t b, size_t e) {
          if constexpr (kMulBatch<Field> > 1) {
            constexpr size_t kS = kBatchStage<Field>;
            for (size_t i = b; i < e;) {
              const size_t k = std::min(kS, e - i);
              scale_batch(F, o + i, alpha, k);
              for (size_t j = i; j < i + k; ++j) F.add(o[j], mm[j]);
              i += k;
            }
          } else {
            for (size_t i = b; i < e; ++i)
              o[i] = F.addf(mm[i], F.mulf(alpha, o[i]));
          }
        });
  }

  // V sized N: storage it holds is kept (a smaller size keeps its
  // capacity); storage too small is dropped first, so a larger size copies
  // no stale entries.
  static void size_to(Weights &v, size_t n) {
    if (v.capacity() < n) v.clear();
    v.resize(n);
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
  static void fold_into(const Elt *src, Elt *dst, size_t m, const Elt &z,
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
