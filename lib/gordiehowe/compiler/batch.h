// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the batched-relation constraint kind.
//
// A batched relation says: for every instance t, Q(L_1(W, t), ...,
// L_K(W, t)) = 0, where Q is a polynomial of bounded degree and each
// operand L_j is an affine view of phase-0 tables W. A domain proves its
// batched relations as reductions inside its proof: masked messages in the
// pad-dependency order, then rows of the domain's opening.
//
// One protocol driver proves every batch: BatchKernel runs the masked
// univariate-skip zerocheck of field_skip.h (MaskedFieldSkip: the skip
// domain, masked messages in pad order, the rounds, the terminal check),
// and ends at one linear row on the table words, which the domain's packing
// tree opens. A realization (BatchOperands) supplies what depends on the
// operand type:
//   - BitOperands<F, R, W>: characteristic 2, operands the bits of GF(2^W)
//     table words, read through a BitOperandMap (keccak.h, sha256.h). Its
//     first round is the bit-sliced kernel of sumcheck/boolean_skip.h, 64
//     rows per word operation and 16 per register shuffle; its row's part
//     on the table words is the W Frobenius trace forms of the map's
//     adjoint, a claim on the words' bits that joins the bit node's stage
//     (tree_zk.h).
//   - FieldOperands<F>: operands field elements of one subfield, in any
//     characteristic, read through FieldOperandMaps; several relations of
//     the same instances may be merged as sum_i gamma^i Q_i. Its first
//     round is evaluated generically in F, and its row's part on the table
//     words is one form, opened from the subfield's node.
//   - MergedOperands<F>: several single-relation realizations of the same
//     instances (bit parts, say) merged as sum_i gamma^i Q_i. Its first
//     round runs each part's kernel and sums the skip values with gamma's
//     powers; its row's part on the table words is the parts' forms side
//     by side.
// A merged batch draws gamma with the zerocheck's first challenges.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_BATCH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_BATCH_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <memory>
#include <string>
#include <string_view>
#include <type_traits>
#include <typeinfo>
#include <utility>
#include <vector>

#include "arrays/eqs.h"
#include "gordiehowe/core.h"
#include "gordiehowe/ct.h"
#include "gordiehowe/compiler/bit_phase.h"
#include "gordiehowe/compiler/counting_field.h"
#include "gordiehowe/compiler/field_skip.h"
#include "gordiehowe/compiler/packing.h"
#include "gordiehowe/compiler/state_io.h"
#include "gordiehowe/compiler/test_switches.h"
#include "ligero/ligero_param.h"
#include "sumcheck/boolean_skip.h"
#include "zk/zk_packed.h"

namespace proofs::gordiehowe::compiler {

// ------------------------------------------------------- realization --

// The public values a batch's operands read, by the batch's space index
// (null for a space that is not public): both parties know them when they
// prove and verify, so they enter the operands' constant parts.
template <class F>
struct BatchPublics {
  std::vector<const std::vector<typename F::Elt> *> values;
};

// A batch's table words as the prover reads them, in place: segments in
// order, each N words, either at SRC (a node's values, or a committed
// cell's in the circuit inputs) or, SRC null, the groups of W bits from
// BITS on, one word each (bit j the coefficient of basis element j; the
// packed run, CompiledDomain::batch_words). The view owns no word: its
// segments point into the domain prover's circuit inputs (W_) and the
// proof's values (V), which the caller keeps for the batch's reduction,
// or into the vector a view of(f, v) reads.
template <class F>
class TableWords {
 public:
  using Elt = typename F::Elt;
  struct Segment {
    const Elt *src;
    const Elt *bits;
    size_t n;
  };
  TableWords(const F &f, unsigned w, std::vector<Segment> segments)
      : f_(&f), w_(w), seg_(std::move(segments)) {
    for (const auto &s : seg_) at_.push_back(at_.back() + s.n);
  }
  static TableWords of(const F &f, const std::vector<Elt> &v) {
    return TableWords(f, 0, {{v.data(), nullptr, v.size()}});
  }
  size_t size() const { return at_.back(); }
  // FN(q, word q) for q in [Q0, Q1), in order.
  template <class Fn>
  void each(size_t q0, size_t q1, Fn fn) const {
    if (q0 >= q1) return;
    size_t k =
        size_t(std::upper_bound(at_.begin(), at_.end(), q0) - at_.begin()) - 1;
    for (size_t q = q0; q < q1; ++k) {
      const Segment &s = seg_[k];
      const size_t e = std::min(q1, at_[k + 1]);
      if (s.src != nullptr) {
        for (; q < e; ++q) fn(q, s.src[q - at_[k]]);
        continue;
      }
      if constexpr (F::kCharacteristicTwo) {
        const F &f = *f_;
        const auto &sub = SubfieldInfo<F>::get(f, w_);
        for (; q < e; ++q) {
          const Elt *b = s.bits + (q - at_[k]) * w_;
          uint64_t u = 0;
          for (size_t j = 0; j < w_; ++j)
            u |= uint64_t(ct::bit_of(f, b[j])) << j;
          fn(q, w_ == 16 && F::kSubFieldBits == 16 ? f.of_scalar(u)
                                                     : sub.word(f, u));
        }
      } else {
        check(false, "table words: packed groups in odd characteristic");
      }
    }
  }
  std::vector<Elt> vector() const {
    std::vector<Elt> out(size());
    each(0, size(), [&](size_t q, const Elt &x) { out[q] = x; });
    return out;
  }
  // Words [AT, AT + N) as a view.
  TableWords slice(size_t at, size_t n) const {
    std::vector<Segment> out;
    for (size_t k = 0; k < seg_.size(); ++k) {
      const size_t b = std::max(at, at_[k]), e = std::min(at + n, at_[k + 1]);
      if (b >= e) continue;
      const Segment &s = seg_[k];
      out.push_back({s.src != nullptr ? s.src + (b - at_[k]) : nullptr,
                     s.bits != nullptr ? s.bits + (b - at_[k]) * w_ : nullptr,
                     e - b});
    }
    return TableWords(*f_, w_, std::move(out));
  }

 private:
  const F *f_;
  unsigned w_;
  std::vector<Segment> seg_;
  std::vector<size_t> at_{0};
};

// The first round a batch's skip runs: field operands, the bit-sliced chi
// kernel (x y + z), or the bit-sliced kernel of any relation.
enum class SkipKind : uint8_t { kField, kBitChi, kBitRuntime };

// A verifier's arrays of one batch's reduction, in elements: FORMS, what
// BatchOperands::forms (or, with the bit phase, word_weights) returns,
// kept for the opening; SCRATCH, what building them holds besides.
struct BatchVerifyElts {
  size_t forms = 0, scratch = 0;
};

// What a batch's operand type decides: the tables it reads, the relation
// the driver proves, the prover's first round, and the terminal row's part
// on the table words.
template <class F>
class BatchOperands {
 public:
  using Elt = typename F::Elt;
  using Skip = MaskedFieldSkip<F>;
  virtual ~BatchOperands() = default;
  // Table words the relation reads (its tables, concatenated), and their
  // subfield's degree over the prime field.
  virtual size_t words() const = 0;
  virtual size_t word_degree() const = 0;
  // Whether the operands are the bits of the table words (the claim joins
  // the bit node's stage).
  virtual bool bit_operands() const = 0;
  // The zerocheck's instances.
  virtual size_t instances() const = 0;
  // The relations merged as sum_i gamma^i Q_i (one for most).
  virtual size_t relations() const { return 1; }
  // sum_i gamma^i Q_i over the concatenated operands.
  virtual FieldRelation<F> relation(const Elt &gamma) const = 0;
  virtual void describe(std::vector<uint8_t> &out, unsigned width) const = 0;
  // The operands as a runtime file holds them (state_io.h's tagged
  // objects): their kind's tag and bytes, which load_operands reads back.
  virtual void save(std::vector<uint8_t> &out) const {
    fail("batched operands of parts " + std::to_string(parts().size()) +
         ": a runtime file cannot hold operands of their kind");
  }
  virtual std::string report(const Skip &sk, size_t pads,
                             size_t message_elts) const = 0;
  // The plan export's instances (bit operands: the 64-bit lanes), the
  // merged relations' names, and the instances of each call sharing the
  // relation (empty for one call).
  virtual size_t shape_instances() const { return instances(); }
  virtual std::vector<std::string> parts() const = 0;
  virtual std::vector<size_t> call_instances() const { return {}; }
  // The public nodes the operands read, by space index (SIZE_MAX for a
  // space that is not public); empty when they read none.
  virtual std::vector<size_t> public_nodes() const { return {}; }
  // The prover's first round over the table words. Its tables, lanes and
  // rows are SCRATCH's when given (prover_scratch.h): the operands it
  // returns read them, so SCRATCH outlives the operands. Its host-word
  // tables stay in SCRATCH for the bit phase (bit_phase_tables).
  virtual std::unique_ptr<SkipOperands<F>> first_round(
      const Skip &sk, const TableWords<F> &words,
      const BatchPublics<F> &pub, BatchScratch<F> *scratch) const = 0;
  // The terminal operand claims, combined by ctx.u: constant + the forms'
  // part on the table words (one form, or the W Frobenius trace forms of a
  // claim on their bits).
  virtual BitForms<F> forms(const Skip &sk, const typename Skip::Context &ctx,
                            const BatchPublics<F> &pub) const = 0;
  // The verifier's arrays of its reduction at skip SK (BatchVerifyElts).
  // Bit operands: the word_degree() Frobenius forms of every word, or one
  // weight per word, and nothing besides.
  virtual BatchVerifyElts verify_elts(const Skip &sk, bool bit_phase) const {
    return {bit_phase ? words() : word_degree() * words(), 0};
  }
  // The byte-lane work of one proof at skip WIDTH (bit operands; op_counts.h),
  // which no field operation counts.
  virtual OpCounts lane_work(unsigned width) const { return {}; }
  // The first round's kernel, and the operand map's work in one proof: its
  // operands from zero table words and its forms (op_counts.h; over
  // CountingField the field operations are counted).
  virtual SkipKind skip_kind() const { return SkipKind::kField; }
  virtual void map_work(unsigned width) const {}

  // The bit phase (bit_phase.h): bit operands on 16-bit table words whose
  // claim coefficients the realization reads per weight class.
  virtual bool bit_phase_supported() const { return false; }
  // Builds what the prover's tables read (a prover's load; a verifier
  // reads none of it).
  virtual void prepare_bit_phase() const {}
  // alpha_q = sum_b EQ[b] W_q[b] per table word (a, one form) and the
  // terminal claims' constant: the adjoint with one weight per word.
  virtual BitForms<F> word_weights(const Skip &sk,
                                   const typename Skip::Context &ctx,
                                   const BatchPublics<F> &pub,
                                   const std::vector<Elt> &eq) const {
    check(false, "the bit phase on operands without it");
    return {};
  }
  // The prover's weight classes over the table words: SIGMA and G, 16 per
  // class (BitViewMap::bit_phase_tables), from the host-word tables the
  // first round left in SCRATCH.
  virtual void bit_phase_tables(const Skip &sk,
                                const typename Skip::Context &ctx,
                                BatchScratch<F> &scratch,
                                std::vector<Elt> &sigma,
                                std::vector<Elt> &g) const {
    check(false, "the bit phase on operands without it");
  }
  // The trace-dual basis of the table words' bits (BitForms' contraction).
  virtual std::vector<Elt> bit_dual() const { return {}; }
};

// Batched operands a runtime file holds (BatchOperands::save).
template <class F>
std::shared_ptr<const BatchOperands<F>> load_operands(const F &f,
                                                      ByteReader &in) {
  return load_state_tagged<BatchOperands<F>, F>(f, in);
}

// ------------------------------------------------------------- kernel --


// One batched relation, proved by the masked skip. Indices into the
// committed witness are Ligero witness coordinates (circuit input minus
// the public inputs). HASH is the domain's protocol hash. Messages, in
// transcript order: the skip values, D per sumcheck round, the K terminal
// values. Rows: the terminal check and the opening row.
template <class F, class Hash>
class BatchKernel {
 public:
  using Elt = typename F::Elt;
  using Transcript = BasicTranscript<Hash>;
  using Llc = LigeroLinearConstraint<F>;
  using Skip = MaskedFieldSkip<F>;

  // The rows the reduction adds to the domain's opening: sparse terms A, B
  // (row indices from 0), and the opening row's part on the table words,
  // FORMS (row FORM_ROW).
  //   BIT_CLAIM false: one form, the row's coefficients on the table words.
  //   BIT_CLAIM true: the row is a claim on the bits of the table words,
  //     its bit part sum_k Frob^k(<a_k, W>) with a_k FORMS's form k: it
  //     joins the bit node's stage (tree_zk.h), whose measurement opens it
  //     with the stage's other claims. With the bit phase the claim is
  //     PRODUCT (bit_phase.h) in place of FORMS.
  struct Rows {
    std::vector<Llc> a;
    std::vector<Elt> b;
    size_t form_row = 0;
    std::shared_ptr<const BitForms<F>> forms;
    std::shared_ptr<const ProductClaim<F>> product;
    bool bit_claim = false;
  };
  // The relation's shape (the plan export): K operands, degree D, the
  // instances, the skip width, the sumcheck rounds, and the relations
  // merged as sum_i gamma^i Q_i (their names; one for a single relation).
  struct Shape {
    size_t arity = 0, degree = 0, instances = 0, width = 0, rounds = 0;
    std::vector<std::string> parts;
    // The instances of each call sharing the relation (its tables in
    // order); empty for one call.
    std::vector<size_t> call_instances = {};
  };
  // A test's cheating prover (reduce; empty for an honest one). MESSAGES
  // changes the prover's messages before they are absorbed. SWAP_ROUND >= 0
  // masks the bit phase's round SWAP_ROUND's two messages with each other's
  // pads (the committed pads unchanged), which the verifier must reject.
  struct Tamper {
    std::function<void(std::vector<Elt> &)> messages;
    int swap_round = -1;
  };

  // BIT_PHASE: the bit phase (bit_phase.h) after the zerocheck, for bit
  // operands that support it (16-bit table words); others ignore it.
  // LINEAR_TERMINAL: the zerocheck's linear terminal (field_skip.h), run
  // for a relation of degree 2 or more.
  BatchKernel(const F &f, std::shared_ptr<const BatchOperands<F>> ops,
              unsigned width, bool bit_phase = false,
              bool linear_terminal = false)
      : f_(f), ops_(std::move(ops)), width_(width),
        skip_(f, ops_->relation(f.one()), ops_->instances(), width,
              linear_terminal),
        bit_phase_(bit_phase && ops_->bit_operands() &&
                   ops_->bit_phase_supported()),
        linear_terminal_(linear_terminal) {}

  // Builds what only the kernel's prover reads (its bit phase's
  // references), once; a prover calls it at its load, and the prover's
  // first proof builds it otherwise.
  void prepare_prover() const {
    if (bit_phase_) ops_->prepare_bit_phase();
  }

  // The zerocheck point is drawn one coordinate per challenge point
  // (MaskedFieldSkip::coordinate_points); set before the kernel's first
  // reduction.
  void set_coordinate_points(bool on) {
    coordinate_points_ = on;
    skip_.coordinate_points = on;
  }
  bool coordinate_points() const { return coordinate_points_; }
  // The zerocheck's verifier keeps the selector-free claim
  // (MaskedFieldSkip::selector_free; the V2 format's); set before the
  // kernel's first reduction. A merged batch's skip, built per reduction,
  // takes it in reduce.
  void set_selector_free(bool on) {
    selector_free_ = on;
    skip_.selector_free = on;
  }
  bool selector_free() const { return selector_free_; }
  // What the kernel was built from, for a runtime file (state_io.h): its
  // operands, skip width and bit phase (and linear_terminal below).
  const std::shared_ptr<const BatchOperands<F>> &operands() const {
    return ops_;
  }
  unsigned width() const { return width_; }
  bool bit_phase() const { return bit_phase_; }

  size_t words() const { return ops_->words(); }
  bool bit_operands() const { return ops_->bit_operands(); }
  // The relations merged as sum_i gamma^i Q_i (one when not merged).
  size_t relations() const { return ops_->relations(); }
  std::vector<size_t> public_nodes() const { return ops_->public_nodes(); }
  size_t word_degree() const { return ops_->word_degree(); }
  // The skip polynomial's D (w - 1) + 1 points.
  size_t skip_points() const { return skip_.dom.points(); }
  // Whether the zerocheck ends in the linear terminal (field_skip.h): a
  // relation of degree 2 or more under LINEAR_TERMINAL.
  bool linear_terminal() const { return skip_.linear; }
  // The zerocheck's layout and relation at gamma = 1 (read only).
  const Skip &skip() const { return skip_; }
  // The bit phase's rounds (0 without it).
  size_t bit_phase_rounds() const {
    return bit_phase_ ? BitPhaseShape::kRounds : 0;
  }
  // Committed pads the reduction owns, and their quadratic constraints
  // (relative to pad 0): the zerocheck's, then the bit phase's (full-field
  // pads without products).
  size_t pads() const {
    return skip_.layout.count + (bit_phase_ ? BitPhaseShape::kPads : 0);
  }
  std::vector<LigeroQuadraticConstraint> pad_quadratic() const {
    return skip_.pad_quadratic;
  }
  void fill_pads(Elt *p, RandomEngine &rng) const {
    skip_.fill_pads(p, rng);
    if (bit_phase_)
      for (size_t i = 0; i < BitPhaseShape::kPads; ++i)
        p[skip_.layout.count + i] = rng.elt(f_);
  }
  // Masked field elements in the reduction transcript.
  size_t message_elts() const {
    return skip_.message_elts() + (bit_phase_ ? BitPhaseShape::kMessages : 0);
  }
  // The byte-lane work of one proof (op_counts.h).
  OpCounts lane_work() const { return ops_->lane_work(width_); }
  // The terminal check and the opening row.
  size_t reduction_rows() const { return 2; }
  // The verifier's reduction's arrays in a verification's workspace
  // (BatchOperands::verify_elts), in bytes: FIRST kept for the opening,
  // SECOND held besides while the reduction runs.
  std::pair<size_t, size_t> verify_bytes() const {
    const auto e = ops_->verify_elts(skip_, bit_phase_);
    return {parallel::Workspace::footprint(e.forms * sizeof(Elt)),
            parallel::Workspace::footprint(e.scratch * sizeof(Elt))};
  }
  void describe(std::vector<uint8_t> &out) const {
    ops_->describe(out, width_);
    if (bit_phase_) {
      put_str(out, "bit-sumcheck/v1");
      put_u64(out, BitPhaseShape::kRounds);
    }
    if (coordinate_points_) put_str(out, "coordinate-points/v1");
    if (selector_free_) put_str(out, "selector-free/v1");
    // A linear terminal of degree above 2 (field_skip.h): its form and
    // degree. A degree-2 kernel's terminal follows from the domain's
    // product_free flag, which the domain's key holds.
    if (skip_.linear && skip_.D > 2) {
      put_str(out, "linear-terminal/v1");
      put_u64(out, skip_.D);
    }
  }
  std::string report() const {
    std::string r = ops_->report(skip_, pads(), message_elts());
    if (coordinate_points_)
      r += ", zerocheck point drawn one coordinate per challenge point";
    if (selector_free_) r += ", selector-free claim";
    if (bit_phase_)
      r += ", bit phase of " + std::to_string(BitPhaseShape::kRounds) +
           " rounds";
    return r;
  }
  Shape shape() const {
    return {skip_.K,
            skip_.D,
            ops_->shape_instances(),
            width_,
            skip_.layout.logs,
            ops_->parts(),
            ops_->call_instances()};
  }

  // Runs the reduction on T. The prover passes the table words and the pads,
  // and receives MESSAGES; the verifier passes MESSAGES from the proof. PAD_AT
  // is the witness coordinate of pad 0. TAMPER.messages (tests only) changes
  // the prover's messages before they are absorbed: it sees every message, the
  // bit phase's as zeros, and its change to a bit-phase message is added when
  // that message is absorbed. The later rounds are not recomputed from the
  // changed transcript, so this is a tampered message, not an adaptive cheater.
  // The prover's working buffers are SCRATCH's when given
  // (prover_scratch.h), the call's own otherwise; the first round's
  // host-word tables, which the bit phase reads, end with the call (in
  // SCRATCH's first proof, BatchScratch::keep), also when it throws.
  Rows reduce(Transcript &t, std::vector<Elt> &messages, size_t pad_at,
              const TableWords<F> *words, const Elt *pads,
              const Tamper &tamper,
              const BatchPublics<F> &pub = BatchPublics<F>{},
              BatchScratch<F> *scratch = nullptr) const {
    const F &f = f_;
    BatchScratch<F> own;
    if (words != nullptr && scratch == nullptr) scratch = &own;
    struct TablesEnd {
      BatchScratch<F> *s;
      ~TablesEnd() {
        if (s != nullptr && !s->keep) s->release_tables();
      }
    } tables_end{scratch};
    // gamma, when several relations share the zerocheck. The prover's
    // zerocheck runs on a clone taken before gamma's challenge point opens
    // (a clone restarts an open point), and draws gamma there too.
    const bool merged = ops_->relations() > 1;
    static const char kLabel[] = "gordiehowe.field-batch.gamma";
    if (merged)
      t.write(reinterpret_cast<const uint8_t *>(kLabel), sizeof(kLabel) - 1);
    auto sc = t.clone();
    std::unique_ptr<Skip> gamma_skip;
    const Skip *skip = &skip_;
    if (merged) {
      const Elt gamma = skip_.challenge(t);
      if (words != nullptr) (void)skip_.challenge(sc);
      gamma_skip = std::make_unique<Skip>(f, ops_->relation(gamma),
                                          skip_.rows, width_,
                                          linear_terminal_);
      check(gamma_skip->linear == skip_.linear,
            "a merged batch's terminal is its layout's");
      gamma_skip->coordinate_points = coordinate_points_;
      gamma_skip->selector_free = selector_free_;
      skip = gamma_skip.get();
    }
    typename Skip::Proof proof;
    // The tamper's change to each bit-phase message (prover, tests only).
    std::vector<Elt> phase_delta;
    if (words != nullptr) {
      check(words->size() == this->words(), "batch table words");
      // The phase timers (util/prover_profile.h).
      auto first_scope =
          std::make_unique<profiling::Scope>("batch.first_round");
      auto first = ops_->first_round(*skip, *words, pub, scratch);
      first_scope.reset();
      if (!bit_phase_ && !scratch->keep) scratch->release_tables();
      proof = skip->prove(*first, sc, pads, scratch);
      first.reset();
      if (scratch != nullptr && !scratch->keep) scratch->release_rows();
      messages = flatten(proof);
      if (tamper.messages) {
        const size_t nz = messages.size();
        messages.resize(message_elts(), f.zero());
        tamper.messages(messages);
        phase_delta.assign(messages.begin() + long(nz), messages.end());
        messages.resize(nz);
        unflatten(messages, proof);
      }
    } else {
      check(messages.size() == message_elts(), "batch message size");
      unflatten(messages, proof);
    }
    auto zc_scope = std::make_unique<profiling::Scope>("batch.zerocheck");
    auto ctx = skip->rows_of(proof, t, pad_at);
    zc_scope.reset();
    if (bit_phase_)
      return bit_phase(t, *skip, ctx, messages, pad_at,
                       words != nullptr ? scratch : nullptr, pads,
                       phase_delta, tamper.swap_round, pub);
    auto forms_scope = std::make_unique<profiling::Scope>("batch.forms");
    auto forms = std::make_shared<BitForms<F>>(ops_->forms(*skip, ctx, pub));
    forms_scope.reset();
    const size_t form_row = ctx.b.size();
    skip->opening_row(ctx, forms->constant, pad_at);
    Rows rows;
    rows.a = std::move(ctx.a);
    rows.b = std::move(ctx.b);
    rows.form_row = form_row;
    rows.forms = std::move(forms);
    rows.bit_claim = ops_->bit_operands();
    return rows;
  }

 private:
  // The bit phase after the zerocheck's context CTX (bit_phase.h): its
  // rounds on T, then the opening row on its output claim. The prover
  // (SCRATCH set, holding the first round's tables) appends its masked messages to MESSAGES, each changed by
  // its DELTA, round SWAP_ROUND's with its pads swapped (tests); the
  // verifier reads them after the zerocheck's.
  Rows bit_phase(Transcript &t, const Skip &skip,
                 typename Skip::Context &ctx, std::vector<Elt> &messages,
                 size_t pad_at, BatchScratch<F> *scratch,
                 const Elt *pads, const std::vector<Elt> &delta,
                 int swap_round, const BatchPublics<F> &pub) const {
    const F &f = f_;
    using X = PhaseExpr<F>;
    const size_t pad0 = skip_.layout.count;
    const size_t at0 = skip_.message_elts();
    constexpr CoordShape kShape = BitPhaseShape::kShape;
    // The opening claim C = sum_j u_j (m_j - c P_j) - constant, c the
    // pads' scale (ctx.pad_scale). The constant comes with the word weights
    // after the rounds; each round scales the claim by L1, so its
    // coefficient in the output claim is minus the rounds' CC.
    X claim{f.zero(), {}};
    for (unsigned j = 0; j < skip.K; ++j)
      claim.add(f, X::scaled(f,
                             X{ctx.terminal[j],
                               {{pad_at + skip.layout.terminal + j,
                                 f.negf(ctx.pad_scale)}}},
                             ctx.u[j]));
    std::unique_ptr<CoordSumcheckProver<F>> prover;
    if (scratch != nullptr) {
      profiling::Scope sc("batch.bitphase.tables");
      std::vector<Elt> sigma, g;
      ops_->bit_phase_tables(skip, ctx, *scratch, sigma, g);
      if (!scratch->keep) scratch->release_tables();
      prover = std::make_unique<CoordSumcheckProver<F>>(
          f, kShape, std::move(sigma), std::move(g));
    }
    auto rounds_scope =
        std::make_unique<profiling::Scope>("batch.bitphase.rounds");
    CoordRounds<F> r = coord_sumcheck_rounds(
        f, t, kShape,
        std::string_view(BitPhaseShape::kLabel,
                         sizeof(BitPhaseShape::kLabel) - 1),
        std::move(claim), prover.get(),
        pads != nullptr ? pads + pad0 : nullptr, pad_at + pad0, messages,
        at0, delta, swap_round,
        [&skip](Transcript &tr) { return skip.challenge(tr); });
    rounds_scope.reset();
    claim = std::move(r.claim);
    const Elt cc = f.negf(r.cc);
    // The word weights alpha at eq(rho, .) and the constant, then the
    // claim's forms on the bit stage.
    auto forms_scope = std::make_unique<profiling::Scope>("batch.forms");
    const std::vector<Elt> eq = coord_eq(f, kShape, r.rho);
    BitForms<F> alpha = ops_->word_weights(skip, ctx, pub, eq);
    forms_scope.reset();
    f.add(claim.known, f.mulf(cc, alpha.constant));
    // The claim in product form (bit_phase.h), which the bit stage opens
    // as it is; the bit_phase_bridge test switch (test_switches.h)
    // materializes its 16 forms instead.
    auto pc_scope = std::make_unique<profiling::Scope>("batch.product_claim");
    auto pc = std::make_shared<ProductClaim<F>>(
        bit_product_claim(f, std::move(alpha.a), eq, ops_->bit_dual()));
    pc_scope.reset();
    std::shared_ptr<const BitForms<F>> forms;
    if (test_switches().bit_phase_bridge) {
      profiling::Scope sc("batch.bitphase.forms");
      forms = std::make_shared<BitForms<F>>(product_forms(f, *pc));
      pc.reset();
    }
    // The opening row: the claim on the bits equals claim_4, its pads'
    // terms moved left: bits + sum (-c) P = known.
    const size_t form_row = ctx.b.size();
    for (const auto &[at, c] : claim.terms)
      ctx.a.push_back({form_row, at, f.negf(c)});
    ctx.b.push_back(claim.known);
    Rows rows;
    rows.a = std::move(ctx.a);
    rows.b = std::move(ctx.b);
    rows.form_row = form_row;
    rows.forms = std::move(forms);
    rows.product = std::move(pc);
    rows.bit_claim = true;
    return rows;
  }

  // The zerocheck messages in transcript order: the skip values, the
  // rounds, the linear terminal's d_1..d_{D-1} when it runs, the terminal
  // values.
  std::vector<Elt> flatten(const typename Skip::Proof &p) const {
    std::vector<Elt> out(p.skip.begin(), p.skip.end());
    for (const auto &q : p.rounds) out.insert(out.end(), q.begin(), q.end());
    out.insert(out.end(), p.cross.begin(), p.cross.end());
    out.insert(out.end(), p.terminal.begin(), p.terminal.end());
    return out;
  }
  void unflatten(const std::vector<Elt> &v, typename Skip::Proof &p) const {
    size_t at = skip_.extra();
    p.skip.assign(v.begin(), v.begin() + long(at));
    p.rounds.assign(skip_.layout.logs, std::vector<Elt>(skip_.D));
    for (auto &q : p.rounds)
      for (auto &x : q) x = v[at++];
    p.cross.assign(skip_.middles(), f_.zero());
    for (auto &x : p.cross) x = v[at++];
    p.terminal.assign(skip_.K, f_.zero());
    for (auto &x : p.terminal) x = v[at++];
  }

  const F &f_;
  std::shared_ptr<const BatchOperands<F>> ops_;
  unsigned width_;
  Skip skip_;  // layout (gamma = 1)
  bool bit_phase_ = false;
  bool linear_terminal_ = false;
  bool coordinate_points_ = false;
  bool selector_free_ = false;
};


// Why the relation R at skip WIDTH has no bit-packed realization, or "" if
// it has one. The checks of BasicBooleanSkip, as compile errors: every
// monomial reads an operand (Q has no constant term, since the zerocheck
// pads its rows with zeros), each monomial's operands come first and its
// -1 entries last, indices lie below K, the width is a power of two up to
// 64, and the D (w - 1) + 1 skip points fit the 8-bit skip subfield.
template <class R>
std::string relation_error(unsigned width) {
  constexpr unsigned K = R::kOperands, D = R::kDegree;
  if (K < 1 || D < 1 || R::kMonomials < 1)
    return "the relation has no operand, degree or monomial";
  for (size_t m = 0; m < R::kMonomials; ++m) {
    if (R::kTerms[m][0] < 0)
      return "monomial " + std::to_string(m) +
             " is constant; Q has no constant term";
    bool ended = false;
    for (unsigned t = 0; t < D; ++t) {
      const int x = R::kTerms[m][t];
      if (x < -1 || x >= int(K))
        return "monomial " + std::to_string(m) + " reads operand " +
               std::to_string(x) + " of " + std::to_string(K);
      if (x == -1) ended = true;
      if (x >= 0 && ended)
        return "monomial " + std::to_string(m) +
               " has an operand after a -1 entry";
    }
  }
  bool full = false;
  for (size_t m = 0; m < R::kMonomials; ++m)
    full = full || R::kTerms[m][D - 1] >= 0;
  if (!full)
    return "no monomial has the relation's degree " + std::to_string(D);
  if (width < 1 || width > 64 || (width & (width - 1)) != 0)
    return "skip width " + std::to_string(width) +
           " is not a power of two up to 64";
  if (D * (width - 1) + 1 > 256)
    return "skip width " + std::to_string(width) + " is too large for degree " +
           std::to_string(D) + ": D (w - 1) + 1 = " +
           std::to_string(D * (width - 1) + 1) + " points exceed the 256 of "
           "the skip subfield";
  return "";
}

// ------------------------------------------------- bit-packed operands --

// The operand map of a characteristic-2 bit-packed batched relation: K
// operands of LANES 64-bit lanes (64 / w skip rows each), each bit an affine
// function over GF(2) of the table bits. Table word y holds 16 bits, bit b
// as the coefficient of beta_b (F::of_scalar).
template <class F, class R, size_t W = 16>
class BitOperandMap {
 public:
  using Elt = typename F::Elt;
  using Skip = BasicBooleanSkip<F, R>;
  using Word = typename R::Word;
  static constexpr unsigned K = R::kOperands;
  // Table words of W bits (words of GF(2^W)).
  static constexpr size_t kWordBits = W;
  using HostWord = std::conditional_t<
      (W <= 16), uint16_t, std::conditional_t<(W <= 32), uint32_t, uint64_t>>;
  virtual ~BitOperandMap() = default;
  virtual std::string name() const = 0;
  // Parameters that fix the map, for the system digest.
  virtual std::vector<uint8_t> params() const = 0;
  virtual size_t lanes() const = 0;
  virtual size_t words() const = 0;
  // The lanes of each call when several share the map (in table order);
  // empty for one call (the plan export).
  virtual std::vector<size_t> call_lanes() const { return {}; }
  // The map as a runtime file holds it (state_io.h's tagged objects).
  virtual void save(std::vector<uint8_t> &out) const {
    fail("bit operand map '" + name() +
         "': a runtime file cannot hold maps of its kind");
  }
  // Host direction: the operand lanes of the table words.
  virtual std::vector<Word> apply(const std::vector<HostWord> &words) const = 0;
  // The adjoint at the reduction's point (skip point r, row point s) and
  // combination u: sum_j u_j L_j(r, s) = constant + sum_k Frob^k(<a_k, W>).
  virtual BitForms<F> adjoint(const Skip &skip, const Elt &r,
                              const std::vector<Elt> &s,
                              const std::array<Elt, K> &u) const = 0;
};

// A lane-affine operand map: operand j's lane l is a constant XOR the
// rotations of table lanes,
//   L_j(l) = constant ^ XOR_src rotl(T(src.lane), src.rot),
// where table lane m is the 64 bits of words 4m..4m+3 (word 4m + c holds bits
// 16c..16c+15). Keccak's theta, rho, pi and chi operands have this shape;
// keccak.h uses its fused adjoint instead.
template <class F, class R>
class LaneOperandMap final : public BitOperandMap<F, R> {
 public:
  using Elt = typename F::Elt;
  using Base = BitOperandMap<F, R>;
  using Skip = typename Base::Skip;
  using Word = typename Base::Word;
  static constexpr unsigned K = R::kOperands;
  struct Source {
    size_t lane;
    unsigned rot;
  };
  struct Lane {
    uint64_t constant = 0;
    std::vector<Source> src;
  };

  // ops[j][l] for j < K, l < lanes; the tables hold WORDS words (a multiple
  // of 4).
  LaneOperandMap(const F &f, std::string name, size_t words,
                 std::array<std::vector<Lane>, K> ops)
      : f_(f), basis_(f), name_(std::move(name)), words_(words),
        ops_(std::move(ops)) {
    check(words_ % 4 == 0, "lane map: whole lanes");
    for (unsigned j = 0; j < K; ++j) {
      check(ops_[j].size() == ops_[0].size(), "lane map: operand lengths");
      for (const auto &l : ops_[j])
        for (const auto &s : l.src)
          check(s.lane < words_ / 4 && s.rot < 64, "lane map: source");
    }
  }

  std::string name() const override { return name_; }
  std::vector<uint8_t> params() const override {
    std::vector<uint8_t> out;
    put_u64(out, words_);
    put_u64(out, lanes());
    for (const auto &op : ops_)
      for (const auto &l : op) {
        put_u64(out, l.constant);
        put_u64(out, l.src.size());
        for (const auto &s : l.src) {
          put_u64(out, s.lane);
          put_u64(out, s.rot);
        }
      }
    return out;
  }
  size_t lanes() const override { return ops_[0].size(); }
  size_t words() const override { return words_; }
  // A runtime file's copy: the name, the words and every operand's lanes.
  static std::string state_tag() {
    return std::string("lane_map/") + typeid(R).name();
  }
  void save(std::vector<uint8_t> &out) const override {
    save_state_tag<Base, F, LaneOperandMap>(out);
    StateIo<> a(out);
    std::string name = name_;
    size_t words = words_;
    a(name, words);
    for (const auto &op : ops_) {
      size_t n = op.size();
      a(n);
      for (const auto &l : op) {
        uint64_t c = l.constant;
        size_t m = l.src.size();
        a(c, m);
        for (const auto &x : l.src) {
          size_t lane = x.lane;
          unsigned rot = x.rot;
          a(lane, rot);
        }
      }
    }
  }
  static std::shared_ptr<const Base> load_state(const F &f, ByteReader &in) {
    StateIo<> a(in);
    std::string name;
    size_t words = 0;
    a(name, words);
    std::array<std::vector<Lane>, K> ops;
    for (auto &op : ops) {
      size_t n = 0;
      a(n);
      if (!in.ok() || n > in.left()) return nullptr;
      op.resize(n);
      for (auto &l : op) {
        size_t m = 0;
        a(l.constant, m);
        if (!in.ok() || m > in.left()) return nullptr;
        l.src.resize(m);
        for (auto &x : l.src) a(x.lane, x.rot);
      }
    }
    // What the constructor checks, refused here.
    if (!in.ok() || words % 4 != 0) return nullptr;
    for (const auto &op : ops) {
      if (op.size() != ops[0].size()) return nullptr;
      for (const auto &l : op)
        for (const auto &x : l.src)
          if (x.lane >= words / 4 || x.rot >= 64) return nullptr;
    }
    return std::make_shared<LaneOperandMap>(f, std::move(name), words,
                                            std::move(ops));
  }

  std::vector<Word> apply(const std::vector<uint16_t> &w) const override {
    check(w.size() == words_, "lane map: table size");
    std::vector<Word> out(lanes());
    for (size_t l = 0; l < lanes(); ++l)
      for (unsigned j = 0; j < K; ++j) {
        uint64_t v = ops_[j][l].constant;
        for (const auto &s : ops_[j][l].src) v ^= rotl(lane(w, s.lane), s.rot);
        out[l][j] = v;
      }
    return out;
  }

  // Row l * (64 / w) + c holds bits c w .. c w + w - 1 of lane l. With
  // low[z] = eq(s_chunk, z / w) L_{z mod w}(r), operand j's claim is
  //   sum_l eq(s_lane, l) sum_z low[z] L_j(l)_z,
  // and table bit 16c + b of lane m gets, from a source (m, rot) of lane l,
  // the weight u_j eq(s_lane, l) low[(16c + b + rot) mod 64]. The form k
  // twists each weight by Frob^-k, a field automorphism that fixes the 0/1
  // structure, and contracts the 16 bits of a word with the dual basis.
  BitForms<F> adjoint(const Skip &skip, const Elt &r, const std::vector<Elt> &s,
                      const std::array<Elt, K> &u) const override {
    const F &f = f_;
    const unsigned w = skip.width();
    size_t nchunk = 64 / w, lgchunk = 0;
    while ((size_t(1) << lgchunk) < nchunk) ++lgchunk;
    check(s.size() >= lgchunk, "operand claim dimensions");
    const size_t lglane = s.size() - lgchunk, nlane = size_t(1) << lglane;
    check(nlane >= lanes(), "operand claim lane dimension");
    Eqs<F> eql(lgchunk, nchunk, s.data(), f);
    auto lb = skip.bit_basis(r);
    std::array<Elt, 64> low;
    for (size_t z = 0; z < 64; ++z) low[z] = f.mulf(eql.at(z / w), lb[z % w]);

    BitForms<F> out{parallel::Buffer<Elt>(16 * words_, f.zero()), f.zero(),
                    words_};
    // The constant, untwisted.
    {
      Eqs<F> eq(lglane, nlane, s.data() + lgchunk, f);
      for (unsigned j = 0; j < K; ++j)
        for (size_t l = 0; l < lanes(); ++l) {
          const uint64_t c = ops_[j][l].constant;
          if (c == 0) continue;
          Elt v = f.zero();
          for (size_t z = 0; z < 64; ++z)
            if ((c >> z) & 1) f.add(v, low[z]);
          f.add(out.constant, f.mulf(u[j], f.mulf(eq.at(l), v)));
        }
    }
    std::vector<Elt> tw(lglane * 16), uk(K * 16), lk(64 * 16);
    for (size_t i = 0; i < lglane; ++i)
      inverse_frobenius_powers(s[lgchunk + i], 16, &tw[i * 16], f);
    for (unsigned j = 0; j < K; ++j)
      inverse_frobenius_powers(u[j], 16, &uk[j * 16], f);
    for (size_t z = 0; z < 64; ++z)
      inverse_frobenius_powers(low[z], 16, &lk[z * 16], f);
    for (size_t k = 0; k < 16; ++k) {
      std::vector<Elt> twisted(lglane);
      for (size_t i = 0; i < lglane; ++i) twisted[i] = tw[i * 16 + k];
      Eqs<F> eq(lglane, nlane, twisted.data(), f);
      // d[rot][c] = sum_b low_k[(16c + b + rot) mod 64] dual_b.
      std::vector<std::array<Elt, 4>> d(64);
      for (size_t rot = 0; rot < 64; ++rot)
        for (size_t c = 0; c < 4; ++c) {
          typename F::Accum acc{};
          for (size_t b = 0; b < 16; ++b)
            f.mac(acc, lk[((16 * c + b + rot) % 64) * 16 + k], basis_.dual(b));
          d[rot][c] = f.reduce(acc);
        }
      Elt *a = out.a.data() + k * words_;
      for (unsigned j = 0; j < K; ++j)
        for (size_t l = 0; l < lanes(); ++l) {
          const Elt q = f.mulf(uk[j * 16 + k], eq.at(l));
          for (const auto &src : ops_[j][l].src)
            for (size_t c = 0; c < 4; ++c)
              f.add(a[4 * src.lane + c], f.mulf(q, d[src.rot][c]));
        }
    }
    return out;
  }

 private:
  static uint64_t rotl(uint64_t x, unsigned r) {
    return r == 0 ? x : (x << r) | (x >> (64 - r));
  }
  static uint64_t lane(const std::vector<uint16_t> &w, size_t m) {
    uint64_t v = 0;
    for (size_t c = 0; c < 4; ++c) v |= uint64_t(w[4 * m + c]) << (16 * c);
    return v;
  }
  const F &f_;
  PackedBasis<F> basis_;
  std::string name_;
  size_t words_;
  std::array<std::vector<Lane>, K> ops_;
};


// --------------------------------------------- bit-operand realization --

// The bit-sliced first round: the zerocheck's rows (each operand lane split
// into 64 / w rows of w bits), evaluated by BasicBooleanSkip's kernel. The
// rows from sk.live_rows() on are the zero padding of Skip::rows.
template <class F, class R>
class BitSkipOperands final : public SkipOperands<F> {
 public:
  using Elt = typename F::Elt;
  using Skip = BasicBooleanSkip<F, R>;
  // Owns ROWS, or borrows them (a scratch's, prover_scratch.h).
  BitSkipOperands(const Skip &skip, typename Skip::Rows &&rows)
      : skip_(skip), own_(std::move(rows)), rows_(own_) {}
  BitSkipOperands(const Skip &skip, const typename Skip::Rows &rows)
      : skip_(skip), rows_(rows) {}
  std::vector<Elt> skip_values(const MaskedFieldSkip<F> &sk,
                               const typename SkipOperands<F>::Weights &e) const override {
    check(e.size() == rows_.size(), "bit skip rows");
    check(sk.live_rows() <= rows_.size(), "bit skip live rows");
    return skip_.skip_values(rows_, e, sk.live_rows());
  }
  using Table = typename SkipOperands<F>::Table;
  void bind_into(const MaskedFieldSkip<F> &sk, const Elt &r,
                 std::vector<Table> &out) const override {
    out.resize(Skip::K);
    skip_.bind_into(rows_, r, sk.live_rows(), out.data());
  }

 private:
  const Skip &skip_;
  typename Skip::Rows own_;
  const typename Skip::Rows &rows_;
};

// The same first round over the rows made from the operand lanes when
// read (BasicBooleanSkip::LaneRows): operand j of lane l at LANES[l K +
// ORD[j]], NL lanes. It stores no rows, only the lanes (owned, or a
// scratch's borrowed).
template <class F, class R>
class BitLaneSkipOperands final : public SkipOperands<F> {
 public:
  using Elt = typename F::Elt;
  using Skip = BasicBooleanSkip<F, R>;
  struct Lane {
    const uint64_t *ln;
    std::array<unsigned, Skip::K> ord;
    unsigned k;
    uint64_t operator()(size_t l, unsigned j) const {
      return ln[l * k + ord[j]];
    }
  };
  BitLaneSkipOperands(const Skip &skip, std::vector<uint64_t> &&lanes,
                      size_t nl, const std::array<unsigned, Skip::K> &ord,
                      unsigned k)
      : skip_(skip), own_(std::move(lanes)), lanes_(own_),
        rows_(skip.lane_rows(nl, Lane{lanes_.data(), ord, k})) {
    check(lanes_.size() >= nl * k, "bit skip lanes");
  }
  BitLaneSkipOperands(const Skip &skip, const std::vector<uint64_t> &lanes,
                      size_t nl, const std::array<unsigned, Skip::K> &ord,
                      unsigned k)
      : skip_(skip), lanes_(lanes),
        rows_(skip.lane_rows(nl, Lane{lanes_.data(), ord, k})) {
    check(lanes_.size() >= nl * k, "bit skip lanes");
  }
  std::vector<Elt> skip_values(const MaskedFieldSkip<F> &sk,
                               const typename SkipOperands<F>::Weights &e) const override {
    check(e.size() == rows_.size(), "bit skip rows");
    check(sk.live_rows() <= rows_.size(), "bit skip live rows");
    return skip_.skip_values(rows_, e, sk.live_rows());
  }
  using Table = typename SkipOperands<F>::Table;
  void bind_into(const MaskedFieldSkip<F> &sk, const Elt &r,
                 std::vector<Table> &out) const override {
    out.resize(Skip::K);
    skip_.bind_into(rows_, r, sk.live_rows(), out.data());
  }

 private:
  const Skip &skip_;
  std::vector<uint64_t> own_;
  const std::vector<uint64_t> &lanes_;
  typename Skip::template LaneRows<Lane> rows_;
};

// Characteristic 2, operand bits packed W to a GF(2^W) word of a Subfield
// table, read through MAP; R is the relation (relation_error<R> holds).
// The zerocheck's instances are the bits of the operand lanes, instance
// 64 l + c of lane l's bit c. The terminal operand claims, combined by u,
// are through the Frobenius trace forms of the map's adjoint a claim on the
// table words' bits.
template <class F, class R, size_t W = 16>
class BitOperands final : public BatchOperands<F> {
 public:
  using Elt = typename F::Elt;
  using Map = BitOperandMap<F, R, W>;
  using HostWord = typename Map::HostWord;
  using Skip = MaskedFieldSkip<F>;
  static constexpr unsigned K = R::kOperands, D = R::kDegree;

  BitOperands(const F &f, std::shared_ptr<const Map> map, unsigned width)
      : f_(f), map_(std::move(map)), skip_(f, width),
        bits_(SubfieldInfo<F>::get(f, W)) {
    if constexpr (W == 16 && domain_subfield<F>::kBitWords)
      decode_ = std::make_unique<SubfieldDecoder<F>>(f);
  }

  size_t words() const override { return map_->words(); }
  size_t word_degree() const override { return W; }
  bool bit_operands() const override { return true; }
  size_t instances() const override { return map_->lanes() * 64; }
  // A runtime file's copy: the skip width, then the map.
  static std::string state_tag() {
    return "bit/" + std::to_string(W) + "/" + typeid(R).name();
  }
  void save(std::vector<uint8_t> &out) const override {
    save_state_tag<BatchOperands<F>, F, BitOperands>(out);
    put_var(out, skip_.width());
    map_->save(out);
  }
  static std::shared_ptr<const BatchOperands<F>> load_state(const F &f,
                                                            ByteReader &in) {
    const unsigned width = unsigned(in.var());
    auto map = load_state_tagged<Map, F>(f, in);
    return std::make_shared<BitOperands>(f, std::move(map), width);
  }
  // Q's monomials, coefficient 1, their operands sorted.
  FieldRelation<F> relation(const Elt &) const override {
    FieldRelation<F> out;
    out.name = map_->name();
    out.operands = K;
    for (size_t m = 0; m < R::kMonomials; ++m) {
      typename FieldRelation<F>::Monomial mono{f_.one(), {}};
      for (unsigned t = 0; t < D && R::kTerms[m][t] >= 0; ++t)
        mono.ops.push_back(unsigned(R::kTerms[m][t]));
      std::sort(mono.ops.begin(), mono.ops.end());
      out.monomials.push_back(std::move(mono));
    }
    return out;
  }
  void describe(std::vector<uint8_t> &out, unsigned width) const override {
    put_str(out, "bit-packed-skip/bit-node-claim");
    put_u64(out, K);
    put_u64(out, D);
    put_u64(out, R::kMonomials);
    for (size_t m = 0; m < R::kMonomials; ++m)
      for (unsigned t = 0; t < D; ++t)
        put_u64(out, uint64_t(R::kTerms[m][t] + 1));
    put_u64(out, width);
    put_str(out, map_->name());
    const auto p = map_->params();
    put_u64(out, p.size());
    out.insert(out.end(), p.begin(), p.end());
  }
  std::string report(const Skip &sk, size_t pads,
                     size_t message_elts) const override {
    return "bit-packed skip: Q degree " + std::to_string(D) + " in " +
           std::to_string(K) + " operands, map " + map_->name() + ", " +
           std::to_string(map_->lanes()) + " lanes, width " +
           std::to_string(sk.width()) + ", " +
           std::to_string(sk.layout.logs) + " rounds, " +
           std::to_string(pads) + " pads, " + std::to_string(message_elts) +
           " message elements";
  }
  size_t shape_instances() const override { return map_->lanes(); }
  std::vector<std::string> parts() const override { return {map_->name()}; }
  std::vector<size_t> call_instances() const override {
    return map_->call_lanes();
  }

  std::unique_ptr<SkipOperands<F>> first_round(
      const Skip &, const TableWords<F> &words, const BatchPublics<F> &,
      BatchScratch<F> *) const override {
    std::vector<HostWord> host(words.size());
    words.each(0, words.size(), [&](size_t i, const Elt &x) {
      host[i] = decode_ ? HostWord((*decode_)(x)) : HostWord(bits_.bits(f_, x));
    });
    return std::make_unique<BitSkipOperands<F, R>>(
        skip_, skip_.rows(map_->apply(host)));
  }
  BitForms<F> forms(const Skip &, const typename Skip::Context &ctx,
                    const BatchPublics<F> &) const override {
    std::array<Elt, K> u;
    for (unsigned j = 0; j < K; ++j) u[j] = ctx.u[j];
    return map_->adjoint(skip_, ctx.r, ctx.s, u);
  }

 private:
  const F &f_;
  std::shared_ptr<const Map> map_;
  BasicBooleanSkip<F, R> skip_;
  // Table words to host words: SubfieldDecoder's table for GF(2^16)
  // words, the subfield's coordinates otherwise.
  std::unique_ptr<SubfieldDecoder<F>> decode_;
  const SubfieldInfo<F> &bits_;
};


// ------------------------------------------------ field operand maps --

// The operand map of a field batch.
template <class F>
class FieldOperandMap {
 public:
  using Elt = typename F::Elt;
  virtual ~FieldOperandMap() = default;
  virtual std::string name() const = 0;
  virtual std::vector<uint8_t> params() const = 0;
  // The map as a runtime file holds it (state_io.h's tagged objects).
  virtual void save(std::vector<uint8_t> &out) const {
    fail("field operand map '" + name() +
         "': a runtime file cannot hold maps of its kind");
  }
  virtual size_t operands() const = 0;
  virtual size_t instances() const = 0;
  virtual size_t words() const = 0;
  // Host direction: the operands of every instance.
  virtual std::vector<std::vector<Elt>> apply(
      const F &f, const std::vector<Elt> &words) const = 0;
  // sum_t weight_t sum_j u_j L_j(W, t) = constant + sum_c a_c W_c.
  virtual void adjoint(const F &f, const parallel::Buffer<Elt> &weight,
                       const std::vector<Elt> &u, parallel::Buffer<Elt> &a,
                       Elt &constant) const = 0;
};

// The operand map of tables that hold the operands' columns: operand j of
// instance t is word t + j INSTANCES of the OPERANDS INSTANCES words.
template <class F>
class ColumnMap final : public FieldOperandMap<F> {
 public:
  using Elt = typename F::Elt;
  ColumnMap(const F &f, std::string name, size_t operands, size_t instances)
      : f_(f), name_(std::move(name)), operands_(operands),
        instances_(instances) {
    check(fits(operands_, instances_), "column map: operands and instances");
  }
  std::string name() const override { return name_; }
  // Per instance and operand, the affine form it reads: a zero constant,
  // then one term, its word and its coefficient one.
  std::vector<uint8_t> params() const override {
    std::vector<uint8_t> zero, one, out;
    put_elt(zero, f_.zero());
    put_u64(zero, 1);
    put_elt(one, f_.one());
    out.reserve(24 + words() * (zero.size() + 8 + one.size()));
    put_u64(out, words());
    put_u64(out, instances_);
    put_u64(out, operands_);
    for (size_t t = 0; t < instances_; ++t)
      for (size_t j = 0; j < operands_; ++j) {
        out.insert(out.end(), zero.begin(), zero.end());
        put_u64(out, t + j * instances_);
        out.insert(out.end(), one.begin(), one.end());
      }
    return out;
  }
  // A runtime file's copy: the name and the two sizes, which the loads of
  // the operands (the relation's) and of the domain (its tables' words)
  // check.
  static std::string state_tag() { return "columns"; }
  void save(std::vector<uint8_t> &out) const override {
    save_state_tag<FieldOperandMap<F>, F, ColumnMap>(out);
    StateIo<Elt> a(out);
    std::string name = name_;
    size_t k = operands_, n = instances_;
    a(name, k, n);
  }
  static std::shared_ptr<const FieldOperandMap<F>> load_state(const F &f,
                                                              ByteReader &in) {
    StateIo<Elt> a(in);
    std::string name;
    size_t k = 0, n = 0;
    a(name, k, n);
    if (!in.ok() || !fits(k, n)) return nullptr;
    return std::make_shared<const ColumnMap>(f, std::move(name), k, n);
  }
  size_t operands() const override { return operands_; }
  size_t instances() const override { return instances_; }
  size_t words() const override { return operands_ * instances_; }
  // The products by one and sums with zero below are the affine form's
  // operations: the batch's work (FieldOperands::map_work, over
  // CountingField) counts them, and the measured rates price that count.
  std::vector<std::vector<Elt>> apply(
      const F &f, const std::vector<Elt> &w) const override {
    check(w.size() == words(), "column map: words");
    std::vector<std::vector<Elt>> out(instances_);
    const Elt one = f.one();
    for (size_t t = 0; t < instances_; ++t) {
      out[t].reserve(operands_);
      for (size_t j = 0; j < operands_; ++j) {
        Elt v = f.zero();
        f.add(v, f.mulf(one, w[t + j * instances_]));
        out[t].push_back(v);
      }
    }
    return out;
  }
  void adjoint(const F &f, const parallel::Buffer<Elt> &weight,
               const std::vector<Elt> &u, parallel::Buffer<Elt> &a,
               Elt &constant) const override {
    a.assign(words(), f.zero());
    constant = f.zero();
    const Elt zero = f.zero(), one = f.one();
    for (size_t t = 0; t < instances_; ++t)
      for (size_t j = 0; j < operands_; ++j) {
        const Elt c = f.mulf(weight[t], u[j]);
        f.add(constant, f.mulf(c, zero));
        f.add(a[t + j * instances_], f.mulf(c, one));
      }
  }

 private:
  static bool fits(size_t operands, size_t instances) {
    return operands != 0 && instances != 0 &&
           instances <= std::numeric_limits<size_t>::max() / operands;
  }
  void put_elt(std::vector<uint8_t> &out, const Elt &x) const {
    uint8_t b[F::kBytes];
    f_.to_bytes_field(b, x);
    out.insert(out.end(), b, b + F::kBytes);
  }
  const F &f_;
  std::string name_;
  size_t operands_, instances_;
};

// One relation of a field batch and the operand map it reads.
template <class F>
struct FieldBatchPart {
  FieldRelation<F> rel;
  std::shared_ptr<const FieldOperandMap<F>> map;
};

// ---------------------------------------------- field-operand realization --

// One or more relations on field-element operands, words of one subfield
// of degree WORD_DEGREE, with the same instances: one zerocheck of
// sum_i gamma^i Q_i over the concatenated operands (gamma = 1 for one
// relation, drawn from the transcript for several). The opening row's part
// on the table words is one form.
template <class F>
class FieldOperands final : public BatchOperands<F> {
 public:
  using Elt = typename F::Elt;
  using Part = FieldBatchPart<F>;
  using Skip = MaskedFieldSkip<F>;

  FieldOperands(const F &f, std::vector<Part> parts, size_t word_degree)
      : f_(f), parts_(std::move(parts)), word_degree_(word_degree) {
    for (const auto &p : parts_)
      check(p.map->instances() == parts_.at(0).map->instances(),
            "merged field batches have the same instances");
  }

  size_t words() const override {
    size_t n = 0;
    for (const auto &p : parts_) n += p.map->words();
    return n;
  }
  size_t word_degree() const override { return word_degree_; }
  bool bit_operands() const override { return false; }
  size_t instances() const override { return parts_[0].map->instances(); }
  // A runtime file's copy: the word degree, then each part's relation and
  // map.
  static std::string state_tag() { return "field"; }
  void save(std::vector<uint8_t> &out) const override {
    save_state_tag<BatchOperands<F>, F, FieldOperands>(out);
    StateIo<Elt> a(out);
    size_t d = word_degree_, n = parts_.size();
    a(d, n);
    for (const auto &p : parts_) {
      a.io(const_cast<FieldRelation<F> &>(p.rel));
      p.map->save(out);
    }
  }
  static std::shared_ptr<const BatchOperands<F>> load_state(const F &f,
                                                            ByteReader &in) {
    StateIo<Elt> a(in);
    size_t d = 0, n = 0;
    a(d, n);
    if (!in.ok() || n > in.left()) return nullptr;
    std::vector<Part> parts(n);
    for (auto &p : parts) {
      a.io(p.rel);
      p.map = load_state_tagged<FieldOperandMap<F>, F>(f, in);
    }
    if (parts.empty()) return nullptr;
    for (const auto &p : parts)
      if (p.map->instances() != parts[0].map->instances() ||
          p.map->operands() != p.rel.operands)
        return nullptr;
    return std::make_shared<FieldOperands>(f, std::move(parts), d);
  }
  size_t relations() const override { return parts_.size(); }
  FieldRelation<F> relation(const Elt &gamma) const override {
    const F &f = f_;
    FieldRelation<F> out;
    Elt g = f.one();
    unsigned off = 0;
    for (const auto &p : parts_) {
      out.name += (out.name.empty() ? "" : "+") + p.rel.name;
      for (const auto &m : p.rel.monomials) {
        typename FieldRelation<F>::Monomial mm{f.mulf(g, m.coeff), {}};
        for (unsigned j : m.ops) mm.ops.push_back(j + off);
        out.monomials.push_back(std::move(mm));
      }
      off += p.rel.operands;
      f.mul(g, gamma);
    }
    out.operands = off;
    return out;
  }
  void describe(std::vector<uint8_t> &out, unsigned width) const override {
    put_str(out, "field-skip");
    put_u64(out, parts_.size());
    for (const auto &p : parts_) {
      put_str(out, p.rel.name);
      put_u64(out, p.rel.operands);
      put_u64(out, p.rel.monomials.size());
      for (const auto &m : p.rel.monomials) {
        uint8_t b[F::kBytes];
        f_.to_bytes_field(b, m.coeff);
        out.insert(out.end(), b, b + F::kBytes);
        put_u64(out, m.ops.size());
        for (unsigned j : m.ops) put_u64(out, j);
      }
      put_str(out, p.map->name());
      const auto q = p.map->params();
      put_u64(out, q.size());
      out.insert(out.end(), q.begin(), q.end());
    }
    put_u64(out, width);
    put_u64(out, word_degree_);
  }
  std::string report(const Skip &sk, size_t pads,
                     size_t message_elts) const override {
    std::string names;
    for (const auto &p : parts_)
      names += (names.empty() ? "" : " + gamma ") + p.rel.name;
    const std::string pts = std::to_string(sk.dom.points());
    return "field skip: " + names + ", degree " + std::to_string(sk.D) +
           " in " + std::to_string(sk.K) + " operands, " +
           std::to_string(sk.rows) + " instances, width " +
           std::to_string(sk.width()) + ", skip domain " + pts +
           (F::kCharacteristicTwo ? " points of the additive GF(2^8) subspace"
                                  : " consecutive integers") + ", " +
           std::to_string(sk.layout.logs) + " rounds, " +
           std::to_string(pads) + " pads, " + std::to_string(message_elts) +
           " message elements";
  }
  std::vector<std::string> parts() const override {
    std::vector<std::string> out;
    for (const auto &p : parts_) out.push_back(p.rel.name);
    return out;
  }

  // The operands of every part, concatenated, evaluated in F.
  std::unique_ptr<SkipOperands<F>> first_round(
      const Skip &, const TableWords<F> &words, const BatchPublics<F> &,
      BatchScratch<F> *) const override {
    std::vector<std::vector<Elt>> ops(instances());
    size_t at = 0;
    for (const auto &p : parts_) {
      const auto o =
          p.map->apply(f_, words.slice(at, p.map->words()).vector());
      for (size_t i = 0; i < ops.size(); ++i)
        ops[i].insert(ops[i].end(), o[i].begin(), o[i].end());
      at += p.map->words();
    }
    return std::make_unique<FieldSkipOperands<F>>(std::move(ops));
  }
  void map_work(unsigned) const override {
    const F &f = f_;
    for (const auto &p : parts_) {
      (void)p.map->apply(f, std::vector<Elt>(p.map->words(), f.zero()));
      parallel::Buffer<Elt> a;
      Elt c;
      p.map->adjoint(f, parallel::Buffer<Elt>(p.map->instances(), f.one()),
                     std::vector<Elt>(p.map->operands(), f.one()), a, c);
    }
  }
  // sum_t weight_t sum_j u_j L_j(W, t), weight_t = eq(s, r) L_z(r_skip)
  // for t = r w + z, through each part's adjoint.
  //
  // The verifier's arrays: one form per word; besides, the instance
  // weights and, with several parts, a part's adjoint at a time.
  BatchVerifyElts verify_elts(const Skip &sk, bool) const override {
    size_t part = 0;
    if (parts_.size() > 1)
      for (const auto &p : parts_) part = std::max(part, p.map->words());
    return {words(), sk.rows + part};
  }
  BitForms<F> forms(const Skip &sk, const typename Skip::Context &ctx,
                    const BatchPublics<F> &) const override {
    const F &f = f_;
    const auto weight = sk.instance_weights(ctx);
    // One part's adjoint is the forms themselves; several are placed side
    // by side.
    const bool one = parts_.size() == 1;
    BitForms<F> out{{}, f.zero(), words()};
    if (!one) out.a.assign(words(), f.zero());
    size_t at = 0, op = 0;
    for (const auto &p : parts_) {
      std::vector<Elt> u(ctx.u.begin() + long(op),
                         ctx.u.begin() + long(op + p.map->operands()));
      parallel::Buffer<Elt> a;
      Elt c;
      p.map->adjoint(f, weight, u, a, c);
      if (one)
        out.a = std::move(a);
      else
        for (size_t i = 0; i < a.size(); ++i) out.a[at + i] = a[i];
      f.add(out.constant, c);
      at += p.map->words();
      op += p.map->operands();
    }
    return out;
  }

 private:
  const F &f_;
  std::vector<Part> parts_;
  size_t word_degree_;
};

// ---------------------------------------------------- merged realization --

// The first round of a merged batch: each part's first round on its own
// operands, the skip values sum_i gamma^i S_i and the bound operands
// concatenated in part order. Each S_i is linear in its relation, so the
// sum is the skip polynomial of sum_i gamma^i Q_i, and each part keeps its
// own kernel (a bit part its bit-sliced one). A part of degree D_i below
// the batch's D sends S_i at its own points w .. D_i (w - 1); S_i has degree
// D_i (w - 1) and is zero on the w-point zero domain (each instance
// satisfies Q_i), so its values at the batch's further points are its
// interpolation from those D_i (w - 1) + 1 points.
template <class F>
class MergedSkipOperands final : public SkipOperands<F> {
 public:
  using Elt = typename F::Elt;
  using Skip = MaskedFieldSkip<F>;
  using Table = typename SkipOperands<F>::Table;
  // SKIPS[i]: part i's skip (its relation at gamma = 1); WEIGHTS[i] =
  // gamma^i.
  MergedSkipOperands(std::vector<const Skip *> skips,
                     std::vector<std::unique_ptr<SkipOperands<F>>> parts,
                     std::vector<Elt> weights)
      : skips_(std::move(skips)), parts_(std::move(parts)),
        weights_(std::move(weights)) {}
  std::vector<Elt> skip_values(const Skip &sk,
                               const typename SkipOperands<F>::Weights &e) const override {
    const F &f = sk.f;
    const unsigned w = sk.dom.width();
    std::vector<Elt> out(sk.extra(), f.zero());
    for (size_t i = 0; i < parts_.size(); ++i) {
      const Skip &pk = *skips_[i];
      const std::vector<Elt> v = parts_[i]->skip_values(pk, e);
      check(v.size() == pk.extra(), "merged batch: a part's skip values");
      // The part's points w .. D_i (w - 1), then its interpolation.
      const unsigned n = pk.dom.points();
      for (size_t j = 0; j < out.size(); ++j) {
        Elt x;
        if (j < v.size()) {
          x = v[j];
        } else {
          const auto l = sk.dom.basis(f, n, sk.dom.point(unsigned(w + j)));
          x = f.zero();
          for (size_t q = 0; q < v.size(); ++q) f.add(x, f.mulf(l[w + q], v[q]));
        }
        f.add(out[j], f.mulf(weights_[i], x));
      }
    }
    return out;
  }
  // Part i's tables at operands off_i .. off_i + K_i - 1 of OUT (each
  // part's binds into OUT's own tables, which keep their capacity).
  void bind_into(const Skip &sk, const Elt &r,
                 std::vector<Table> &out) const override {
    out.resize(sk.K);
    size_t off = 0;
    std::vector<Table> part;
    for (size_t i = 0; i < parts_.size(); ++i) {
      const unsigned k = skips_[i]->K;
      part.resize(k);
      for (unsigned j = 0; j < k; ++j) std::swap(part[j], out[off + j]);
      parts_[i]->bind_into(*skips_[i], r, part);
      check(part.size() == k, "merged batch: a part's bound operands");
      for (unsigned j = 0; j < k; ++j) std::swap(part[j], out[off + j]);
      off += k;
    }
    check(off == sk.K, "merged batch: the bound operands");
  }

 private:
  std::vector<const Skip *> skips_;
  std::vector<std::unique_ptr<SkipOperands<F>>> parts_;
  std::vector<Elt> weights_;
};

// Why PARTS, single-relation realizations, cannot merge into one batch, or
// "": they must have the same operand kind, word degree and instances.
template <class F>
std::string merged_batch_error(
    const std::vector<std::shared_ptr<const BatchOperands<F>>> &parts) {
  if (parts.empty()) return "a merged batch has no part";
  for (const auto &p : parts) {
    if (p == nullptr) return "a merged batch's part has no realization";
    if (p->relations() != 1) return "a merged batch's part is merged";
    if (p->bit_operands() != parts[0]->bit_operands())
      return "a merged batch's parts read bits and field elements";
    if (p->word_degree() != parts[0]->word_degree())
      return "a merged batch's parts read words of degrees " +
             std::to_string(parts[0]->word_degree()) + " and " +
             std::to_string(p->word_degree());
    if (p->instances() != parts[0]->instances())
      return "a merged batch's parts have " +
             std::to_string(parts[0]->instances()) + " and " +
             std::to_string(p->instances()) + " instances";
  }
  return "";
}

// Several relations on the same instances, each a single-relation
// realization (BitOperands, FieldOperands, ...), merged into one zerocheck
// of sum_i gamma^i Q_i over the concatenated operands (merged_batch_error
// holds). Part i reads its own words, the parts' words concatenated in
// order. The first round runs each part's kernel and combines them
// (MergedSkipOperands); the rounds after it evaluate the merged relation
// on the bound operands. The terminal operand claims, combined by u, are
// the sum of the parts' claims on their words: one opening row, its forms
// the parts' forms side by side (the W Frobenius trace forms of bit parts,
// one form of field parts), and with the bit phase the parts' word weights
// and weight classes side by side.
template <class F>
class MergedOperands final : public BatchOperands<F> {
 public:
  using Elt = typename F::Elt;
  using Skip = MaskedFieldSkip<F>;
  using Part = std::shared_ptr<const BatchOperands<F>>;

  // SPACES[i]: the operand spaces of part i (BatchPublics' indices), the
  // parts' numbered in order; empty when no part reads a public value.
  MergedOperands(const F &f, std::vector<Part> parts, unsigned width,
                 std::vector<size_t> spaces = {})
      : f_(f), parts_(std::move(parts)), spaces_(std::move(spaces)),
        width_(width) {
    const std::string e = merged_batch_error(parts_);
    check(e.empty(), e.c_str());
    check(spaces_.empty() || spaces_.size() == parts_.size(),
          "a merged batch's spaces");
    for (size_t i = 0; i < parts_.size(); ++i)
      check(spaces_.empty() ? parts_[i]->public_nodes().empty()
                            : parts_[i]->public_nodes().empty() ||
                                  parts_[i]->public_nodes().size() ==
                                      spaces_[i],
            "a merged batch's part reads public values of no space");
    for (const auto &p : parts_) {
      rels_.push_back(p->relation(f.one()));
      check(!rels_.back().monomials.empty() &&
                rels_.back().monomials[0].coeff != f.zero(),
            "a merged batch's part has no leading coefficient");
      skips_.push_back(std::make_unique<Skip>(f, rels_.back(),
                                              p->instances(), width));
    }
  }

  size_t words() const override {
    size_t n = 0;
    for (const auto &p : parts_) n += p->words();
    return n;
  }
  size_t word_degree() const override { return parts_[0]->word_degree(); }
  bool bit_operands() const override { return parts_[0]->bit_operands(); }
  size_t instances() const override { return parts_[0]->instances(); }
  size_t relations() const override { return parts_.size(); }
  // A runtime file's copy: the skip width, the spaces, then the parts.
  static std::string state_tag() { return "merged"; }
  void save(std::vector<uint8_t> &out) const override {
    save_state_tag<BatchOperands<F>, F, MergedOperands>(out);
    StateIo<> a(out);
    unsigned w = width_;
    std::vector<size_t> spaces = spaces_;
    size_t n = parts_.size();
    a(w, spaces, n);
    for (const auto &p : parts_) p->save(out);
  }
  static std::shared_ptr<const BatchOperands<F>> load_state(const F &f,
                                                            ByteReader &in) {
    StateIo<> a(in);
    unsigned w = 0;
    std::vector<size_t> spaces;
    size_t n = 0;
    a(w, spaces, n);
    if (!in.ok() || n > in.left()) return nullptr;
    std::vector<Part> parts;
    for (size_t i = 0; i < n; ++i) parts.push_back(load_operands(f, in));
    if (parts.empty() || !merged_batch_error(parts).empty() ||
        (!spaces.empty() && spaces.size() != parts.size()))
      return nullptr;
    return std::make_shared<MergedOperands>(f, std::move(parts), w,
                                            std::move(spaces));
  }
  FieldRelation<F> relation(const Elt &gamma) const override {
    const F &f = f_;
    FieldRelation<F> out;
    Elt g = f.one();
    unsigned off = 0;
    for (const auto &r : rels_) {
      out.name += (out.name.empty() ? "" : "+") + r.name;
      for (const auto &m : r.monomials) {
        typename FieldRelation<F>::Monomial mm{f.mulf(g, m.coeff), {}};
        for (unsigned j : m.ops) mm.ops.push_back(j + off);
        out.monomials.push_back(std::move(mm));
        // The monomial's relation and its scale gamma^i (the linear
        // terminal's pad per merged relation, field_skip.h).
        out.part.push_back(unsigned(out.part_scale.size()));
      }
      out.part_scale.push_back(g);
      off += r.operands;
      f.mul(g, gamma);
    }
    out.operands = off;
    return out;
  }
  void describe(std::vector<uint8_t> &out, unsigned width) const override {
    put_str(out, "merged-skip");
    put_u64(out, parts_.size());
    for (const auto &p : parts_) p->describe(out, width);
  }
  std::string report(const Skip &sk, size_t pads,
                     size_t message_elts) const override {
    std::string names;
    for (const auto &r : rels_)
      names += (names.empty() ? "" : " + gamma ") + r.name;
    std::string r = "merged skip: " + names + ", degree " +
                    std::to_string(sk.D) + " in " + std::to_string(sk.K) +
                    " operands, " + std::to_string(sk.layout.logs) +
                    " rounds, " + std::to_string(pads) + " pads, " +
                    std::to_string(message_elts) + " message elements; parts:";
    for (size_t i = 0; i < parts_.size(); ++i)
      r += (i ? "; " : " ") +
           parts_[i]->report(*skips_[i], skips_[i]->layout.count,
                             skips_[i]->message_elts());
    return r;
  }
  size_t shape_instances() const override {
    return parts_[0]->shape_instances();
  }
  std::vector<std::string> parts() const override {
    std::vector<std::string> out;
    for (const auto &p : parts_)
      for (auto &n : p->parts()) out.push_back(std::move(n));
    return out;
  }
  // The parts' public nodes, by the parts' spaces in order.
  std::vector<size_t> public_nodes() const override {
    std::vector<size_t> out;
    bool any = false;
    for (size_t i = 0; i < parts_.size() && !spaces_.empty(); ++i) {
      auto p = parts_[i]->public_nodes();
      any = any || !p.empty();
      p.resize(spaces_[i], SIZE_MAX);
      out.insert(out.end(), p.begin(), p.end());
    }
    return any ? out : std::vector<size_t>{};
  }

  // Each part's first round on its words, its buffers its own scratch's in
  // SCRATCH when given; gamma^i read off the merged relation SK proves
  // (part i's leading monomial over its own).
  std::unique_ptr<SkipOperands<F>> first_round(
      const Skip &sk, const TableWords<F> &words,
      const BatchPublics<F> &pub, BatchScratch<F> *scratch) const override {
    const F &f = f_;
    check(words.size() == this->words(), "merged batch: table words");
    std::vector<const Skip *> skips;
    std::vector<std::unique_ptr<SkipOperands<F>>> ops;
    std::vector<Elt> weights;
    size_t at = 0, mono = 0;
    for (size_t i = 0; i < parts_.size(); ++i) {
      const size_t n = parts_[i]->words();
      BatchScratch<F> *ps = nullptr;
      if (scratch != nullptr) {
        scratch->parts.resize(parts_.size());
        ps = &scratch->parts[i];
        ps->keep = scratch->keep;
      }
      ops.push_back(parts_[i]->first_round(*skips_[i], words.slice(at, n),
                                           part_pub(pub, i), ps));
      skips.push_back(skips_[i].get());
      weights.push_back(f.mulf(sk.rel.monomials.at(mono).coeff,
                               f.invertf(rels_[i].monomials[0].coeff)));
      at += n;
      mono += rels_[i].monomials.size();
    }
    check(mono == sk.rel.monomials.size(), "merged batch: the relation");
    return std::make_unique<MergedSkipOperands<F>>(
        std::move(skips), std::move(ops), std::move(weights));
  }
  // sum_i (part i's claims combined by its u): the parts' forms side by
  // side on the concatenated words.
  // The verifier's arrays: the parts' forms side by side; besides, every
  // part's forms (side_by_side copies them) and the parts' scratch, one
  // part's at a time.
  BatchVerifyElts verify_elts(const Skip &, bool bit_phase) const override {
    BatchVerifyElts out;
    size_t scratch = 0;
    for (size_t i = 0; i < parts_.size(); ++i) {
      const BatchVerifyElts e = parts_[i]->verify_elts(*skips_[i], bit_phase);
      out.forms += e.forms;
      scratch = std::max(scratch, e.scratch);
    }
    out.scratch = out.forms + scratch;
    return out;
  }
  BitForms<F> forms(const Skip &, const typename Skip::Context &ctx,
                    const BatchPublics<F> &pub) const override {
    std::vector<BitForms<F>> fs;
    for (size_t i = 0; i < parts_.size(); ++i)
      fs.push_back(
          parts_[i]->forms(*skips_[i], part_ctx(ctx, i), part_pub(pub, i)));
    return side_by_side(fs);
  }
  OpCounts lane_work(unsigned width) const override {
    OpCounts c;
    for (const auto &p : parts_) {
      const OpCounts x = p->lane_work(width);
      c.lane_lookup += x.lane_lookup;
      c.lane_mul += x.lane_mul;
      c.lane_term += x.lane_term;
    }
    return c;
  }
  SkipKind skip_kind() const override { return parts_[0]->skip_kind(); }
  void map_work(unsigned width) const override {
    for (const auto &p : parts_) p->map_work(width);
  }

  bool bit_phase_supported() const override {
    for (const auto &p : parts_)
      if (!p->bit_phase_supported()) return false;
    return true;
  }
  void prepare_bit_phase() const override {
    for (const auto &p : parts_) p->prepare_bit_phase();
  }
  BitForms<F> word_weights(const Skip &, const typename Skip::Context &ctx,
                           const BatchPublics<F> &pub,
                           const std::vector<Elt> &eq) const override {
    std::vector<BitForms<F>> fs;
    for (size_t i = 0; i < parts_.size(); ++i)
      fs.push_back(parts_[i]->word_weights(*skips_[i], part_ctx(ctx, i),
                                           part_pub(pub, i), eq));
    return side_by_side(fs);
  }
  // The parts' weight classes, in part order, from their tables in
  // SCRATCH's parts: h sums over every class.
  void bit_phase_tables(const Skip &, const typename Skip::Context &ctx,
                        BatchScratch<F> &scratch, std::vector<Elt> &sigma,
                        std::vector<Elt> &g) const override {
    check(scratch.parts.size() == parts_.size(),
          "merged batch: the parts' first rounds");
    sigma.clear();
    g.clear();
    for (size_t i = 0; i < parts_.size(); ++i) {
      std::vector<Elt> s, h;
      parts_[i]->bit_phase_tables(*skips_[i], part_ctx(ctx, i),
                                  scratch.parts[i], s, h);
      sigma.insert(sigma.end(), s.begin(), s.end());
      g.insert(g.end(), h.begin(), h.end());
    }
  }
  std::vector<Elt> bit_dual() const override { return parts_[0]->bit_dual(); }

 private:
  // Part I's public values: its spaces' of PUB.
  BatchPublics<F> part_pub(const BatchPublics<F> &pub, size_t i) const {
    BatchPublics<F> out;
    if (spaces_.empty()) return out;
    size_t at = 0;
    for (size_t j = 0; j < i; ++j) at += spaces_[j];
    for (size_t s = at; s < at + spaces_[i]; ++s)
      out.values.push_back(s < pub.values.size() ? pub.values[s] : nullptr);
    return out;
  }
  // Part I's view of the terminal claims: the point, and its operands'
  // values and combination.
  typename Skip::Context part_ctx(const typename Skip::Context &ctx,
                                  size_t i) const {
    size_t off = 0;
    for (size_t j = 0; j < i; ++j) off += rels_[j].operands;
    const size_t k = rels_[i].operands;
    typename Skip::Context c;
    c.r = ctx.r;
    c.s = ctx.s;
    c.u.assign(ctx.u.begin() + long(off), ctx.u.begin() + long(off + k));
    c.terminal.assign(ctx.terminal.begin() + long(off),
                      ctx.terminal.begin() + long(off + k));
    return c;
  }
  // Forms on each part's words, side by side on the concatenated words
  // (form k of part i at k * words() + its first word); the constants
  // summed.
  BitForms<F> side_by_side(const std::vector<BitForms<F>> &fs) const {
    const F &f = f_;
    const size_t n = words();
    const size_t forms = fs[0].stride ? fs[0].a.size() / fs[0].stride : 0;
    BitForms<F> out{parallel::Buffer<Elt>(forms * n, f.zero()), f.zero(), n};
    size_t at = 0;
    for (size_t i = 0; i < fs.size(); ++i) {
      const auto &x = fs[i];
      check(x.stride == parts_[i]->words() &&
                x.a.size() == forms * x.stride,
            "merged batch: a part's forms");
      for (size_t k = 0; k < forms; ++k)
        std::copy(x.a.begin() + long(k * x.stride),
                  x.a.begin() + long((k + 1) * x.stride),
                  out.a.begin() + long(k * n + at));
      f.add(out.constant, x.constant);
      at += x.stride;
    }
    return out;
  }

  const F &f_;
  std::vector<Part> parts_;
  std::vector<size_t> spaces_;
  unsigned width_;
  std::vector<FieldRelation<F>> rels_;
  std::vector<std::unique_ptr<Skip>> skips_;
};

// Why PARTS at skip WIDTH are no field batch of F, or "".
template <class F>
std::string field_batch_error(const F &f,
                              const std::vector<FieldBatchPart<F>> &parts,
                              unsigned width) {
  for (const auto &p : parts) {
    const auto e = p.rel.error();
    if (!e.empty()) return e;
    if (p.rel.operands != p.map->operands())
      return "the relation reads " + std::to_string(p.rel.operands) +
             " operands, the map gives " + std::to_string(p.map->operands());
  }
  if (width < 1 || (width & (width - 1)) != 0)
    return "skip width " + std::to_string(width) + " is not a power of two";
  unsigned deg = 0;
  for (const auto &p : parts) deg = std::max(deg, p.rel.degree());
  const size_t pts = size_t(deg) * (width - 1) + 1;
  if (F::kCharacteristicTwo && pts > 256)
    return "the skip's D (w - 1) + 1 = " + std::to_string(pts) +
           " points exceed the 256 of the binary skip subfield";
  if (!F::kCharacteristicTwo && !characteristic_above(f, Bound(pts)))
    return "the skip's points exceed the characteristic";
  return "";
}

// The operands of PARTS (field_batch_error holds) on words of degree
// WORD_DEGREE, which a kernel of any protocol hash runs.
template <class F>
std::shared_ptr<const BatchOperands<F>> field_batch_operands(
    const F &f, std::vector<FieldBatchPart<F>> parts, size_t word_degree) {
  return std::make_shared<FieldOperands<F>>(f, std::move(parts), word_degree);
}
// The operands of R on the bits MAP reads (relation_error<R> holds), with
// skip WIDTH.
template <class F, class R, size_t W>
std::shared_ptr<const BatchOperands<F>> bit_batch_operands(
    const F &f, std::shared_ptr<const BitOperandMap<F, R, W>> map,
    unsigned width) {
  return std::make_shared<BitOperands<F, R, W>>(f, std::move(map), width);
}

// One relation of a merged bit batch: a relation tag R on the bits a
// BitOperandMap reads (bit_batch_part), realized at the batch's skip width.
template <class F>
struct BitBatchPart {
  // Why R has no realization at a skip width, or "" (relation_error<R>).
  std::function<std::string(unsigned)> error;
  std::function<std::shared_ptr<const BatchOperands<F>>(const F &, unsigned)>
      make;
};
template <class F, class R, class Map>
BitBatchPart<F> bit_batch_part(std::shared_ptr<const Map> map) {
  constexpr size_t W = Map::kWordBits;
  static_assert(std::is_base_of_v<BitOperandMap<F, R, W>, Map>,
                "a bit batch part takes a BitOperandMap<F, R, W>");
  std::shared_ptr<const BitOperandMap<F, R, W>> m = std::move(map);
  return {[](unsigned width) { return relation_error<R>(width); },
          [m](const F &f, unsigned width) {
            return bit_batch_operands<F, R, W>(f, m, width);
          }};
}
// The merged operands of bit PARTS at skip WIDTH, or null with ERROR set.
template <class F>
std::shared_ptr<const BatchOperands<F>> merged_bit_batch_operands(
    const F &f, const std::vector<BitBatchPart<F>> &parts, unsigned width,
    std::string &error) {
  std::vector<std::shared_ptr<const BatchOperands<F>>> ops;
  for (const auto &p : parts) {
    error = p.error(width);
    if (!error.empty()) return nullptr;
    ops.push_back(p.make(f, width));
  }
  error = merged_batch_error(ops);
  if (!error.empty()) return nullptr;
  return std::make_shared<MergedOperands<F>>(f, std::move(ops), width);
}

// The batch of PARTS (field_batch_error holds) on words of degree
// WORD_DEGREE, with skip WIDTH.
template <class Hash, class F>
std::shared_ptr<BatchKernel<F, Hash>> make_field_batch(
    const F &f, std::vector<FieldBatchPart<F>> parts, unsigned width,
    size_t word_degree, bool linear_terminal = false) {
  return std::make_shared<BatchKernel<F, Hash>>(
      f,
      std::make_shared<FieldOperands<F>>(f, std::move(parts), word_degree),
      width, /*bit_phase=*/false, linear_terminal);
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_BATCH_H_
