// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: a domain's compiler, the domain prover and the domain
// verifier.
//
// A domain compiles to one Circuit<Field> proved by the existing ZkProver:
// the circuit kind is its GKR kernel, the affine kind enters as
// ZkCommon::ExtraConstraints computed with transpose_apply, and quadratic
// triples are Circuit::input_products.
//
// Storage (circuit inputs, in order):
//   0                         the constant one
//   public slots              every public value or masked message t that a
//                             circuit reads, ordered by node id
//   link inputs               the Bit values a link in the exponent takes
//                             out of the commitment (mac.h's link): the
//                             last of the public inputs, known to the
//                             prover alone
//   subfield cells            phase-0 Bit/Subfield variables and subfield pads
//                             (packing.h: unpacked cells, bit views, packed
//                             bits)
//   ambient cells             phase-0 Field variables and field pads
//   batch pads                each batched relation's reduction pads
// A late variable has no cell: its pad P is a cell and circuits read
// t - P with t a public slot. When the field supports relative packing the
// domain packs its subfield cells (packing.h), and its subfield step checks
// the prefix rows.
//
// A domain's reductions run before its opening in a nested fork of its
// transcript: one branch per batched relation's masked skip and one for
// masked GKR, then a join (system.h).
//
// A domain with no circuit constraint (its predicates affine rows,
// quadratic triples or field batches, and no Boolean check, late bit or
// checked derived value in the circuit) runs no GKR: its Circuit has no
// layers and only describes the inputs (ninputs, npub_in, the packed run,
// input products), so it has no GKR pads, no sumcheck, no GKR transcript
// section and no input claim. Its affine and batch rows reach the opening
// through the packing tree, as in a domain with GKR.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_COMPILED_DOMAIN_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_COMPILED_DOMAIN_H_

#include <cmath>
#include <cstddef>
#include <cstdint>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "arrays/dense.h"
#include "circuits/compiler/compiler.h"
#include "circuits/logic/compiler_backend.h"
#include "circuits/logic/logic.h"
#include "gordiehowe/compiler/batch.h"
#include "gordiehowe/compiler/batch_form.h"
#include "gordiehowe/compiler/runtime_file.h"
#include "gordiehowe/compiler/compile_times.h"
#include "gordiehowe/compiler/index_map.h"
#include "gordiehowe/compiler/packing.h"
#include "gordiehowe/compiler/placement.h"
#include "gordiehowe/compiler/prover_scratch.h"
#include "gordiehowe/compiler/tree.h"
#include "gordiehowe/compiler/tree_zk.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/compiler/op_counts.h"
#include "gordiehowe/compiler/op_table.h"
#include "gordiehowe/compiler/state_io.h"
#include "gordiehowe/compiler/view_batch.h"
#include "gordiehowe/compiler/view_map.h"
#include "gordiehowe/core.h"
#include "gordiehowe/threads.h"
#include "gordiehowe/transcript_fork.h"
#include "gordiehowe/ct.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/linear.h"
#include "gordiehowe/ops/operators.h"
#include "sumcheck/circuit.h"
#include "util/diagnostics.h"
#include "util/prover_profile.h"
#include "sumcheck/circuit_id.h"
#include "util/optimization_options.h"
#include "util/parallel.h"
#include "zk/zk_common.h"
#include "zk/zk_proof.h"
#include "zk/zk_prover.h"
#include "zk/zk_verifier.h"

namespace proofs::gordiehowe::compiler {

// The fields of the tree's types and the Ligero mode for a runtime file
// (state_io.h).
template <class A>
void state_fields(A &a, PackingTree::Node &x) {
  a(x.degree, x.declared, x.order, x.parent, x.children, x.depth);
}
template <class A>
void state_fields(A &a, PackingTree &x) {
  a(x.n, x.s0, x.d_max, x.char2, x.chosen, x.forced, x.nodes, x.error);
}
template <class A>
void state_fields(A &a, TreeInputs::Composed &x) {
  a(x.first, x.target, x.degree);
}
template <class A>
void state_fields(A &a, TreeInputs &x) {
  a(x.nodes, x.run_begin, x.run_end, x.alias_group, x.alias_target,
    x.composed);
}
template <class A>
void state_fields(A &a, LigeroMode &x) {
  a(x.list_radius, x.masking, x.ldt_reps, x.poly_block, x.poly_s,
    x.salt_bytes, x.poly_evaluation, x.grind_bits);
}

// D as one row of N copies of X: a domain's circuit inputs, tens of
// megabytes in the larger programs, on whole huge pages (Dense's storage).
template <class F>
void large_row(Dense<F> &d, size_t n, const typename F::Elt &x) {
  d.v_.assign(n, x);
  d.n0_ = 1;
  d.n1_ = n;
}

template <class F, class RSF, class S>
class CompiledDomain final : public CompiledDomainBase<S> {
  using Hash = typename S::Hash;
  using Elt = typename F::Elt;
  using D = DomainImpl<F, RSF, S>;
  using CLogic = typename D::CLogic;
  using Wires = std::vector<size_t>;
  using Extra = typename ZkCommon<F>::ExtraConstraints;

  // A public slot: the value of a public node, or the message of a late one.
  struct Slot {
    size_t id;
    bool msg;
    size_t at;  // first circuit input
    template <class A>
    void fields(A &a) {
      a(id, msg, at);
    }
    bool operator<(const Slot &o) const {
      return id != o.id ? id < o.id : msg < o.msg;
    }
  };
  // A flattened affine term: scale * chain(value) where the value is a
  // committed cell (at = first witness index) or a public vector.
  // A predicate's constants are a term of their own (kConst, KONST).
  struct Flat {
    Elt scale;
    std::vector<std::shared_ptr<const OpSpec<F>>> chain;
    size_t id;
    enum { kCell, kPublic, kMessage, kConst } src;
    size_t at = 0;
    size_t in_n = 0;
    std::vector<Elt> konst = {};
  };
  // Where each predicate landed, and why (the report): the candidates the
  // placement rule weighed (COSTS, empty when it had no choice), its
  // batched form and the batch group it joined (kBatch).
  struct PredPlan {
    Placement where = Placement::kCircuit;
    std::string why;
    std::string costs;
    std::optional<AffineForm<F>> aff;
    TripleForm tri;
    std::optional<BatchForm<F>> form;
    // The form's operand class: bit-sliced, or the node degree of its
    // committed leaves.
    BatchEval eval = BatchEval::kField;
    size_t word_degree = 0;
    // The form's operands, the count the placement rule's batch cost reads.
    size_t operands = 0;
    long group = -1;
    // The pin that applies (Predicate::pin, or the measurement hook's).
    Placement pin = Placement::kAuto;
  };
  // Predicates of one batched form placed together: one batch when placed
  // in a batch (kernel built after the cells), or, merged for costing, the
  // circuit or triples.
  struct Group {
    std::vector<size_t> preds;
    BatchEval eval = BatchEval::kField;
    size_t word_degree = 0;
    size_t n = 0;  // instances (bit-sliced: padded to whole lanes)
    unsigned degree = 0;  // Q's
    unsigned width = 0;
    std::string name;
    PlacementChoice choice;
    bool pinned = false;
    // Its predicates' relations merged as sum_i gamma^i Q_i
    // (Domain::merge_batch), one predicate per relation; otherwise one
    // relation whose instances are its predicates'.
    bool merged = false;
    // Its counted work in one proof (op_counts.h), as placed.
    OpCounts work;
  };
  struct Rows {
    std::string name;
    size_t row0, n;
    std::vector<Flat> terms;
  };

 public:
  // With CACHED, a realized program's record of the domain:
  // its decisions, read in place of the placement rule, the chain choice
  // and the tableau search, and its circuit, loaded in place of emitting
  // and scheduling it when its inputs are the ones the domain allocates.
  // The tableau of the provisional pass (DomainImpl::compile): its
  // witness row width w = k - r, its block_enc and its quadratic
  // constraints, against which the placement costs count the rows a
  // candidate adds.
  struct ProvisionalTableau {
    size_t w = 0, block_enc = 0, nq = 0, nrow = 0;
    // The groups of the bit node's region (0 without one).
    size_t bit_groups = 0;
    // The quadratic constraints a triple of rows holds (0: w) and the rows
    // a triple commits: w and 3, or under the polynomial opening test the
    // operand rows' h - r and 2 (LigeroParam::wq; the output row is not
    // committed).
    size_t wq = 0, triple_committed = 3;
  };
  // The provisional tableau as the placement costs read it. The bit node's
  // groups come from the inputs-only pass (InputsOnly), which emits no
  // circuit. The rest comes from FULL, the provisional pass that emits the
  // circuit with every group at its default: only the cost of an
  // admissible triple reads it, so it runs on the first such read, and its
  // tableau is kept.
  class Provisional {
   public:
    Provisional(size_t bit_groups, std::function<ProvisionalTableau()> full)
        : bit_groups_(bit_groups), full_(std::move(full)) {}
    // A tableau computed in full up front.
    explicit Provisional(const ProvisionalTableau &t)
        : bit_groups_(t.bit_groups), tableau_(t) {}
    size_t bit_groups() const { return bit_groups_; }
    const ProvisionalTableau &tableau() {
      if (!tableau_) tableau_ = full_();
      return *tableau_;
    }

   private:
    size_t bit_groups_;
    std::function<ProvisionalTableau()> full_;
    std::optional<ProvisionalTableau> tableau_;
  };
  // The tag of the inputs-only provisional pass.
  struct InputsOnly {};

  // PROV (read during the build only): the provisional tableau the
  // placement costs read, none without measured rates. With SOURCE, the
  // domain is built from the realized program (DomainSource).
  CompiledDomain(const D &d, const CompilePlan &plan,
                 const DomainSource *source, Provisional *prov = nullptr)
      : d_(d), plan_(plan), prov_(prov), source_(source) {
    build();
    source_ = nullptr;
    prov_ = nullptr;
  }
  // The domain as runtime file RT's sections under PREFIX hold it
  // (runtime_sections): no compile. ROLE is the party the load is for: a
  // verifier's (kVerifier) reads no prover-only section.
  struct FromState {};
  CompiledDomain(const D &d, const CompilePlan &plan, FromState,
                 const RuntimeFile &rt, const std::string &prefix,
                 RuntimeRole role)
      : d_(d), plan_(plan), from_state_(true), loaded_(true) {
    const RuntimeFile::Entry &e = rt.at(prefix + "state");
    const auto state = zstd_unpack(e.ptr(), e.size);
    if (!state)
      throw RuntimeFileError("runtime file: domain " + d_.name +
                             ": its state does not decompress");
    rt_ = &rt;
    rt_prefix_ = prefix;
    rt_role_ = role;
    ByteReader in(state->data(), state->size());
    StateIo<Elt> a(in);
    try {
      state_io(a);
    } catch (const CompileError &e) {
      throw RuntimeFileError("runtime file: domain " + d_.name + ": " +
                             e.what());
    }
    rt_ = nullptr;
    if (!in.done())
      throw RuntimeFileError("runtime file: domain " + d_.name +
                             ": its state does not read");
  }
  // The inputs-only provisional pass, under ProvisionalPass: every group at
  // its default, the inputs allocated and the tree laid out, then
  // bit_groups(); no circuit is emitted.
  CompiledDomain(const D &d, const CompilePlan &plan, InputsOnly)
      : d_(d), plan_(plan), inputs_only_(true) {
    build();
  }
  ProvisionalTableau provisional_tableau() const {
    size_t bit_groups = 0;
    if (tplan_->layout && tplan_->layout->bits >= 0)
      bit_groups = tplan_->layout->region[size_t(tplan_->layout->bits)].groups;
    ProvisionalTableau t{param_w_, block_enc_, tplan_->param->nq, param_nrow_,
                         bit_groups};
    if (tplan_->param->mode.polynomial()) {
      // Without a product the tableau has no operand rows yet: the first
      // triple's rows hold (k + 1) / 2 - r constraints.
      const size_t h = (tplan_->param->block + 1) / 2;
      t.wq = h > tplan_->param->r ? h - tplan_->param->r : 1;
      t.triple_committed = 2;
    }
    return t;
  }
  // The inputs-only pass's groups of the bit node's region (0 without one).
  size_t bit_groups() const { return bit_groups_; }
  // The compressions N triples' rows add to hashing one column of the
  // provisional tableau (its nrow elements of F::kBytes, Hash::kBlockSize
  // bytes a compression).
  size_t triple_hash_blocks(size_t n) const {
    if (!prov_) return 0;
    constexpr size_t b = Hash::kBlockSize;
    const size_t nrow = prov_->tableau().nrow;
    const size_t before = nrow * F::kBytes;
    const size_t after = (nrow + triple_rows(n)) * F::kBytes;
    return (after + b - 1) / b - (before + b - 1) / b;
  }
  // The quadratic rows N triples add to the provisional tableau: three per
  // row of w constraints its nq do not fill (0 without one); under the
  // polynomial opening test, two per row of its operand rows' constraints
  // (ProvisionalTableau::wq).
  size_t triple_rows(size_t n) const {
    if (!prov_ || prov_->tableau().w == 0) return 0;
    const ProvisionalTableau &t = prov_->tableau();
    const size_t w = t.wq != 0 ? t.wq : t.w, q = t.nq;
    return t.triple_committed * ((q + n + w - 1) / w - (q + w - 1) / w);
  }
  // The committed coordinates a quadratic triple costs, in units of
  // coord_bytes(): its three copies, or under the polynomial opening test
  // its two operand copies in rows of about half a row's constraints.
  double triple_coords() const { return polynomial_test() ? 4 : 3; }
  // Why the placement rule sends no check to quadratic triples under
  // DomainProfile::product_free.
  static constexpr const char *kProductFree =
      "the profile's commitment has no product constraint";
  // The front end's form (tree_zk.h's FrontEnd), from the profile.
  FrontEnd front_end() const {
    return FrontEnd{d_.p_.single_hand, d_.p_.product_free};
  }
  // The pads of the domain's GKR, and its product constraints on them (one
  // per layer; none with the single-hand sumcheck).
  size_t gkr_pads() const { return gkr_pad_size(*circ_, front_end()); }
  size_t layer_products() const {
    return front_end().single_hand ? 0 : circ_->nl;
  }
  // Whether the tableau runs the polynomial opening test
  // (DomainProfile::polynomial_test, read under a target).
  bool polynomial_test() const {
    return d_.p_.target.has_value() && d_.p_.polynomial_test;
  }

  std::optional<ir::DomainRealization> realization() const override {
    if (from_state_)
      fail("domain " + d_.name + " was loaded from a runtime file, which "
           "holds no realization record");
    ir::DomainRealization r;
    r.decisions = realization_bytes();
    if (gkr_) {
      r.circuit = compiler::circuit_record(d_.field(), *circ_, sched_packed_);
      if (r.circuit.empty()) return std::nullopt;
    }
    return r;
  }
  bool loaded() const override { return loaded_; }
  std::string misfit() const override { return misfit_; }
  // The domain's sections of a runtime file, zstd-coded, which a load
  // reads in place of compiling the domain: "state", what its prover and
  // verifier read (state_io), and with the single-hand sumcheck the GKR
  // indexes of its circuit ("gkr") and its link circuit ("link.gkr") in
  // their stored form (SingleHand::Index), each block its own section:
  // the shared block read by both parties, the prover block (NAME.prover)
  // by the prover.
  void runtime_sections(compiler::RuntimeFile &f,
                        const std::string &prefix) const override {
    std::vector<uint8_t> b;
    {
      StateIo<Elt> a(b);
      const_cast<CompiledDomain *>(this)->state_io(a);
    }
    f.add(prefix + "state", compiler::RuntimeRole::kBoth,
          compiler::zstd_pack(b));
    const auto index = [&](const std::string &name,
                           const typename SingleHand<F>::Index &ix) {
      f.add(prefix + name, compiler::RuntimeRole::kBoth,
            compiler::zstd_pack(ix.shared.data(), ix.shared.size()));
      f.add(prefix + name + ".prover", compiler::RuntimeRole::kProver,
            compiler::zstd_pack(ix.prover.data(), ix.prover.size()));
    };
    if (tplan_ != nullptr && tplan_->single != nullptr)
      index("gkr", *tplan_->single);
    if (link_circuit_ != nullptr && link_circuit_->ix != nullptr)
      index("link.gkr", *link_circuit_->ix);
  }

  // The GKR index of C stored in the runtime file being loaded (rt_,
  // runtime_sections), section NAME and, for a prover's load, NAME.prover;
  // its arrays are read in place.
  std::unique_ptr<typename SingleHand<F>::Index> stored_index(
      const Circuit<F> &c, const std::string &name) const {
    const auto block = [&](const std::string &n) {
      const RuntimeFile::Entry &e = rt_->at(rt_prefix_ + n);
      auto b = zstd_unpack(e.ptr(), e.size);
      if (!b)
        throw RuntimeFileError("runtime file: domain " + d_.name +
                               ": its section '" + n +
                               "' does not decompress");
      return std::move(*b);
    };
    AlignedBytes prover;
    if (rt_role_ != RuntimeRole::kVerifier) {
      prover = block(name + ".prover");
      if (prover.empty())
        throw RuntimeFileError("runtime file: domain " + d_.name +
                               ": its section '" + name +
                               ".prover' is empty");
    }
    auto ix = SingleHand<F>::view(c, block(name), std::move(prover));
    if (ix == nullptr)
      throw RuntimeFileError("runtime file: domain " + d_.name +
                             ": its GKR index '" + name +
                             "' does not fit its circuit");
    return ix;
  }

  // What the domain's prover and verifier read, as a runtime file holds it
  // (runtime_sections), written by a compiled domain or read back into one
  // (FromState), in this order: the circuit (final_circuit_record), the
  // layout, the tableau's parameters and the tree's inputs, the affine
  // rows (their operators by kind, op_table.h), the batches and their
  // kernels (BatchOperands::save), the link circuit, and the plan, report
  // and description the compile computed. A load then builds the tree plan
  // and the prefix test from them, as build() does.
  template <class A>
  void state_io(A &a) {
    const F &f = d_.field();
    const bool rd = a.reading();
    auto refuse = [&](const std::string &why) {
      throw RuntimeFileError("runtime file: domain " + d_.name + ": " + why);
    };
    // The circuit, read in place.
    if (rd) {
      size_t n = 0;
      const uint8_t *p = a.bytes_in_place(n);
      circ_ = compiler::circuit_of_final_record(f, p, n);
      if (circ_ == nullptr) refuse("its circuit does not read");
      circ_->set_optimizations(d_.p_.optimizations);
    } else {
      std::vector<uint8_t> rec = compiler::final_circuit_record(f, *circ_);
      if (rec.empty())
        fail("domain " + d_.name +
             ": its circuit does not fit a runtime file's record");
      a(rec);
    }
    // The layout and the tableau's parameters.
    a(gkr_, ncircuits_, slots_, cells_, link_cells_, link_begin_, link_n_,
      view_at_, filler_, tree_, word_bits_, run_begin_, run_end_,
      total_rows_, block_enc_, param_nw_, param_w_, param_N_, param_k_,
      param_nrow_, lig_, tree_opened_, tree_mode_);
    // The column round's grind (LigeroMode::grind_bits): its choice's, and
    // only under the evaluation test, so that a loaded prover writes, and a
    // loaded verifier checks, the compiled nonce.
    if (rd && (tree_mode_.grind_bits > kMaxGrindBits ||
               (tree_mode_.grind_bits != 0 && !tree_mode_.evaluation()) ||
               tree_mode_.grind_bits != (lig_ ? lig_->grind_bits : 0u)))
      refuse("its column round's grind is not its tableau's");
    TreeInputs ti;
    if (!rd) ti = tplan_->in;
    a(ti);
    // The affine rows, their operators once each.
    {
      OpTable<F> ops;
      std::vector<uint8_t> table;
      if (!rd) {
        for (const auto &r : rows_)
          for (const auto &t : r.terms)
            for (const auto &spec : t.chain) ops.add(spec);
        ops.save(table);
      }
      a(table);
      if (rd) {
        ByteReader tin(table);
        const auto &N = nodes();
        ops.load(f, tin,
                 {[&N](size_t id) { return N.at(id).n; },
                  [&N](size_t id) { return N.at(id).fobj; }});
      }
      size_t nrows = rows_.size();
      a(nrows);
      if (rd) rows_.assign(nrows, Rows{});
      for (Rows &r : rows_) {
        size_t nterms = r.terms.size();
        a(r.name, r.row0, r.n, nterms);
        if (rd) r.terms.assign(nterms, Flat{f.zero(), {}, 0, Flat::kCell});
        for (Flat &t : r.terms) {
          std::vector<size_t> chain;
          if (!rd)
            for (const auto &spec : t.chain) chain.push_back(ops.add(spec));
          a(t.scale, chain, t.id, t.src, t.at, t.in_n, t.konst);
          if (rd)
            for (size_t k : chain) t.chain.push_back(ops.at(k));
        }
      }
    }
    // The batches: their tables, then each one's kernel and its plan. The
    // operands a load reads take the words its tables hold.
    {
      a(btables_);
      size_t nb = bplan_.size();
      a(nb);
      if (rd) {
        if (btables_.size() != nb) refuse("its batches' tables");
        bplan_.assign(nb, BatchPlan{});
        state_kernels_.clear();
      }
      for (BatchPlan &b : bplan_) {
        std::vector<uint8_t> ops;
        unsigned width = 0;
        bool bit_phase = false, linear_terminal = false, points = false,
             selector_free = false;
        if (!rd) {
          const BatchKernel<F, Hash> &k = *b.kernel;
          k.operands()->save(ops);
          width = k.width();
          bit_phase = k.bit_phase();
          linear_terminal = k.linear_terminal();
          points = k.coordinate_points();
          selector_free = k.selector_free();
        }
        a(ops, width, bit_phase, linear_terminal, points, selector_free);
        a(b.name, b.pad_input, b.work);
        if (rd) {
          ByteReader oin(ops);
          auto operands = load_operands(f, oin);
          if (!oin.done()) refuse("batch '" + b.name + "' does not read");
          size_t words = 0;
          for (size_t id : btables_[size_t(&b - bplan_.data())]) {
            if (id == BatchSpace::kRun ? word_bits_ == 0
                                       : id >= nodes().size())
              refuse("batch '" + b.name + "' reads a table the system lacks");
            words += id == BatchSpace::kRun
                         ? (run_end_ - run_begin_ + word_bits_ - 1) / word_bits_
                         : nodes()[id].n;
          }
          if (operands->words() != words)
            refuse("batch '" + b.name + "' reads " +
                   std::to_string(operands->words()) +
                   " words, its tables hold " + std::to_string(words));
          auto kernel = std::make_shared<BatchKernel<F, Hash>>(
              f, std::move(operands), width, bit_phase, linear_terminal);
          kernel->set_coordinate_points(points);
          kernel->set_selector_free(selector_free);
          b.kernel = kernel.get();
          state_kernels_.push_back(std::move(kernel));
        }
      }
    }
    // The link circuit.
    {
      bool link = link_circuit_ != nullptr;
      a(link);
      if (link) {
        if (rd) link_circuit_ = std::make_unique<LinkCircuit>();
        LinkCircuit &k = *link_circuit_;
        if (rd) {
          size_t n = 0;
          const uint8_t *p = a.bytes_in_place(n);
          k.c = compiler::circuit_of_final_record(f, p, n);
          if (k.c == nullptr) refuse("its link circuit does not read");
        } else {
          std::vector<uint8_t> rec = compiler::final_circuit_record(f, *k.c);
          a(rec);
        }
        a(k.input, k.pad_input, k.pads);
        if (rd) {
          bool inputs = k.input.size() == k.c->ninputs;
          k.input.each([&](size_t i, uint32_t in, size_t n, int32_t step) {
            inputs = inputs && (in == kNoIndex ? i + n <= k.c->npub_in
                                               : i >= k.c->npub_in &&
                                                     (step == 1 || n == 1) &&
                                                     in >= circ_->npub_in &&
                                                     in + n <= circ_->ninputs);
          });
          if (!inputs) refuse("its link circuit's inputs");
          k.ix = stored_index(*k.c, "link.gkr");
        }
      }
    }
    // The link in the exponent's spec (LinkSpec), by its recipe.
    {
      bool has = !rd && link() != nullptr;
      a(has);
      if (has) {
        compiler::RecipeTables t;
        std::vector<uint8_t> rb;
        if (!rd) {
          if (link()->recipe == nullptr)
            fail("domain " + d_.name + ": its link in the exponent has no "
                 "recipe, so a runtime file cannot hold it");
          compiler::save_recipe(rb, *link()->recipe, t);
        }
        a(rb);
        if (rd) {
          ByteReader rin(rb);
          const auto r = std::dynamic_pointer_cast<const LinkRecipeBase<F>>(
              compiler::load_recipe<F>(f, rin, t));
          if (r == nullptr || !rin.done())
            refuse("its link in the exponent does not read");
          link_spec_ = r->spec(compiler::RecipeEnv{nullptr, SIZE_MAX, &nodes()});
        }
      }
    }
    // The range requests the prover checks (unmet_range), their affine
    // values' operators in a table of their own.
    {
      compiler::RecipeTables t;
      const auto &N = nodes();
      t.node_n = [&N](size_t id) { return N.at(id).n; };
      t.node_field = [&N](size_t id) { return N.at(id).fobj; };
      std::vector<uint8_t> table, body;
      if (!rd) {
        std::vector<RangeCheck> rc = range_checks();
        compiler::RecipeIo<F> io(body, t, f);
        io(rc);
        t.ops(f).save(table);
      }
      a(table, body);
      if (rd) {
        ByteReader tin(table);
        t.ops(f).load(f, tin,
                      {[&N](size_t id) { return N.at(id).n; },
                       [&N](size_t id) { return N.at(id).fobj; }});
        if (!tin.done()) refuse("its range requests' operators do not read");
        ByteReader bin(body);
        compiler::RecipeIo<F> io(bin, t, f);
        io(range_checks_);
        if (!bin.done()) refuse("its range requests do not read");
      }
    }
    // What the compile computed for the plan export and the report. The
    // description feeds the system digest alone, which the file's header
    // holds, so the state keeps none.
    if (!rd) {
      state_plan_ = plan();
      state_report_ = report();
    }
    a(state_plan_, state_report_);
    if (!rd) {
      state_plan_ = {};
      state_report_.clear();
      return;
    }
    if (!a.ok()) refuse("its state does not read");
    if (const std::string why =
            ti.malformed(tree_, circ_->ninputs, circ_->npub_in);
        !why.empty())
      refuse(why);
    filler_.each([&](size_t, uint32_t at, size_t n, int32_t step) {
      if ((step != 1 && n != 1) || at < circ_->npub_in ||
          at + n > circ_->ninputs)
        refuse("its alignment inputs");
    });
    // The tree plan, as build() lays it out, with the stored GKR index.
    std::unique_ptr<typename SingleHand<F>::Index> single;
    if (front_end().single_hand && gkr_) single = stored_index(*circ_, "gkr");
    tplan_ = std::make_unique<TreePlan<F, Hash>>(
        f, *circ_, tree_, std::move(ti), d_.p_.rate, tree_opened_, block_enc_,
        tree_mode_, d_.p_.unpacked_s0, gkr_, front_end(), std::move(single));
    place_link();
    subfield_ = PrefixSubfieldTest<F, Hash>(tplan_->prefix_rows(),
                                            tplan_->layout->prefix,
                                            tplan_->layout->nflat);
    place_batches();
    tplan_->route(extra_nodes());
  }

  const uint8_t *circuit_id() const override { return circ_->id; }
  std::string gkr_certificate() const override {
    if (gkr_cert_ == nullptr) return "";
    const std::string why = gkr_cert_->mismatch(*circ_, d_.field());
    if (!why.empty())
      fail("the GKR certificate of domain " + d_.name +
           " does not describe its circuit: " + why);
    return gkr_cert_->text(d_.field());
  }
  // The link circuit's certificate text ("" without a link circuit);
  // build_link_circuit checked that it describes the circuit.
  std::string link_gkr_certificate() const override {
    if (link_circuit_ == nullptr || link_circuit_->cert == nullptr) return "";
    return link_circuit_->cert->text(d_.field());
  }

  // The domain's V2 proof format as data (compiler/v2_export.h). It reads
  // the compile's GKR certificate, which a runtime file does not hold: a
  // domain loaded from one refuses.
  V2DomainRecord v2_record() const override {
    if (from_state_)
      throw std::runtime_error(
          "v2 record: domain " + d_.name +
          " was loaded from a runtime file; the record needs the system "
          "compiled");
    std::vector<const compiler::MaskedFieldSkip<F> *> skips;
    for (const auto &bp : bplan_) skips.push_back(&bp.kernel->skip());
    compiler::V2LinkCircuit<F, Hash> lc;
    if (link_circuit_) {
      lc.c = link_circuit_->c.get();
      lc.ix = link_circuit_->ix.get();
      lc.pad_L = link_circuit_->pad_L;
      lc.cert = link_circuit_->cert.get();
    }
    return compiler::v2_domain_record(plan(), *circ_, *tplan_,
                                      prefix_term(), d_.field(),
                                      gkr_cert_.get(), skips,
                                      link_circuit_ ? &lc : nullptr);
  }

  const void *gkr_emit_walk() const override {
    return gkr_cert_ != nullptr ? walk_.get() : nullptr;
  }
  const void *gkr_cert_data() const override { return gkr_cert_.get(); }
  const void *link_gkr_cert() const override {
    return link_circuit_ != nullptr ? link_circuit_->cert.get() : nullptr;
  }
  const void *link_tree_logs() const override {
    return link_circuit_ != nullptr ? &link_circuit_->logs : nullptr;
  }
  size_t gkr_inputs() const override {
    return circ_ != nullptr ? circ_->ninputs : 0;
  }

  std::vector<size_t> views_read() const override {
    std::vector<size_t> out;
    for (const auto &[id, at] : view_at_) out.push_back(id);
    return out;
  }
  // At the commitment fill_cells reads the cells, the link's inputs and
  // the bit views. After the last phase: fill_public its slots,
  // batch_publics the kernels' public values, batch_words the tables that
  // are no cells, extra() its rows' public terms and every operator's
  // dependencies, unmet_range its requests' terms (odd characteristic),
  // and the link's step the binary domain's pads (LinkSpec::pad_bits).
  void prover_reads(std::vector<size_t> &commit,
                    std::vector<size_t> &after) const override {
    for (const auto &[id, at] : cells_) commit.push_back(id);
    for (const auto &[id, at] : link_cells_) commit.push_back(id);
    for (const auto &[id, at] : view_at_) commit.push_back(id);
    for (const auto &s : slots_)
      if (!s.msg) after.push_back(s.id);
    for (const auto &r : rows_)
      for (const auto &t : r.terms) {
        if (t.src == Flat::kPublic) after.push_back(t.id);
        for (const auto &spec : t.chain)
          after.insert(after.end(), spec->deps.begin(), spec->deps.end());
      }
    for (size_t i = 0; i < bplan_.size(); ++i) {
      for (size_t id : bplan_[i].kernel->public_nodes())
        if (id != SIZE_MAX) after.push_back(id);
      for (size_t id : btables_[i])
        if (id != BatchSpace::kRun && !cells_.count(id)) after.push_back(id);
    }
    if constexpr (!F::kCharacteristicTwo) {
      const std::vector<RangeCheck> computed =
          from_state_ ? std::vector<RangeCheck>() : range_checks();
      for (const auto &r : from_state_ ? range_checks_ : computed)
        for (size_t d : r.v.deps()) after.push_back(d);
    } else if (link_circuit_ != nullptr) {
      for (size_t id = 0; id < nodes().size(); ++id)
        if (nodes()[id].domain == d_.index &&
            nodes()[id].kind == Kind::kPad)
          after.push_back(id);
    }
  }
  std::vector<size_t> batch_message_bytes() const override {
    std::vector<size_t> out;
    for (const auto &b : bplan_)
      out.push_back(b.kernel->message_elts() * F::kBytes);
    return out;
  }
  // As DomainProver::write writes the section and DomainVerifier::read
  // takes it: the batches' messages, the link's (mu, then the masked
  // quotient bits), the link circuit's sumcheck messages, then the
  // ZkProof of the verifier's shape.
  DomainProofLayout proof_layout() const override {
    DomainProofLayout l;
    for (size_t b : batch_message_bytes()) l.batch += b;
    if (const LinkSpec<F> *L = link())
      l.link = F::kBytes + L->shape.advice_bytes();
    if (const auto *lt = link_circuit())
      l.link_gkr = SingleHand<F>::message_size(*lt->c) * F::kBytes;
    const auto &tp = tree_plan();
    l.zk = ZkProof<F, Hash>::layout(circuit(), *tp.param, tp.packed_m(),
                                    tp.root_m(),
                                    tp.fe.single_hand && tp.gkr);
    return l;
  }

  // A batched relation as compiled: its kernel, the circuit input and the
  // witness coordinate of its pad 0, and the witness coordinate of every
  // table word.
  struct BatchPlan {
    std::string name;
    const BatchKernel<F, Hash> *kernel;
    size_t pad_input;
    size_t pad_coord = 0;
    IndexMap word_at;
    int table_node = 0;  // the packing-tree node of its tables
    // Its counted work (op_counts.h; zero for a declared batch).
    OpCounts work = {};
  };
  using BatchRows = typename BatchKernel<F, Hash>::Rows;
  const std::vector<BatchPlan> &batches() const { return bplan_; }
  size_t npub() const { return circ_->npub_in; }
  // The domain's link in the exponent as its odd side (mac.h's link), or
  // null: its uncommitted inputs are the circuit inputs [link_begin(),
  // link_begin() + link_n()), among the public ones, and its mask the
  // circuit input link_mask_input().
  const LinkSpec<F> *link() const {
    return from_state_ ? link_spec_.get() : d_.link_.get();
  }
  size_t link_begin() const { return link_begin_; }
  size_t link_n() const { return link_n_; }
  size_t link_mask_input() const { return cells_.at(link()->mask); }
  // The circuit of the link in the exponent whose binary side the domain
  // is (LinkTree; link::link_tree), or null: a second GKR instance of the
  // domain, run by the single-hand sumcheck on the link's odd domain's GKR
  // branch (DomainProver::link_tree_prove). C is the circuit (input 0 the
  // constant one, then Shape::publics public inputs, then the shared bits,
  // the mask's bits and the one-time-pad bits) and IX its index. INPUT[i]
  // is the domain's circuit input that the link circuit's private input i
  // reads and INPUT_L[i] its L position, each kNoIndex for a public one. Its
  // PADS pads (SingleHand's layout) are the domain's circuit inputs from
  // PAD_INPUT on, committed cells of the root at the L positions from PAD_L
  // on.
  // CERT is its translation-validation certificate and LOGS per tree what
  // link::link_tree built (the GKR export's linkTree records,
  // emit_export.h).
  struct LinkCircuit {
    std::unique_ptr<Circuit<F>> c;
    std::unique_ptr<typename SingleHand<F>::Index> ix;
    std::unique_ptr<GkrCertificate<F>> cert;
    std::vector<link::TreeLog> logs;
    IndexMap input;
    IndexMap input_L;
    size_t pad_input = 0, pads = 0, pad_L = 0;
    // The sumcheck's rounds, summed over the layers.
    size_t rounds() const {
      size_t n = 0;
      for (size_t ly = 0; ly < c->nl; ++ly) n += c->l[ly].logw;
      return n;
    }
  };
  const LinkCircuit *link_circuit() const { return link_circuit_.get(); }
  // The link circuit's pads into P (LinkCircuit::pads): per layer the
  // rounds' pads, p_A and p_B uniform, p_AB their product and p_D uniform
  // (SingleHand's layout, as tree_zk.h's fill_pad).
  void fill_link_pads(Elt *p, RandomEngine &rng) const {
    using SH = SingleHand<F>;
    const F &f = d_.field();
    const Circuit<F> &c = *link_circuit_->c;
    for (size_t i = 0; i < c.nl; ++i) {
      const size_t logw = c.l[i].logw;
      for (size_t j = 0; j < SH::pad_ab(logw); ++j) p[j] = rng.elt(f);
      p[SH::pad_ab(logw)] = f.mulf(p[SH::pad_a(logw)], p[SH::pad_b(logw)]);
      p[SH::pad_d(logw)] = rng.elt(f);
      p += SH::pads(logw);
    }
  }
  // The batch's table words as a view (TableWords): a cell's at its cells
  // in IN, the prover's circuit inputs, which commit filled (words stored
  // as their bits read packed); another node's in V; the run's groups from
  // its bits in IN. The view reads IN and V in place, so both outlive the
  // batch's reduction.
  TableWords<F> batch_words(const BatchPlan &b, const ValueStore<S> &v,
                            const Elt *in) const {
    using Segment = typename TableWords<F>::Segment;
    const size_t W = word_bits_;
    std::vector<Segment> seg;
    for (size_t id : btables_[size_t(&b - bplan_.data())]) {
      if (id == BatchSpace::kRun) {
        if constexpr (!F::kCharacteristicTwo) continue;
        seg.push_back({nullptr, &in[run_begin_],
                       (run_end_ - run_begin_ + W - 1) / W});
        continue;
      }
      if (const auto c = cells_.find(id); c != cells_.end()) {
        seg.push_back({&in[c->second], nullptr, nodes()[id].n});
        continue;
      }
      const std::vector<Elt> &x = v.template get<F>(id);
      seg.push_back({x.data(), nullptr, x.size()});
    }
    return TableWords<F>(d_.field(), unsigned(W), std::move(seg));
  }
  // The public values batch B's operands read, by its spaces.
  BatchPublics<F> batch_publics(const BatchPlan &b,
                                const ValueStore<S> &v) const {
    BatchPublics<F> pub;
    for (size_t id : b.kernel->public_nodes())
      pub.values.push_back(id == SIZE_MAX ? nullptr
                                          : &v.template get<F>(id));
    return pub;
  }

  // The domain's description, for the system digest of its compile. A
  // domain read from a runtime file has none: the file's header holds the
  // digest.
  void describe(std::vector<uint8_t> &out) const override {
    if (from_state_)
      throw std::logic_error("domain " + d_.name +
                             ": a domain read from a runtime file keeps no "
                             "description (the file holds the system "
                             "digest)");
    put_str(out, d_.name);
    put_str(out, d_.p_.field_name);
    put_u64(out, d_.p_.rate);
    if (d_.p_.single_hand) put_str(out, "gkr.single_hand");
    if (d_.p_.product_free) put_str(out, "commitment.product_free");
    if (d_.p_.selector_free) put_str(out, "batch.selector_free");
    if (link_circuit_) {
      put_str(out, "exponent_link.circuit");
      out.insert(out.end(), link_circuit_->c->id,
                 link_circuit_->c->id + Hash::kDigestSize);
      put_u64(out, link_circuit_->pad_input);
    }
    if (lig_) {
      // The chosen parameters: the target (whole bits, then its half bits
      // when it has a half, then the fallback), block_enc, t and the
      // masking.
      put_str(out, "ligero.target");
      put_u64(out, d_.p_.target_half() / 2);
      if (d_.p_.target_half() % 2 != 0) {
        put_str(out, "ligero.target_half_bits");
        put_u64(out, d_.p_.target_half());
      }
      if (d_.p_.target && compiler::target_names_fallback(*d_.p_.target)) {
        put_str(out, "ligero.target_own_round_fallback");
        put_u64(out, d_.p_.target->own_round_fallback);
      }
      if (d_.p_.target && d_.p_.target->set_num != 0) {
        put_str(out, "ligero.target_set_num");
        put_u64(out, d_.p_.target->set_num);
      }
      if (lig_->fallback) {
        put_str(out, "ligero.target_fallback");
        put_u64(out, lig_->goal_num);
      }
      // The strengthening policy, where it departs from the default that
      // allows everything.
      if (d_.p_.min_skip_width > 1) {
        put_str(out, "round-target.policy");
        put_u64(out, d_.p_.min_skip_width);
      }
      put_u64(out, block_enc_);
      if (lig_->masking == LigeroMasking::kPolynomial) {
        // The polynomial opening test: the row dimension (block_enc is
        // k + N), the opened columns, the batching degree, the cutoff, the
        // bound on the systems and the repetitions.
        put_str(out, "ligero.polynomial_test");
        put_u64(out, lig_->k);
        put_u64(out, lig_->t);
        put_u64(out, lig_->s);
        put_u64(out, lig_->A);
        put_u64(out, lig_->l);
        put_u64(out, lig_->reps);
        // The evaluation test, and its column round's grind.
        if (lig_->evaluation) put_str(out, "ligero.evaluation_test");
        if (lig_->grind_bits != 0) {
          put_str(out, "ligero.column_grind");
          put_u64(out, lig_->grind_bits);
        }
        // Its leaves, when the search ranged over the inverse rates
        // (block_enc - k: the profile's rate no longer fixes them).
        if (d_.p_.rate_max > d_.p_.rate) {
          put_str(out, "ligero.leaves");
          put_u64(out, lig_->N);
        }
      } else {
        put_str(out, "ligero.list_radius");
        put_u64(out, lig_->t);
        put_u64(out, lig_->masking == LigeroMasking::kSplit ? 1 : 0);
        if (lig_->reps > 1) {
          put_str(out, "ligero.ldt_reps");
          put_u64(out, lig_->reps);
        }
      }
      // The leaves' salt length, when it is not two digests.
      if (d_.p_.leaf_salt_bytes != 0) {
        put_str(out, "ligero.leaf_salt_bytes");
        put_u64(out, d_.p_.leaf_salt_bytes);
      }
    } else {
      put_u64(out, d_.p_.nreq);
      put_u64(out, block_enc_);
      if (d_.p_.list_radius) {
        put_str(out, "ligero.list_radius");
        put_u64(out, d_.p_.t);
        put_u64(out, d_.p_.masking == LigeroMasking::kSplit ? 1 : 0);
      }
    }
    // A domain without GKR says so; its id is that of the layerless
    // circuit, which describes the inputs.
    if (!gkr_) put_str(out, "no-gkr");
    out.insert(out.end(), circ_->id, circ_->id + Hash::kDigestSize);
    put_u64(out, circ_->extension_packing ? 1 : 0);
    put_u64(out, subfield_.rows());
    if (tplan_->layout->nflat > 0) {
      put_str(out, "unpacked-s0");
      put_u64(out, tplan_->layout->nflat);
    }
    if (!legacy_tree()) {
      // A tree other than GF(2) < S0 < K: its nodes and edges.
      put_str(out, "packing-tree");
      put_u64(out, tree_.d_max);
      put_u64(out, tree_.nodes.size());
      for (const auto &nd : tree_.nodes) {
        put_u64(out, nd.degree);
        put_u64(out, size_t(nd.parent + 1));
        put_u64(out, tplan_->layout->region[&nd - tree_.nodes.data()].n);
      }
    }
    if (!tplan_->layout->views.empty()) {
      // Composed bit views: per word degree D, the basis change P from the
      // tower bits to the canonical bits (row l: tower bits m with canonical
      // coordinate l), then each view's first group, word and degree.
      put_str(out, "bit-views-composed");
      put_u64(out, tplan_->layout->bases.size());
      for (const auto &[D, cb] : tplan_->layout->bases) {
        put_u64(out, D);
        for (uint64_t row : cb.P) put_u64(out, row);
      }
      put_u64(out, tplan_->layout->views.size());
      for (const auto &v : tplan_->layout->views) {
        put_u64(out, v.group);
        put_u64(out, v.target);
        put_u64(out, v.degree);
      }
    }
    put_u64(out, circ_->input_products.size());
    for (const auto &q : circ_->input_products)
      for (size_t x : q) put_u64(out, x);
    // Every list is length-prefixed, so the description is injective.
    put_u64(out, rows_.size());
    for (const auto &r : rows_) {
      put_str(out, r.name);
      put_u64(out, r.n);
      put_u64(out, r.terms.size());
      for (const auto &t : r.terms) {
        uint8_t b[F::kBytes];
        d_.field().to_bytes_field(b, t.scale);
        out.insert(out.end(), b, b + F::kBytes);
        put_u64(out, t.id);
        put_u64(out, t.src);
        put_u64(out, t.src == Flat::kCell ? tplan_->layout->legacy_coord(t.at)
                                          : t.at);
        put_u64(out, t.in_n);
        put_u64(out, t.chain.size());
        for (const auto &op : t.chain) {
          put_str(out, op->name);
          put_u64(out, op->rows);
          put_u64(out, op->cols);
          put_u64(out, op->params.size());
          out.insert(out.end(), op->params.begin(), op->params.end());
          put_u64(out, op->deps.size());
          for (size_t x : op->deps) put_u64(out, x);
        }
        // A predicate's constants (src kConst marks the term).
        for (const auto &c : t.konst) {
          d_.field().to_bytes_field(b, c);
          out.insert(out.end(), b, b + F::kBytes);
        }
      }
    }
    put_u64(out, d_.bound_.size());
    for (const auto &[x, view] : d_.bound_) {
      put_u64(out, x);
      const auto e = d_.describe_lin(view);
      put_u64(out, e.size());
      out.insert(out.end(), e.begin(), e.end());
    }
    // Predicates are described below, with their placements.
    put_u64(out, d_.circuits_.size() - d_.preds_.size());
    for (const auto &c : d_.circuits_) {
      if (c.pred >= 0) continue;
      put_str(out, c.name);
      put_u64(out, c.reads.size());
      for (size_t r : c.reads) put_u64(out, r);
    }
    put_u64(out, bplan_.size());
    for (size_t i = 0; i < bplan_.size(); ++i) {
      put_str(out, bplan_[i].name);
      put_u64(out, btables_[i].size());
      for (size_t t : btables_[i]) put_u64(out, t);
      put_u64(out, bplan_[i].pad_input);
      bplan_[i].kernel->describe(out);
    }
    if (!d_.preds_.empty()) {
      // Each predicate: name, kind, placement and expression.
      put_str(out, "predicates");
      put_u64(out, d_.preds_.size());
      for (size_t k = 0; k < d_.preds_.size(); ++k) {
        const auto &p = d_.preds_[k];
        put_str(out, p.name);
        put_u64(out, p.truth ? 1 : 0);
        put_u64(out, uint64_t(pplan_[k].where));
        describe_expr<F>(
            p.e, [this](const Lin<F> &l) { return d_.describe_lin(l); }, out);
      }
    }
  }

  // The target the tableau was planned at, in bits: the profile's, or a
  // fallback's -log2(GOAL_NUM/|K|).
  double planned_bits() const {
    if (lig_->goal_num == 0 && d_.p_.target && d_.p_.target->set_num != 0)
      return d_.round_goal().bits();
    if (lig_->goal_num == 0) return double(lig_->half) / 2;
    return compiler::field_order(d_.field()).log2() -
           std::log2(double(lig_->goal_num));
  }
  std::string report() const override {
    if (from_state_) return state_report_;
    std::ostringstream o;
    const size_t nw = circ_->ninputs - circ_->npub_in;
    // The circuit's wires (every layer's inputs) and quad terms, and the
    // first bytes of its id: equal ids are equal circuits.
    size_t wires = 0;
    for (const auto &layer : circ_->l) wires += layer.nw;
    char idhex[17];
    for (size_t i = 0; i < 8; ++i)
      std::snprintf(idhex + 2 * i, 3, "%02x", circ_->id[i]);
    o << "domain " << d_.name << " (" << d_.p_.field_name << ")\n"
      << "  circuit: " << (gkr_ ? "" : "none (no circuit constraint, no GKR) ")
      << "ninputs=" << circ_->ninputs << " public=" << circ_->npub_in
      << " committed=" << nw << " subfield="
      << (circ_->subfield_boundary > circ_->npub_in
              ? circ_->subfield_boundary - circ_->npub_in
              : 0);
    if (d_.link_)
      o << " link_inputs=" << link_n_ << " (uncommitted, at " << link_begin_
        << ", among the public inputs)";
    if (link_circuit_)
      o << " link_circuit_inputs=" << link_circuit_->c->ninputs
        << " link_circuit_public=" << link_circuit_->c->npub_in
        << " link_circuit_layers=" << link_circuit_->c->nl
        << " link_circuit_rounds=" << link_circuit_->rounds()
        << " link_circuit_pads=" << link_circuit_->pads
        << " link_circuit_terms=" << link_circuit_->c->nterms();
    o << " layers=" << circ_->nl
      << " gkr_pads=" << gkr_pads() << " wires=" << wires
      << " quad_terms=" << circ_->nterms() << " id=" << idhex
      << "\n  ligero: rate=" << d_.p_.rate << " nreq="
      << (lig_ ? lig_->t : d_.p_.nreq) << " block_enc=" << block_enc_
      << " nw=" << param_nw_ << " nq="
      << (tplan_ ? tplan_->nq
                 : ZkCommon<F>::num_quadratic(*circ_) - circ_->nl +
                       layer_products())
      << "\n";
    if (list_radius()) {
      const size_t t = lig_ ? lig_->t : d_.p_.t;
      const LigeroMasking m = lig_ ? lig_->masking : d_.p_.masking;
      o << "  ligero list radius: (N, k)=(" << param_N_ << ", " << param_k_
        << ") t=" << t << " r=" << t << " masking="
        << (m == LigeroMasking::kSplit
                ? "split"
                : m == LigeroMasking::kPolynomial ? "polynomial" : "untested")
        << " rows=" << param_nrow_ << " w=" << param_w_;
      if (lig_ && lig_->reps > 1) o << " ldt_reps=" << lig_->reps;
      o << "\n";
    }
    if (lig_) {
      char buf[320];
      if (lig_->masking == LigeroMasking::kPolynomial && lig_->evaluation)
        std::snprintf(buf, sizeof(buf),
                      "  ligero choice: target 2^-%g polynomial test, the "
                      "evaluation test s=%zu cutoff=%zu rounds -log2: "
                      "batching %.3f gamma and constraint %.3f rho %.3f "
                      "sumcheck %.3f x %zu (cube %zu, first challenge %s) "
                      "column %.3f (grind %u)\n",
                      planned_bits(), lig_->s, lig_->A, lig_->commit,
                      lig_->test, lig_->test + 1, lig_->test,
                      lig_->eval_rounds, lig_->k - lig_->t,
                      lig_->eval_first_restricted ? "in K without 1" : "in K",
                      lig_->column, lig_->grind_bits);
      else if (lig_->masking == LigeroMasking::kPolynomial)
        std::snprintf(buf, sizeof(buf),
                      "  ligero choice: target 2^-%g polynomial test s=%zu "
                      "cutoff=%zu systems=%zu rounds -log2: batching %.3f "
                      "constraint %.3f column %.3f\n",
                      planned_bits(), lig_->s, lig_->A, lig_->l, lig_->commit,
                      lig_->test, lig_->column);
      else
        std::snprintf(buf, sizeof(buf),
                      "  ligero choice: target 2^-%g A=%zu a=%zu l=%zu rounds "
                      "-log2: commit %.3f test %.3f column %.3f\n",
                      planned_bits(), lig_->A, lig_->a, lig_->l, lig_->commit,
                      lig_->test, lig_->column);
      o << buf;
      if (lig_->fallback) {
        std::snprintf(buf, sizeof(buf),
                      "  ligero target fallback: the profile's 2^-%g is out "
                      "of reach (largest own round 2^-%.3f); planned at "
                      "2^-%g\n",
                      double(d_.p_.target_half()) / 2, lig_->ip_bits,
                      planned_bits());
        o << buf;
      }
      // At the V2 parameters: the strengthening policy, and (report only)
      // the highest target the domain reaches under it.
      if (d_.p_.single_hand || d_.p_.product_free) {
        const Reach r = reach();
        o << "  strengthening policy: " << policy_str()
          << "; highest per-round target reachable under it: 2^-"
          << double(r.half) / 2 << ", bound by " << r.round << " (" << r.num
          << (r.restricted ? "/(|K| - 1))\n" : "/|K|)\n");
      }
      if (lig_->masking != LigeroMasking::kPolynomial)
        o << "  ligero certificate: B=" << lig_->cert.count << " "
          << lig_->cert.name() << "\n";
      // The domain's own rounds besides Ligero's, each on its own.
      const OwnRounds own = own_rounds();
      const double lq = compiler::field_order(d_.field()).log2();
      auto b = [&](double num) { return lq - std::log2(num); };
      std::snprintf(buf, sizeof(buf),
                    "  own rounds -log2: batches %.3f gkr %.3f "
                    "combinations %.3f",
                    own.batches ? b(double(own.batches)) : INFINITY,
                    own.gkr ? b(double(own.gkr)) : INFINITY,
                    own.combinations ? b(double(own.combinations)) : INFINITY);
      o << buf;
      for (const auto &[ph, num] : own.phases) {
        std::snprintf(buf, sizeof(buf), " phase%zu %.3f", ph,
                      b(double(num)));
        o << buf;
      }
      o << "\n";
      // At the V2 parameters, every round with its count and its error
      // num/|K| + nonzero/(|K| - 1).
      if (d_.p_.single_hand || d_.p_.product_free) {
        o << "  own rounds list:";
        for (const auto &x : own.rounds())
          o << " " << x.name << " x" << x.count << " " << bound_str(x.num)
            << "+" << x.nonzero << "nz";
        o << "\n";
      }
      // The evaluation test's rounds between the batching and the columns,
      // in the same form.
      if (const auto opening = opening_rounds(*lig_); !opening.empty()) {
        o << "  opening rounds list:";
        for (const auto &x : opening)
          o << " " << x.name << " x" << x.count << " " << bound_str(x.num)
            << "+" << x.nonzero << "nz";
        o << "\n";
      }
      // At the V2 parameters under a round target the compiler strengthens
      // to: its numerator and
      // each choice (the batches' widths and point forms, the challenges'
      // draws, the MACs' key forms).
      if (const auto budget = round_budget();
          budget && (d_.p_.single_hand || d_.p_.product_free)) {
        o << "  round target: " << d_.round_goal().str() << ", "
          << *budget << "/|K|;";
        for (const auto &bp : bplan_)
          o << " batch " << bp.name << " width " << bp.kernel->shape().width
            << (bp.kernel->coordinate_points() ? " (point by coordinates)"
                                               : "")
            << ";";
        for (const auto &c : plan_.charges)
          if (c.field == d_.field_id && c.fobj == d_.fobj)
            o << " " << c.label << " " << bound_str(c.exact) << ";";
        for (const auto &[ph, w] : plan_.phase_grind)
          o << " phase " << ph << " ground " << w << " bits;";
        for (const auto &mk : plan_.mac_keys)
          if (mk.domain == d_.name)
            o << " MAC " << mk.name << " "
              << (mk.independent ? "independent keys" : "powers of one key")
              << ";";
        o << "\n";
      }
    }
    o
      << "  constraints: circuit=" << ncircuits_
      << " late_bit_checks=" << late_bits_
      << " cell_bit_checks=" << cell_bit_checks_
      << " batch_bit_checks=" << batch_bit_checks_
      << " derived_bit_checks=" << derived_bit_checks_
      << " affine_rows=" << total_rows_
      << " quadratic=" << circ_->input_products.size() << " (bit checks "
      << bit_products_ << ")\n";
    if (!tree_.nodes[0].children.empty()) {
      const auto &l = *tplan_->layout;
      size_t sub_n = 0, words = 0, deg = 0;
      for (int c : tree_.nodes[0].children) {
        sub_n += l.region[size_t(c)].n;
        words += l.region[size_t(c)].groups;
        deg = l.stages[size_t(c)].d;
      }
      const size_t npacked = l.bits >= 0 ? l.region[size_t(l.bits)].words : 0;
      o << "  packing: packed_bits=" << packed_bits_ << " (" << npacked
        << " words committed, " << packed_zero_bits_
        << " zero) bit_views=" << view_words_ << " words (aliased)"
        << " alignment=" << filler_.size();
      if (l.nflat > 0)
        o << "; unpacked: " << l.nflat
          << " subfield coordinates, one per cell (DomainProfile::unpacked_s0)";
      else
        o << "; relative: " << sub_n << " subfield coordinates in " << words
          << " words of degree " << deg;
      o << "; " << subfield_.report() << "\n";
      o << tree_report();
    } else {
      o << "  packing: none (no subfield cells)\n";
    }
    for (const auto &[x, note] : d_.bound_note_)
      o << "  " << nodes()[x].name << ": no cell; view " << note << "\n";
    // Each check group: its target, why, and the candidates' costs when the
    // placement rule weighed them; predicates merged into one group, once.
    for (size_t k = 0; k < d_.preds_.size(); ++k) {
      const PredPlan &pp = pplan_[k];
      const Group *g = pp.group >= 0 ? &groups_[size_t(pp.group)] : nullptr;
      if (g != nullptr && g->preds.size() > 1) {
        if (g->preds[0] != k) continue;
        o << "  assert_zero group '" << d_.preds_[k].name << "' ("
          << g->preds.size() << " predicates, "
          << batch_eval_name(g->eval) << ", degree "
          << g->degree << ") n=" << g->n << ": "
          << placement_name(g->choice.where) << " (" << pp.why;
        if (!pp.costs.empty()) o << "; " << pp.costs;
        o << ")\n";
      } else {
        o << "  " << (d_.preds_[k].truth ? "assert_true" : "assert_zero")
          << " '" << d_.preds_[k].name << "' n=" << d_.preds_[k].e->n << ": "
          << placement_name(pp.where) << " (" << pp.why;
        if (!pp.costs.empty()) o << "; " << pp.costs;
        o << ")\n";
      }
      if (g != nullptr && g->preds[0] == k && g->choice.growth > kFlagBytes) {
        char b[160];
        std::snprintf(b, sizeof(b),
                      "  warning: the placement of '%s' grows the proof by "
                      "%.1f KB over its smallest candidate\n",
                      d_.preds_[k].name.c_str(), g->choice.growth / 1024);
        o << b;
      }
    }
    if (bit_group_n_ > 0) {
      o << "  Boolean checks n=" << bit_group_n_ << ": "
        << placement_name(bit_choice_.where) << " (" << bit_choice_.why;
      o << "; " << bit_choice_.costs();
      o << ")\n";
    }
    for (size_t id : d_.unchecked_bits_)
      o << "  unchecked Bit '" << nodes()[id].name << "' n=" << nodes()[id].n
        << ": bit_from_unchecked, Booleanity is the caller's "
           "responsibility\n";
    for (const auto &b : bplan_) {
      o << "  batch " << b.name << ": " << b.kernel->report()
        << "; skip domain of " << b.kernel->skip_points() << " points in "
        << skip_node(b.kernel->skip_points()) << "\n";
    }
    if (d_.p_.no_skip)
      o << "  batches: no univariate skip, width 1 (DomainProfile::no_skip, "
           "a test-only ablation)\n";
    return o.str();
  }

  std::unique_ptr<DomainProverBase<S>> prover() const override;
  // The working buffers (prover_scratch.h): one DomainScratch per proof or
  // verification in flight, which its DomainProver or DomainVerifier holds
  // for its run.
  typename ScratchPool<DomainScratch<F>>::Lease scratch() const {
    return scratch_.lease();
  }

  // Each request's value as canonical integers below the bound N its
  // realization establishes (n for an exact request; the selected N in
  // [n, m] for one with slack). Every coordinate is read before any branch:
  // a request's flag is accumulated with no branch on the witness.
  // A range request as the prover's check reads it: its name, its value
  // and the bound N its realization establishes (n for an exact request;
  // the selected N in [n, m] for one with slack).
  struct RangeCheck {
    std::string name;
    Lin<F> v;
    Bound bound = 0;
    template <class A>
    void fields(A &a) {
      a(name, v, bound);
    }
  };
  std::vector<RangeCheck> range_checks() const {
    std::vector<RangeCheck> out;
    for (const auto &r : d_.requests()) {
      Bound N = r.n;
      if (r.interval)
        N = r.realization.established != 0 ? r.realization.established : r.m;
      out.push_back({r.name, r.v, N});
    }
    return out;
  }
  std::string unmet_range(const ValueStore<S> &v) const override {
    if constexpr (F::kCharacteristicTwo) {
      return "";
    } else {
      const F &f = d_.field();
      const std::vector<RangeCheck> computed =
          from_state_ ? std::vector<RangeCheck>() : range_checks();
      const std::vector<RangeCheck> &reqs =
          from_state_ ? range_checks_ : computed;
      std::vector<uint64_t> held(reqs.size(), 1);
      for (size_t k = 0; k < reqs.size(); ++k) {
        const auto &r = reqs[k];
        const Bound &N = r.bound;
        const std::vector<Elt> x = eval_lin(r.v, v);
        uint64_t ok = 1;
        // A bound beyond 128 bits exceeds every NatInt (a public choice).
        const bool wide = !N.fits128();
        const NatInt n = wide ? NatInt(0) : static_cast<NatInt>(N);
        for (const Elt &e : x) {
          const NatInt a = nat_of_ct(f, e, ok);
          ok &= wide ? 1 : ct::lt128(a, n);
        }
        held[k] = ok;
      }
      for (size_t k = 0; k < reqs.size(); ++k)
        if (!held[k]) return reqs[k].name;
      return "";
    }
  }

  DomainPlan plan() const override {
    if (from_state_) return state_plan_;
    DomainPlan p;
    const auto &prm = *tplan_->param;
    // Under the polynomial opening test the tableau's own inverse rate,
    // N / k rounded down (the search ranges over the rates,
    // choose_tableau_polynomial).
    p.rate = prm.mode.polynomial() ? prm.block_ext / prm.block : prm.rateinv;
    p.leaf_salt_bytes = prm.salt_bytes();
    p.block_enc = prm.block_enc;
    p.N = prm.block_ext;
    p.k = prm.block;
    p.t = prm.nreq;
    p.r = prm.r;
    p.nrow = prm.nrow;
    p.list_radius = prm.mode.list_radius;
    p.split = prm.mode.split();
    p.ldt_reps = prm.mode.ldt_reps;
    if (lig_) {
      p.target = planned_bits();
      p.target_fallback = lig_->fallback;
      p.target_num = lig_->goal_num;
      p.agreement = lig_->A;
      p.exceptions = lig_->cert.count;
      p.commit_bits = lig_->commit;
      p.test_bits = lig_->test;
      p.column_bits = lig_->column;
      if (lig_->masking == LigeroMasking::kPolynomial) {
        p.polynomial = true;
        p.batch_degree = lig_->s;
        p.systems = lig_->l;
        p.evaluation = lig_->evaluation;
        p.eval_rounds = lig_->eval_rounds;
        p.eval_first_restricted = lig_->eval_first_restricted;
        p.column_grind_bits = lig_->grind_bits;
      }
    }
    p.nw = prm.nw;
    p.nq = prm.nq;
    if constexpr (circuit_id_detail::HasFieldId<F>::value) {
      p.characteristic = F::kProtocolFieldId[0];
      p.protocol_degree = F::kProtocolFieldId[1];
    }
    p.field_bytes = F::kBytes;
    p.field_degree = tree_.n;
    p.s0 = tree_.s0;
    const auto &l = *tplan_->layout;
    for (int x : tree_.bottom_up()) {
      const auto &nd = tree_.nodes[size_t(x)];
      const auto &st = l.stages[size_t(x)];
      DomainPlan::TreeNode t;
      t.degree = nd.degree;
      t.parent_degree = st.t;
      t.declared = nd.declared;
      t.squaring_chain = st.squaring_chain();
      t.revealed = st.d;
      t.masks = st.squaring_chain() ? st.d : st.mask_cells();
      t.chain_cells = st.chain_cells();
      t.routed = tplan_->routed.at(size_t(x));
      auto bytes = [&](const std::vector<typename F::Elt> &v) {
        std::vector<std::vector<uint8_t>> out;
        for (const auto &e : v) {
          std::vector<uint8_t> b(F::kBytes);
          d_.field().to_bytes_field(b.data(), e);
          out.push_back(std::move(b));
        }
        return out;
      };
      t.basis = bytes(st.beta);
      t.dual = bytes(st.dual);
      p.tree.push_back(t);
    }
    p.gkr = gkr_;
    p.single_hand = gkr_ && d_.p_.single_hand;
    p.product_free = d_.p_.product_free;
    p.frobenius = l.frobenius();
    p.stage_messages = tplan_->packed_m();
    for (const auto &x : own_rounds().rounds())
      p.own_rounds.push_back(DomainPlan::OwnRound{
          x.name, x.count,
          x.num > Bound(UINT64_MAX) ? UINT64_MAX : uint64_t(x.num),
          x.nonzero, x.grind});
    p.min_skip_width = d_.p_.min_skip_width;
    if (d_.p_.target && (d_.p_.single_hand || d_.p_.product_free)) {
      const Reach r = reach();
      p.reach_half = r.half;
      p.reach_num = r.num;
      p.reach_round = r.round;
      p.reach_restricted = r.restricted;
    }
    if (lig_)
      for (const auto &x : opening_rounds(*lig_))
        p.opening_rounds.push_back(DomainPlan::OpeningRound{
            x.name, x.count,
            x.num > Bound(UINT64_MAX) ? UINT64_MAX : uint64_t(x.num),
            x.nonzero});
    {
      auto put_shape = [&](const link::Shape &sh) {
        p.link.exact = sh.exact;
        p.link.shared = sh.shared;
        p.link.trees = sh.trees;
        p.link.qbits = sh.qbits;
        p.link.mask_bits = sh.mask_bits;
      };
      if (d_.link_) {
        p.link.odd = true;
        put_shape(d_.link_->shape);
      }
      if (link_circuit_) {
        const Circuit<F> &lc = *link_circuit_->c;
        p.link.binary = true;
        put_shape(d_.link_tree_->shape);
        p.link.circuit_inputs = lc.ninputs;
        p.link.circuit_public = lc.npub_in;
        p.link.layers = lc.nl;
        for (size_t ly = 0; ly < lc.nl; ++ly) p.link.wires += lc.l[ly].nw;
        p.link.rounds = link_circuit_->rounds();
        p.link.pads = link_circuit_->pads;
        p.link.pad_input = link_circuit_->pad_input;
        p.link.messages = SingleHand<F>::message_size(lc);
        p.link.terms = lc.nterms();
      }
    }
    p.round_target_num = round_budget().value_or(0);
    if (round_budget()) {
      const compiler::RoundGoal g = d_.round_goal();
      p.round_target_half = g.half;
      p.round_target_set_num = g.num;
      if (g.num != 0) p.round_target_den = g.den.decimal();
      p.round_target_nonzero =
          g.budget(compiler::field_order(d_.field()).minus_one());
    }
    for (const auto &c : plan_.charges)
      if (c.field == d_.field_id && c.fobj == d_.fobj)
        p.challenges.push_back(DomainPlan::Challenge{
            c.label, c.phase,
            c.exact > Bound(UINT64_MAX) ? UINT64_MAX : uint64_t(c.exact),
            c.excluded > Bound(UINT64_MAX) ? UINT64_MAX : uint64_t(c.excluded)});
    for (const auto &mk : plan_.mac_keys)
      if (mk.domain == d_.name)
        p.mac_keys.push_back(
            DomainPlan::MacKey{mk.name, mk.nch, mk.independent});
    p.gkr_pads = gkr_pads();
    for (size_t ly = 0; ly < circ_->nl; ++ly) {
      const size_t logw = circ_->l[ly].logw;
      p.gkr_rounds += p.single_hand ? logw : 2 * logw;
      p.gkr_messages +=
          p.single_hand ? SingleHand<F>::messages(logw) : 4 * logw + 2;
      if (p.single_hand && tplan_->single != nullptr)
        p.gkr_weights += tplan_->single->weights(ly);
    }
    p.ninputs = circ_->ninputs;
    p.npub = circ_->npub_in;
    p.layers = circ_->nl;
    for (const auto &layer : circ_->l) p.wires += layer.nw;
    p.quad_terms = circ_->nterms();
    p.circuit_id.assign(circ_->id, circ_->id + Hash::kDigestSize);
    for (const auto &r : rows_) p.affine_rows.push_back({r.name, r.n});
    p.quad_triples = circ_->input_products.size();
    for (const auto &[id, in_circuit] : bit_checks_)
      p.bit_checks.push_back({id, nodes()[id].n, in_circuit});
    for (const auto &[nm, n] : tplan_->stream_rows(extra_rows())) {
      p.stream_points.push_back(DomainPlan::StreamPoint{
          nm, n, fs_stream_budget<Hash>() + 4 * n * F::kBytes});
      if (nm == "ligero.alphal") {
        check(n >= tplan_->param->ngamma(), "the linear test's rows");
        p.constraint_grant = LigeroTranscript<F>::constraint_grant(
            *tplan_->param, n - tplan_->param->ngamma());
      }
    }
    using In = DomainPlan::Input;
    for (const auto &sl : slots_)
      p.inputs.push_back(In{sl.id, sl.at, nodes()[sl.id].n,
                            sl.msg ? In::kMessage : In::kPublic});
    for (const auto &[id, at] : cells_)
      p.inputs.push_back(In{id, at, nodes()[id].n, In::kCell});
    for (const auto &[id, at] : view_at_)
      p.inputs.push_back(In{id, at, nodes()[id].n, In::kView});
    for (const auto &[id, at] : link_cells_)
      p.inputs.push_back(In{id, at, nodes()[id].n, In::kLinked});
    std::stable_sort(p.inputs.begin(), p.inputs.end(),
                     [](const In &a, const In &b) { return a.at < b.at; });
    for (const auto &bp : bplan_) {
      const auto sh = bp.kernel->shape();
      DomainPlan::Batch b;
      b.name = bp.name;
      b.table_degree = tree_.nodes.at(size_t(bp.table_node)).degree;
      b.pads = bp.kernel->pads();
      b.pad_input = bp.pad_input;
      b.bit_operands = bp.kernel->bit_operands();
      b.arity = sh.arity;
      b.degree = sh.degree;
      b.instances = sh.instances;
      b.width = sh.width;
      b.rounds = sh.rounds;
      b.bit_phase = bp.kernel->bit_phase_rounds();
      b.coordinate_points = bp.kernel->coordinate_points();
      b.linear_terminal = bp.kernel->linear_terminal();
      b.selector_free = bp.kernel->selector_free();
      b.parts = sh.parts;
      b.merged = bp.kernel->relations() > 1;
      b.work = bp.work;
      const auto &tables = btables_[size_t(&bp - bplan_.data())];
      if (!sh.call_instances.empty()) {
        check(sh.call_instances.size() == tables.size(),
              "a batch's calls and tables");
        for (size_t i = 0; i < tables.size(); ++i)
          b.calls.push_back({tables[i], sh.call_instances[i]});
      }
      p.batches.push_back(std::move(b));
    }
    for (size_t k = 0; k < d_.preds_.size(); ++k) {
      const PredPlan &pp = pplan_[k];
      const Group *g = pp.group >= 0 ? &groups_[size_t(pp.group)] : nullptr;
      DomainPlan::Placed x;
      x.name = d_.preds_[k].name;
      x.where = pp.where;
      x.instances = d_.preds_[k].e->n;
      if (g != nullptr && g->preds.size() > 1) {
        if (g->preds[0] != k) continue;
        x.predicates = g->preds.size();
        x.instances = 0;
        for (size_t j : g->preds) x.instances += d_.preds_[j].e->n;
      }
      if (g != nullptr && pp.where == Placement::kBatch) x.batch = g->name;
      if (pp.where == Placement::kBatch) x.operands = pp.operands;
      p.placements.push_back(std::move(x));
    }
    for (size_t k = 0; k < d_.preds_.size(); ++k) {
      const PredPlan &pp = pplan_[k];
      const Group *g = pp.group >= 0 ? &groups_[size_t(pp.group)] : nullptr;
      DomainPlan::PredTarget t;
      t.where = pp.where;
      if (g != nullptr && pp.where == Placement::kBatch) t.batch = g->name;
      if (pp.where == Placement::kQuadratic) {
        t.a = pp.tri.a;
        t.b = pp.tri.b;
        t.c = pp.tri.c;
      }
      p.pred_targets.push_back(std::move(t));
    }
    p.type_checks = type_checks_;
    p.circuit_entries = circuit_entries_;
    for (uint32_t i : filler_.entries()) p.filler.push_back(i);
    if (run_end_ > run_begin_) p.packed_runs.push_back({run_begin_, run_end_});
    p.view_words = view_aliases_;
    return p;
  }

  // The packing tree: each node's region, its edge to its parent (mode,
  // degree, masks, chain cells, revealed elements) and the membership test.
  std::string tree_report() const {
    std::ostringstream o;
    const auto &l = *tplan_->layout;
    auto name = [](size_t d) {
      return std::string(F::kCharacteristicTwo ? "GF(2^" : "GF(p^") +
             std::to_string(d) + ")";
    };
    o << "  packing tree (D_max=" << tree_.d_max << "): K = "
      << name(tree_.n) << ", own " << l.own << " coordinates, prefix "
      << l.prefix << " mask coordinates in " << tplan_->prefix_rows()
      << " rows, " << l.nw << " committed\n";
    size_t revealed = 0;
    for (int x : tree_.bottom_up()) {
      const auto &nd = tree_.nodes[size_t(x)];
      const auto &st = l.stages[size_t(x)];
      const auto &rg = l.region[size_t(x)];
      if (l.flat[size_t(x)]) {
        o << "    " << name(nd.degree) << ": region " << rg.n
          << " coordinates committed unpacked, one per cell in "
          << tplan_->prefix_rows() << " subfield rows (with the prefix), "
          << "no stage (DomainProfile::unpacked_s0)\n";
        continue;
      }
      revealed += st.d;
      o << "    " << name(nd.degree) << (nd.declared ? "" : " (intermediate)")
        << ": region " << rg.n << " coordinates in " << rg.groups
        << " groups (" << rg.words << " words, " << rg.groups - rg.words
        << " aliased); edge to " << name(st.t) << ": "
        << (st.squaring_chain() ? "squaring-chain masks" : "subfield masks")
        << ", degree " << st.d << ", " << st.d << " revealed ("
        << st.d * F::kBytes << " bytes), ";
      if (st.squaring_chain())
        o << st.d << " masks and " << st.chain_cells()
          << " chain cells in K (" << st.chain_cells()
          << " quadratic constraints"
          << (st.b > 1 ? "; " + std::to_string(st.b) +
                             " squarings per Frobenius twist, since the "
                             "prefix-row test in " + name(tree_.s0) +
                             " does not cover " + name(st.b)
                       : std::string())
          << ")\n";
      else
        o << st.mask_cells() << " mask coordinates in " << name(tree_.s0)
          << " (prefix)\n";
    }
    for (const auto &[D, cb] : l.bases) {
      size_t nviews = 0;
      std::string path;
      for (const auto &v : l.views) {
        if (v.degree != D) continue;
        if (nviews++ == 0)
          for (int u : v.path)
            path += " < " + name(tree_.nodes[size_t(u)].degree);
      }
      o << "    composed bit views: " << nviews << " words of " << name(D)
        << ", decoded GF(2^1)" << path << " < " << name(D) << " ("
        << cb.r << " uncommitted GF(2^" << cb.d
        << ") coordinates per word); the bit stage's forms change the "
           "tower basis to the canonical bits\n";
    }
    o << "    membership: decoded coordinates lie in their base; "
      << (l.prefix ? "the prefix-row test in " + name(tree_.s0) +
                         " covers every subfield-masks stage's masks"
                   : std::string("no subfield-masks stage"))
      << "; " << revealed * F::kBytes << " revealed bytes per proof\n"
      << chain_costs_;
    return o.str();
  }
  std::unique_ptr<DomainVerifierBase<S>> verifier() const override;
  // The verification's arrays that take its workspace (parallel::Buffers
  // of parallel::kWorkspaceMin bytes or more, each its footprint), by
  // lifetime (VerifyWorkspace):
  //   kept, from the reductions to the end of the opening:
  //     each batch's forms (BatchKernel::verify_bytes);
  //   the reductions, besides:
  //     each batch's scratch while it builds them, and the GKR replay's
  //     block (SingleHand::replay_bytes), the link circuit's the larger;
  //   the opening, besides, at once at most:
  //     the combination over L: a stage's, its remainder's dense
  //       coefficients, then the root's (TreeRows::root takes them over);
  //     each stage's region coordinates, which the verifier keeps, or
  //       else the scratch's buffer of the largest region (TreeRows::
  //       stage), and the group buffers of the kept stages and of the
  //       root's children (add_coefs, root_accumulate), one per node at
  //       most;
  //     the affine rows' terms under a runner, one buffer per term, and
  //       without one the forward transforms it caches, one per term at
  //       most (ExtraRows::accumulate);
  //     Ligero's batched rows (nldt x nreq), inner-product vector (nwqrow
  //       x w), two response extensions (block_enc each), opened columns
  //       (nrow x nreq) and the Merkle check's layers (two per leaf);
  //   the affine rows' transpose runs (ops::TransposeRun), besides: per
  //     row, the forward transforms it caches, one of the row's length per
  //     term at most, and three of its terms' largest dimension at once
  //     (the last chain's result and a transpose's input and output); with
  //     one thread one run caches every row's, under a runner each row
  //     has its own while a chunk runs it.
  VerifyWorkspace verify_workspace() const override {
    const auto &tp = tree_plan();
    const TreeLayout<F> &l = *tp.layout;
    const auto &p = *tp.param;
    const auto elts = [](size_t n) {
      return parallel::Workspace::footprint(n * sizeof(Elt));
    };
    VerifyWorkspace w;
    size_t reduce = 0;
    for (const auto &b : bplan_) {
      const auto [kept, scratch] = b.kernel->verify_bytes();
      w.kept += kept;
      reduce += scratch;
    }
    size_t gkr = 0;
    if (tp.fe.single_hand && tp.gkr && tp.single != nullptr)
      gkr = SingleHand<F>::replay_bytes(*tp.c, *tp.single);
    if (link_circuit_ != nullptr && link_circuit_->ix != nullptr)
      gkr = std::max(gkr, SingleHand<F>::replay_bytes(*link_circuit_->c,
                                                      *link_circuit_->ix));
    reduce += parallel::Workspace::footprint(gkr);
    size_t open = elts(l.L), most = 0;
    for (int x : tp.tree->inner()) open += elts(l.region[size_t(x)].n);
    for (size_t x = 0; x < l.region.size(); ++x) {
      if (x > 0) open += elts(l.region[x].groups);
      most = std::max(most, l.region[x].n);
    }
    open += elts(most);
    size_t cached = 0, most_dim = 0;
    for (const auto &r : rows_) {
      size_t dim = 0, cache = 0;
      for (const auto &t : r.terms) {
        if (t.src != Flat::kCell) continue;
        size_t d = std::max(t.in_n, r.n);
        for (const auto &spec : t.chain)
          d = std::max(d, std::max(spec->rows, spec->cols));
        open += elts(std::max(t.in_n, r.n));
        if (!t.chain.empty()) cache += elts(r.n);
        dim = std::max(dim, d);
      }
      if (dim == 0) continue;
      cached += cache;
      most_dim = std::max(most_dim, dim);
      w.rows.push_back(cache + 3 * elts(dim));
    }
    if (!w.rows.empty()) w.serial = cached + 3 * elts(most_dim);
    std::sort(w.rows.begin(), w.rows.end(), std::greater<>());
    if (w.rows.size() > parallel::kChunks) w.rows.resize(parallel::kChunks);
    open += elts(p.nldt * p.nreq) + elts(p.nwqrow * p.w) +
            2 * elts(p.block_enc) + elts(p.nrow * p.nreq) +
            parallel::Workspace::footprint(2 * (p.block_enc - p.dblock) *
                                           sizeof(BasicDigest<Hash>));
    w.phase = std::max(reduce, open);
    return w;
  }
  size_t branches() const override { return bplan_.size() + 1; }
  size_t tableau_size() const override {
    const auto &p = *tree_plan().param;
    return p.nrow * p.block_enc;
  }
  // The nested fork's branches (transcript_fork.h), for the profiler's
  // names: each batch's, in compiled order, then GKR's.
  std::vector<std::string> branch_labels() const {
    std::vector<std::string> out;
    for (const auto &b : bplan_) out.push_back("batch:" + b.name);
    out.push_back("gkr");
    return out;
  }
  // The domain's index in the system (compiled order) and its field's name,
  // which the fork labels carry.
  uint64_t domain_index() const { return uint64_t(d_.index); }
  const std::string &field_name() const { return d_.p_.field_name; }
  // The profiler: a branch's session name, "<field>/<label>".
  std::string branch_profile_name(size_t b) const {
    return d_.p_.field_name + "/" + branch_labels().at(b);
  }

  // ------------------------------------------------- shared by both sides

  void fill_cells(Dense<F> &W, const ValueStore<S> &v) const {
    W.v_[0] = d_.field().one();
    for (const auto &s : slots_)
      for (size_t i = 0; i < nodes()[s.id].n; ++i)
        W.v_[s.at + i] = d_.field().zero();
    // The nodes' values at their cells, then the bit views', each list's
    // elements in one range in chunks under a runner (util/parallel.h);
    // a list's nodes have distinct cells. The boundaries depend on the
    // nodes' sizes only.
    // BITS: the list's nodes whose sole value is packed bits are written
    // by a later pass (characteristic-2 cells, bit views) and skipped here;
    // elsewhere every node is read as elements (get throws on packed bits).
    const auto copy_all = [&](const auto &list, const char *what, bool bits) {
      std::vector<const std::vector<Elt> *> src;
      std::vector<size_t> dst, at0(1, 0);
      for (const auto &[id, at] : list) {
        if (bits && v.sole_bits(id) != nullptr) continue;
        src.push_back(&v.template get<F>(id));
        check(src.back()->size() == nodes()[id].n, what);
        dst.push_back(at);
        at0.push_back(at0.back() + src.back()->size());
      }
      const size_t n = at0.back();
      parallel::for_chunks(n, parallel::grain_for(n, parallel::kChunks),
                           [&](size_t q0, size_t q1) {
        size_t k = size_t(std::upper_bound(at0.begin(), at0.end(), q0) -
                          at0.begin()) -
                   1;
        for (size_t q = q0; q < q1; ++k) {
          const size_t e = std::min(q1, at0[k + 1]);
          std::copy(src[k]->begin() + long(q - at0[k]),
                    src[k]->begin() + long(e - at0[k]),
                    W.v_.begin() + long(dst[k] + (q - at0[k])));
          q = e;
        }
      });
    };
    copy_all(cells_, "cell size", F::kCharacteristicTwo);
    // Words stored as their bits (word_bits_eval), packed into their cells.
    if constexpr (F::kCharacteristicTwo) {
      std::optional<SubfieldWordPacker<Elt>> pk;
      for (const auto &[id, at] : cells_) {
        const std::vector<uint64_t> *b = v.sole_bits(id);
        if (b == nullptr) continue;
        const size_t n = nodes()[id].n;
        check(v.packed_bits.sole_per(id) == 16 &&
                  v.packed_bits.sole_size(id) == 16 * n,
              "cell size");
        if (!pk) pk.emplace(word_packer(d_.field()));
        pack_words(*pk, b->data(), n, W.v_.data() + at);
      }
    }
    // A link's uncommitted inputs, which GKR reads.
    copy_all(link_cells_, "link input size", false);
    // Bit views: the bits of the aliased words, which GKR reads. A view a
    // test's tamper changed holds elements, copied as above; the others'
    // packed bits (their sole values) fill their cells in one range in
    // chunks.
    copy_all(view_at_, "bit view size", true);
    {
      std::vector<const std::vector<uint64_t> *> src;
      std::vector<size_t> dst, at0(1, 0);
      for (const auto &[id, at] : view_at_) {
        if (v.sole_bits(id) == nullptr) continue;
        src.push_back(v.sole_bits(id));
        check(v.packed_bits.sole_per(id) == 1 &&
                  v.packed_bits.sole_size(id) == nodes()[id].n,
              "bit view size");
        dst.push_back(at);
        at0.push_back(at0.back() + nodes()[id].n);
      }
      const size_t n = at0.back();
      const Elt zero = d_.field().zero(), one = d_.field().one();
      parallel::for_chunks(n, parallel::grain_for(n, parallel::kChunks),
                           [&](size_t q0, size_t q1) {
        size_t k = size_t(std::upper_bound(at0.begin(), at0.end(), q0) -
                          at0.begin()) -
                   1;
        for (size_t q = q0; q < q1; ++k) {
          const size_t e = std::min(q1, at0[k + 1]);
          const uint64_t *b = src[k]->data();
          Elt *o = W.v_.data() + dst[k];
          for (size_t i = q - at0[k]; i < e - at0[k]; ++i)
            o[i] = ct::select(ct::mask(b[i / 64] >> (i % 64)), one, zero);
          q = e;
        }
      });
    }
    filler_.each([&](size_t, uint32_t at, size_t n, int32_t step) {
      for (size_t k = 0; k < n; ++k)
        W.v_[at + ptrdiff_t(k) * step] = d_.field().zero();
    });
  }
  // The public slots' values into W: the whole input row (the prover's),
  // or its first npub_in positions (the verifier's), where they all lie.
  void fill_public(Dense<F> &W, const ValueStore<S> &v) const {
    W.v_[0] = d_.field().one();
    for (const auto &s : slots_) {
      const auto &x =
          s.msg ? v.template message<F>(s.id) : v.template get<F>(s.id);
      check(x.size() == nodes()[s.id].n, "public slot size");
      check(s.at + x.size() <= W.v_.size(), "public slot position");
      for (size_t i = 0; i < x.size(); ++i) W.v_[s.at + i] = x[i];
    }
  }

  // The affine rows: instantiated operators from public values, the
  // right-hand side, and the transpose accumulation into Ligero's A.
  ExtraRows<F> extra(const ValueStore<S> &v,
                     const std::vector<BatchRows> &runs = {}) const {
    const F &f = d_.field();
    struct Inst {
      Elt scale;
      std::vector<std::shared_ptr<const LinearOperator<F>>> ops;
      size_t row0, out_n, at, in_n;
    };
    std::vector<Inst> insts;
    std::vector<Elt> rhs(total_rows_, f.zero());
    for (const auto &r : rows_) {
      for (const auto &t : r.terms) {
        if (t.src == Flat::kConst) {
          // Constants, through their operators when they have some.
          std::vector<Elt> x = t.konst;
          for (const auto &spec : t.chain) {
            std::vector<Elt> y(spec->rows);
            instantiate(*spec, v)->apply(x.data(), y.data());
            x = std::move(y);
          }
          for (size_t i = 0; i < r.n; ++i)
            f.sub(rhs[r.row0 + i], f.mulf(t.scale, x[i]));
          continue;
        }
        std::vector<std::shared_ptr<const LinearOperator<F>>> ops;
        for (const auto &spec : t.chain) ops.push_back(instantiate(*spec, v));
        if (t.src == Flat::kCell) {
          insts.push_back(Inst{t.scale, std::move(ops), r.row0, r.n, t.at,
                               t.in_n});
          continue;
        }
        std::vector<Elt> x =
            t.src == Flat::kMessage ? v.template message<F>(t.id)
                                    : v.template get<F>(t.id);
        for (const auto &op : ops) {
          std::vector<Elt> y(op->rows());
          op->apply(x.data(), y.data());
          x = std::move(y);
        }
        for (size_t i = 0; i < r.n; ++i)
          f.sub(rhs[r.row0 + i], f.mulf(t.scale, x[i]));
      }
    }
    // Batch rows follow the affine rows: run i starts at row brow[i].
    auto shared = std::make_shared<std::vector<BatchRows>>(runs);
    std::vector<size_t> brow;
    size_t next = total_rows_;
    for (const auto &r : runs) {
      brow.push_back(next);
      next += r.b.size();
    }
    ExtraRows<F> ex;
    ex.n = next;
    ex.b = rhs;
    ex.nodes.assign(next, 0);
    // The tree nodes each row reads.
    for (const auto &r : rows_) {
      uint64_t m = 0;
      for (const auto &t : r.terms)
        if (t.src == Flat::kCell)
          m |= uint64_t(1) << tree_.node_of(degree_of(t.id));
      for (size_t i = 0; i < r.n; ++i) ex.nodes[r.row0 + i] = m;
    }
    for (size_t i = 0; i < runs.size(); ++i) {
      const auto &r = runs[i];
      for (auto t : r.a) {
        t.c += brow[i];
        ex.a.push_back(t);
      }
      ex.b.insert(ex.b.end(), r.b.begin(), r.b.end());
      for (size_t k = 0; k < r.b.size(); ++k) ex.nodes[brow[i] + k] = 1;
      if (r.bit_claim) {
        // A claim on the table words' bits: the bit node's stage opens it.
        ex.nodes[brow[i] + r.form_row] |= uint64_t(1) << tree_.node_of(1);
        ex.claims.push_back(
            {brow[i] + r.form_row, r.forms, &bplan_[i].word_at, r.product});
        continue;
      }
      const size_t nforms = r.forms->a.size() / r.forms->stride;
      for (size_t k = 0; k < nforms; ++k)
        ex.nodes[brow[i] + r.form_row + k] |= uint64_t(1)
                                              << bplan_[i].table_node;
    }
    if (runs.size() == bplan_.size())
      check(ex.nodes == extra_nodes(), "the rows' nodes are the plan's");
    std::vector<const IndexMap *> word_at;
    for (const auto &b : bplan_) word_at.push_back(&b.word_at);
    // The terms by row: row i's terms are insts[by_row[i], by_row[i + 1]).
    std::vector<size_t> by_row;
    for (size_t i = 0; i < insts.size(); ++i)
      if (i == 0 || insts[i].row0 != insts[i - 1].row0) by_row.push_back(i);
    by_row.push_back(insts.size());
    const F *pf = &f;
    ex.accumulate = [insts = std::move(insts), by_row = std::move(by_row), pf,
                     shared, brow, word_at](Elt *A, const Elt *alphal) {
      for (size_t i = 0; i < shared->size(); ++i) {
        const auto &r = (*shared)[i];
        if (r.bit_claim) continue;  // the bit node's stage opens it
        const auto &forms = *r.forms;
        const size_t nforms = forms.a.size() / forms.stride;
        const size_t row = brow[i] + r.form_row;
        Positions(*word_at[i]).each(0, forms.stride, [&](size_t y, size_t at, size_t n) {
          for (size_t q = 0; q < n; ++q) {
            typename F::Accum sum{};
            for (size_t k = 0; k < nforms; ++k)
              pf->mac(sum, alphal[row + k],
                      forms.a[k * forms.stride + y + q]);
            pf->add(A[at + q], pf->reduce(sum));
          }
        });
      }
      // The terms of one row share the forward transforms of its
      // multipliers (TransposeRun). A term whose rows all have multiplier
      // zero adds nothing: a packing stage passes the rows it combines
      // and zeros elsewhere, and the root zeros for the rows a stage took.
      // The multipliers are the verifier's challenges and the stages'
      // public zeros, never witness values.
      auto live = [&](const Inst &in) {
        bool any = false;
        for (size_t i = 0; i < in.out_n && !any; ++i)
          any = alphal[in.row0 + i] != pf->zero();
        return any;
      };
      const size_t nrows = by_row.size() - 1;
      if (parallel::current == nullptr || nrows < 2) {
        ops::TransposeRun<F> run;
        for (const auto &in : insts) {
          if (!live(in)) continue;
          run.accumulate(*pf, in.ops, alphal + in.row0, in.out_n, in.scale,
                         A + in.at);
        }
        return;
      }
      // Under a runner the rows run in chunks, each term into its own
      // buffer over its inputs, since terms of different rows may read
      // the same cells; the buffers then add into A in term order. Field
      // sums are exact, so A is the serial loop's.
      std::vector<parallel::Buffer<Elt>> out(insts.size());
      parallel::for_chunks(
          nrows, parallel::grain_for(nrows, parallel::kChunks),
          [&](size_t r0, size_t r1) {
            for (size_t r = r0; r < r1; ++r) {
              ops::TransposeRun<F> run;
              for (size_t t = by_row[r]; t < by_row[r + 1]; ++t) {
                const Inst &in = insts[t];
                if (!live(in)) continue;
                // A term without operators adds its multipliers.
                out[t].assign(in.ops.empty() ? in.out_n : in.in_n,
                              pf->zero());
                run.accumulate(*pf, in.ops, alphal + in.row0, in.out_n,
                               in.scale, out[t].data());
              }
            }
          });
      for (size_t t = 0; t < insts.size(); ++t)
        for (size_t j = 0; j < out[t].size(); ++j)
          pf->add(A[insts[t].at + j], out[t][j]);
    };
    return ex;
  }

  // The rows the domain adds after GKR: its affine rows, then each
  // batch's reduction rows (ExtraRows::n).
  size_t extra_rows() const {
    size_t n = total_rows_;
    for (const auto &b : bplan_) n += b.kernel->reduction_rows();
    return n;
  }
  // The tree nodes each of those rows reads (ExtraRows::nodes), from the
  // plan: an affine row reads its cells' nodes; a batch's rows read the
  // root, and its last row, the form row, also the node of its tables (the
  // bit node for a claim on the table words' bits).
  std::vector<uint64_t> extra_nodes() const {
    std::vector<uint64_t> out(total_rows_, 0);
    for (const auto &r : rows_) {
      uint64_t m = 0;
      for (const auto &t : r.terms)
        if (t.src == Flat::kCell)
          m |= uint64_t(1) << tree_.node_of(degree_of(t.id));
      for (size_t i = 0; i < r.n; ++i) out[r.row0 + i] = m;
    }
    for (const auto &b : bplan_) {
      const size_t n = b.kernel->reduction_rows();
      out.insert(out.end(), n, uint64_t(1));
      out.back() |= uint64_t(1) << (b.kernel->bit_operands()
                                        ? tree_.node_of(1)
                                        : b.table_node);
    }
    return out;
  }
  const Circuit<F> &circuit() const { return *circ_; }
  // Whether the domain runs GKR (it has a circuit constraint).
  bool gkr() const { return gkr_; }
  // The branch of the domain's nested fork with the largest estimated
  // cost, which its prover and verifier run on the calling thread (the
  // others go to the pool's workers, whose cores may still be clocking up).
  // The estimate is the placement rule's (placement_rates.h): a batch at
  // its evaluator, degree, instances and operands, GKR at its quad terms.
  // Index i < batches().size() is batch i, and batches().size() is GKR,
  // which is also the choice when the profile has no rates. Which thread
  // runs a branch does not change the proof: each branch has its own
  // transcript.
  // The batches' bit phase references.
  void prepare_prover() const override {
    for (const BatchPlan &b : bplan_) b.kernel->prepare_prover();
  }
  std::vector<std::pair<std::string, size_t>> table_entries() const override {
    std::vector<std::pair<std::string, size_t>> out;
    auto add = [&](const std::string &name, size_t n) {
      out.push_back({name, n});
    };
    const TreeInputs &in = tplan_->in;
    const TreeLayout<F> &l = *tplan_->layout;
    add("input nodes", in.nodes.stored());
    add("aliased groups", in.alias_group.stored());
    add("aliases' inputs", in.alias_target.stored());
    add("composed views", in.composed.size());
    add("alignment inputs", filler_.stored());
    add("input positions", l.input_L.stored());
    for (size_t x = 0; x < l.region.size(); ++x) {
      add("group positions " + std::to_string(x), l.region[x].group_at.stored());
      add("aliased ranges " + std::to_string(x), l.region[x].alias.size());
    }
    add("slots", slots_.size());
    add("cells", cells_.size());
    add("bit views", view_at_.size());
    add("input products", circ_->input_products.size());
    add("gkr terms", circ_->nterms());
    add("affine rows", rows_.size());
    size_t terms = 0, consts = 0;
    for (const Rows &r : rows_)
      for (const Flat &t : r.terms) {
        ++terms;
        consts += t.konst.size();
      }
    add("affine terms", terms);
    add("affine constants", consts);
    add("range requests", from_state_ ? range_checks_.size()
                                      : range_checks().size());
    for (const BatchPlan &b : bplan_) {
      add("table words of batch " + b.name, b.word_at.stored());
      std::vector<uint8_t> program;
      b.kernel->operands()->save(program);
      add("program of batch " + b.name, program.size());
    }
    if (link_circuit_) {
      add("link inputs", link_circuit_->input.stored());
      add("link positions", link_circuit_->input_L.stored());
    }
    size_t ops = 0;
    for (const Rows &r : rows_)
      for (const Flat &t : r.terms)
        for (const auto &op : t.chain)
          for (const OpSpec<F> *s = op.get(); s != nullptr; s = s->inner.get())
            if (s->name == "gather") ops += s->rebuild.size();
    add("bytes of the gathers", ops);
    return out;
  }
  size_t heaviest_branch() const override {
    const PlacementRates rates = d_.p_.rates.or_unit();
    const size_t nb = bplan_.size();
    size_t best = nb;
    double best_us = gkr_ ? double(circ_->nterms()) * rates.gkr_term : 0;
    for (size_t i = 0; i < nb; ++i) {
      const BatchKernel<F, Hash> &k = *bplan_[i].kernel;
      const auto sh = k.shape();
      BatchEval eval = BatchEval::kField;
      if (k.bit_operands())
        eval = BatchEval::kBitSliced;
      else if (k.word_degree() < field_degree<F>())
        eval = BatchEval::kSubfield;
      // The placement rule's estimate: the batch's counted work at its
      // evaluator's rates (unit rates: 1 + n).
      double us = 1 + double(sh.instances);
      if (!rates.unit_rates) {
        const auto r =
            rates.batch_rates(eval, unsigned(sh.degree), sh.instances);
        if (!r) continue;
        us = r->cost(bplan_[i].work);
      }
      if (us > best_us) {
        best = i;
        best_us = us;
      }
    }
    return best;
  }
  const D &domain() const { return d_; }
  size_t block_enc() const { return block_enc_; }
  // The Ligero parameters the compiler chose from the profile's target
  // (DomainProfile::target), or none under explicit parameters.
  const std::optional<compiler::LigeroChoice> &ligero_choice() const {
    return lig_;
  }
  // Whether the domain runs list-radius Ligero (its low-degree round in
  // the commit phase).
  bool list_radius() const { return lig_.has_value() || d_.p_.list_radius; }
  const PrefixSubfieldTest<F, Hash> &subfield_test() const { return subfield_; }
  const TreePlan<F, Hash> &tree_plan() const { return *tplan_; }
  TreeTestHooks &tree_test_hooks() const override {
    return tplan_->layout->test_hooks;
  }
  const PackingTree &tree() const { return tree_; }

 private:
  static constexpr char kTag[] = "gordiehowe.affine";
  const NodeList &nodes() const { return *plan_.nodes; }
  ScratchPool<DomainScratch<F>> scratch_;

  // A committed cell of the subfield space: a Subfield variable or a
  // subfield pad (a Bit pad in odd characteristic).
  bool subfield_cell(size_t id) const {
    const Node &n = nodes()[id];
    if (n.kind == Kind::kPad)
      return d_.resolve(n.pad_space) == Space::kSubfield;
    return n.type.base == Base::kSubfield;
  }
  // Cells committed before the full-field region: every cell of a packed
  // domain that lies in the subfield. A domain without relative packing
  // commits Bit cells as field cells (b * b = b).
  bool in_subfield_region(size_t id) const {
    const Node &n = nodes()[id];
    if (!d_.has_subfield || !relative_packing<F>()) return false;
    if (n.kind == Kind::kPad) {
      const Space s = d_.resolve(n.pad_space);
      return s == Space::kSubfield || s == Space::kPrime;
    }
    return n.type.base == Base::kBit || n.type.base == Base::kSubfield;
  }

  // The smallest packing-tree node with at least N elements (in
  // characteristic 2, one holding the GF(2^8) subspace): where a batch's
  // skip points lie.
  std::string skip_node(size_t n) const {
    size_t best = 0;
    for (const auto &nd : tree_.nodes) {
      const size_t d = nd.degree;
      bool fits;
      if constexpr (F::kCharacteristicTwo) {
        fits = d % 8 == 0 && (d >= 64 || (size_t(1) << d) >= n);
      } else {
        // n <= p.
        fits = n == 0 || characteristic_above(d_.field(), Bound(n) - 1);
      }
      if (fits && (best == 0 || d < best)) best = d;
    }
    return std::string(F::kCharacteristicTwo ? "GF(2^" : "GF(p^") +
           std::to_string(best) + ")";
  }
  // Whether the node of degree D lies on the path from the bit node up,
  // below K: the words whose bits a view or a bit batch may read.
  bool above_bits(size_t D) const {
    const int b = tree_.node_of(1);
    if (b < 0) return false;
    for (int u = tree_.nodes[size_t(b)].parent; u > 0;
         u = tree_.nodes[size_t(u)].parent)
      if (tree_.nodes[size_t(u)].degree == D) return true;
    return false;
  }
  // Whether the tree is GF(2) < S0 < K or a part of it, the shape
  // ZkProver packed (its description adds nothing).
  bool legacy_tree() const {
    for (size_t i = 1; i < tree_.nodes.size(); ++i) {
      const auto &nd = tree_.nodes[i];
      const size_t up = tree_.nodes[size_t(nd.parent)].degree;
      const bool bits = F::kCharacteristicTwo && nd.degree == 1 &&
                        up == designated_degree<F>();
      const bool s0 = nd.degree == designated_degree<F>() && nd.parent == 0;
      if (!bits && !s0) return false;
    }
    return true;
  }
  // The packing-tree node (its degree) a committed cell lies in, from its
  // type alone: a Bit lies in the prime subfield (subfield_of<Bit> is
  // GF<1>), as does a pad of the prime space; a Subfield value in its
  // subfield; a subfield pad in the subfield of the value it masks (its
  // pad_degree; the designated one by default); everything else in K. A
  // bit view's bits are coordinates of the degree-1 node.
  size_t degree_of(size_t id) const {
    const Node &n = nodes()[id];
    if (n.kind == Kind::kBitView) return 1;
    if (!in_subfield_region(id)) return field_degree<F>();
    if (n.kind == Kind::kPad)
      return d_.resolve(n.pad_space) == Space::kPrime
                 ? 1
                 : subfield_degree<F>(n.pad_degree);
    if (n.type.base == Base::kBit)
      return unpacked_bits() ? designated_degree<F>()
                             : subfield_of<Bit>::type::kDegree;
    return subfield_degree<F>(n.type.degree);
  }
  // A Bit cell in odd characteristic: the prime subfield's value plus the
  // core's Boolean check (has_boolean_check).
  bool boolean_checked(size_t id) const {
    const Node &n = nodes()[id];
    return (has_boolean_check<F>() || unpacked_bits()) &&
           n.kind != Kind::kPad && n.type.base == Base::kBit;
  }

  void same_field(size_t id, const char *what) const {
    if (nodes()[id].fobj != d_.fobj)
      fail(std::string(what) + " '" + nodes()[id].name + "' of domain " +
           d_.name + " lies in another field; a domain reads public values "
           "only in its own field");
  }

  // Value ID's wiring definition, null when it has none.
  const Wiring *wiring_of(size_t id) const {
    const ValueDef<F> *d = d_.def(id);
    return d == nullptr ? nullptr : std::get_if<Wiring>(d);
  }
  // How the circuit reads a value (one placement per value, by its plan):
  // a committed cell, a public input, a late value's message minus its pad,
  // a challenge's public input, a realization's weights (no value), a bit
  // view, an advice value bound to its digits (read through its binding),
  // or a value the circuit computes from its definition.
  struct Pl {
    struct Cell {};
    struct Public {};
    struct Late {
      size_t pad;
    };
    struct Challenge {};
    struct RealPub {};
    struct BitView {};
    struct Bound {
      const Lin<F> *lin;
    };
    struct Defined {
      const ValueDef<F> *def;
    };
  };
  using ValuePlacement =
      std::variant<typename Pl::Cell, typename Pl::Public, typename Pl::Late,
                   typename Pl::Challenge, typename Pl::RealPub, typename Pl::BitView,
                   typename Pl::Bound, typename Pl::Defined>;
  // Value ID's placement; none when the circuit cannot read it.
  std::optional<ValuePlacement> placement(size_t id) const {
    const Node &n = nodes()[id];
    if (plan_.late(id)) return typename Pl::Late{static_cast<size_t>(plan_.pad_of[id])};
    if (n.kind == Kind::kDerived) {
      // A derived value of another domain has no definition here (null):
      // every reader refuses it.
      const ValueDef<F> *d = d_.def(id);
      if (d == nullptr && n.domain == d_.index)
        fail("derived value '" + n.name + "' has no definition");
      return typename Pl::Defined{d};
    }
    if (plan_.bound.count(id)) return typename Pl::Bound{&expr(id)};
    if (n.kind == Kind::kChallenge) return typename Pl::Challenge{};
    if (is_public(n.kind)) return typename Pl::Public{};
    if (n.kind == Kind::kBitView) return typename Pl::BitView{};
    if (plan_.cell(id)) return typename Pl::Cell{};
    return std::nullopt;
  }
  template <class... Ts>
  struct Visit : Ts... {
    using Ts::operator()...;
  };
  template <class... Ts>
  Visit(Ts...) -> Visit<Ts...>;

  // Public slots that VIEW(id) needs.
  void need(size_t id, std::set<std::pair<size_t, bool>> &keys) {
    const Node &n = nodes()[id];
    const auto pl = placement(id);
    if (!pl) fail("circuit reads unsupported value '" + n.name + "'");
    // The affine form's reads (a derived or bound value).
    auto terms = [&](const Lin<F> &L) {
      if (n.domain != d_.index)
        fail("circuit of domain " + d_.name + " reads the derived value '" +
             n.name + "' of another domain");
      for (const auto &t : L.terms) {
        // A circuit reads an operator through its circuit expansion only.
        for (const auto &op : t.chain)
          if (!circuit_expandable(*op))
            fail("derived value '" + n.name + "' read by a circuit applies "
                 "the structured operator '" + op->name + "', which has no "
                 "circuit expansion (OpSpec::emit or a staged transform)");
        need(t.node, keys);
      }
    };
    auto pub = [&]() {
      if (n.type.base == Base::kBytes)
        fail("circuit of domain " + d_.name + " reads the Bytes statement '" +
             n.name + "'; read it through a public computation");
      same_field(id, "public value");
      keys.insert({id, false});
    };
    std::visit(
        Visit{
            [&](const typename Pl::Late &) {
              if (n.domain != d_.index)
                fail("circuit of domain " + d_.name + " reads the late value '" +
                     n.name + "' of another domain; read its public message");
              keys.insert({id, true});
            },
            [&](const typename Pl::BitView &) {
              if (n.domain != d_.index)
                fail("circuit of domain " + d_.name + " reads the bit view '" +
                     n.name + "' of another domain");
              views_read_.insert(id);
            },
            [&](const typename Pl::Defined &x) {
              if (x.def == nullptr)
                fail("circuit of domain " + d_.name + " reads the derived value '" +
                     n.name + "' of another domain");
              std::visit(
                  Visit{[&](const ExprDef<F> &e) {
                          if (n.domain != d_.index)
                            fail("circuit of domain " + d_.name +
                                 " reads the expression value '" + n.name +
                                 "' of another domain");
                          for (size_t r : expr_deps(e.e)) need(r, keys);
                        },
                        [&](const Affine<F> &) { terms(expr(id)); },
                        [&](const Wiring &) { terms(expr(id)); }},
                  *x.def);
            },
            [&](const typename Pl::Bound &) { terms(expr(id)); },
            [&](const typename Pl::Challenge &) { pub(); },
            [&](const typename Pl::Public &) { pub(); },
            [&](const typename Pl::RealPub &) { fail("circuit reads a realization's weights as a value"); },
            [&](const typename Pl::Cell &) {
              if (n.domain != d_.index)
                fail("circuit of domain " + d_.name + " reads '" + n.name +
                     "' of another domain");
            }},
        *pl);
  }

  // The wires of value ID's view, recorded in the emission's walk.
  Wires view(const CLogic &lc, size_t id) const {
    Wires w = view_wires(lc, id);
    if (walk_ != nullptr) walk_->view(id, walk_wires(w));
    return w;
  }
  // Circuit wires as the walk's wires 0 + 1 x.
  std::vector<typename EmitWalk<F>::Wire> walk_wires(const Wires &w) const {
    std::vector<typename EmitWalk<F>::Wire> out;
    out.reserve(w.size());
    for (size_t x : w)
      out.push_back({d_.field().zero(), d_.field().one(), x});
    return out;
  }
  // Whether value ID's view reads its inputs only (a committed cell, a
  // public value or a bit view).
  bool input_view(size_t id) const {
    const auto pl = placement(id);
    return pl && std::visit(
                     Visit{[](const typename Pl::Cell &) { return true; },
                           [](const typename Pl::Public &) { return true; },
                           [](const typename Pl::Challenge &) { return true; },
                           [](const typename Pl::BitView &) { return true; },
                           [](const typename Pl::Late &) { return false; },
                           [](const typename Pl::RealPub &) { return false; },
                           [](const typename Pl::Bound &) { return false; },
                           [](const typename Pl::Defined &) { return false; }},
                     *pl);
  }
  // The Boolean check x (x - 1) = 0 on value ID's view x, its entry's
  // block in the walk (when emitted here): the steps n = ones - x, of wire
  // -N for N = x - 1, and the root x n, of wire -M for M = x N.
  void bool_view_check(const CLogic &lc, size_t id) {
    using W = typename EmitWalk<F>::Wire;
    const F &f = d_.field();
    if (walk_ != nullptr) walk_->begin_block();
    const Wires w = view(lc, id);
    std::vector<W> nw, mw;
    std::vector<size_t> z;
    for (size_t x : w) {
      const size_t one = lc.konst(lc.one());
      const size_t N = lc.sub(x, one);
      const size_t M = lc.mul(x, N);
      z.push_back(lc.assert0(M));
      nw.push_back({f.zero(), f.mone(), N});
      mw.push_back({f.zero(), f.mone(), M});
    }
    if (walk_ == nullptr) return;
    const size_t x = walk_->last_view(id);
    const size_t n = walk_->step(EmitWalk<F>::kViewNot, x, SIZE_MAX, std::move(nw));
    const size_t r = walk_->step(EmitWalk<F>::kViewMul, x, n, std::move(mw));
    walk_->end_block(r, std::move(z));
  }
  // The Boolean check x - x x = 0 on Bit cell ID, its entry's block in the
  // walk (when emitted here): the cell's view x, the steps m = x x (wire
  // M), s = -m (wire -M) and the root x + s (wire T = x - M).
  void bool_cell_check(const CLogic &lc, size_t id) {
    using W = typename EmitWalk<F>::Wire;
    const F &f = d_.field();
    if (walk_ != nullptr) walk_->begin_block();
    const Wires &w = cell_wires_.at(id);
    std::vector<W> mw, sw, tw;
    std::vector<size_t> z;
    for (size_t x : w) {
      const size_t M = lc.mul(x, x);
      const size_t T = lc.sub(x, M);
      z.push_back(lc.assert0(T));
      mw.push_back({f.zero(), f.one(), M});
      sw.push_back({f.zero(), f.mone(), M});
      tw.push_back({f.zero(), f.one(), T});
    }
    if (walk_ == nullptr) return;
    const size_t x = walk_->view(id, walk_wires(w));
    const size_t m = walk_->step(EmitWalk<F>::kCellMul, x, x, std::move(mw));
    const size_t s = walk_->step(EmitWalk<F>::kCellNeg, m, SIZE_MAX, std::move(sw));
    const size_t r = walk_->step(EmitWalk<F>::kCellAdd, x, s, std::move(tw));
    walk_->end_block(r, std::move(z));
  }
  Wires view_wires(const CLogic &lc, size_t id) const {
    const Node &n = nodes()[id];
    const auto pl = placement(id);
    if (!pl) fail("circuit reads unsupported value '" + n.name + "'");
    // An affine form's wires: per term, the view through its operators,
    // scaled and summed.
    auto affine = [&](const Lin<F> &e) {
      Wires out(e.n);
      for (size_t k = 0; k < e.terms.size(); ++k) {
        const auto &t = e.terms[k];
        Wires w = view(lc, t.node);
        for (const auto &op : t.chain) w = expand(lc, *op, w);
        for (size_t i = 0; i < e.n; ++i) {
          const size_t s = lc.mul(t.scale, w[i]);
          out[i] = k == 0 ? s : lc.add(out[i], s);
        }
      }
      return out;
    };
    return std::visit(
        Visit{
            [&](const typename Pl::Late &l) {
              const Wires &t = pub_wires_.at({id, true});
              const Wires &p = cell_wires_.at(l.pad);
              Wires out(n.n);
              for (size_t i = 0; i < n.n; ++i) out[i] = lc.sub(t[i], p[i]);
              return out;
            },
            [&](const typename Pl::Defined &x) {
              if (x.def == nullptr)
                fail("circuit of domain " + d_.name + " reads the derived value '" +
                     n.name + "' of another domain");
              return std::visit(
                  Visit{[&](const Wiring &w) {
                          // A wiring: the source wires themselves.
                          std::map<size_t, Wires> part;
                          Wires out(w.srcs.size());
                          for (size_t i = 0; i < out.size(); ++i) {
                            const auto [node, k] = w.srcs[i];
                            if (node == kZeroCoordinate) {
                              out[i] = lc.konst(lc.elt(0));
                              continue;
                            }
                            auto it = part.find(node);
                            if (it == part.end())
                              it = part.emplace(node, view(lc, node)).first;
                            out[i] = it->second.at(k);
                          }
                          return out;
                        },
                        [&](const ExprDef<F> &e) {
                          // An expression value: emitted in place, once per
                          // build.
                          Wires out;
                          for (const auto &b : (*emitter_)(e.e))
                            out.push_back(emitter_->wire(b));
                          return out;
                        },
                        [&](const Affine<F> &) { return affine(expr(id)); }},
                  *x.def);
            },
            [&](const typename Pl::Bound &b) { return affine(*b.lin); },
            [&](const typename Pl::Challenge &) { return pub_wires_.at({id, false}); },
            [&](const typename Pl::Public &) { return pub_wires_.at({id, false}); },
            [&](const typename Pl::RealPub &) -> Wires {
              fail("circuit reads a realization's weights as a value");
            },
            [&](const typename Pl::BitView &) { return view_wires_.at(id); },
            [&](const typename Pl::Cell &) { return cell_wires_.at(id); }},
        *pl);
  }

  // Flatten an affine expression into cell and public terms.
  void flatten(const Term<F> &t, std::vector<Flat> &out) const {
    const F &f = d_.field();
    const Node &n = nodes()[t.node];
    if (n.fobj != d_.fobj)
      fail("affine term '" + n.name + "' lies in another field");
    if (d_.circuit_only(t.node))
      fail("affine constraint of domain " + d_.name + " reads '" + n.name +
           "', a value defined by a non-affine expression; only a circuit "
           "reads it");
    // A link's uncommitted input has no cell for a row to read.
    if (d_.link_ && d_.link_->is_input(t.node))
      fail("affine constraint of domain " + d_.name + " reads '" + n.name +
           "', which the link in the exponent takes out of the commitment; "
           "only a circuit reads it");
    // Both parties instantiate operators from public values only.
    for (const auto &op : t.chain)
      for (size_t dep : op->deps)
        if (!is_public(nodes()[dep].kind))
          fail("operator '" + op->name + "' applied to '" + n.name +
               "' reads private value '" + nodes()[dep].name + "'");
    const auto pl = placement(t.node);
    if (!pl) fail("affine constraint reads unsupported value '" + n.name + "'");
    // A derived or bound value: its terms, through its affine form.
    auto terms = [&]() {
      if (n.domain != d_.index)
        fail("derived value '" + n.name + "' read from another domain");
      for (const auto &s : expr(t.node).terms) {
        Term<F> u = s;
        u.scale = f.mulf(t.scale, s.scale);
        u.chain.insert(u.chain.end(), t.chain.begin(), t.chain.end());
        flatten(u, out);
      }
    };
    auto pub = [&]() {
      if (n.type.base == Base::kBytes)
        fail("affine constraint of domain " + d_.name +
             " reads the Bytes statement '" + n.name +
             "'; read it through a public computation");
      out.push_back(Flat{t.scale, t.chain, t.node, Flat::kPublic, 0, n.n});
    };
    std::visit(
        Visit{
            [&](const typename Pl::Defined &) { terms(); },
            [&](const typename Pl::Bound &) { terms(); },
            [&](const typename Pl::Late &l) {
              if (n.domain != d_.index)
                fail("affine constraint of domain " + d_.name + " reads the late "
                     "value '" + n.name + "' of another domain; read its public "
                     "message");
              // x = t - P.
              out.push_back(Flat{t.scale, t.chain, t.node, Flat::kMessage, 0, n.n});
              out.push_back(Flat{f.negf(t.scale), t.chain, l.pad, Flat::kCell,
                                 coord(cells_.at(l.pad)), n.n});
            },
            [&](const typename Pl::Challenge &) { pub(); },
            [&](const typename Pl::Public &) { pub(); },
            [&](const typename Pl::Cell &) {
              if (n.domain != d_.index)
                fail("affine constraint of domain " + d_.name + " reads '" +
                     n.name + "' of another domain");
              out.push_back(Flat{t.scale, t.chain, t.node, Flat::kCell,
                                 coord(cells_.at(t.node)), n.n});
            },
            [&](const typename Pl::BitView &) {
              if (n.domain != d_.index)
                fail("affine constraint of domain " + d_.name +
                     " reads the bit view '" + n.name + "' of another domain");
              // Its bits are packed run inputs; the bit stage reads them.
              out.push_back(Flat{t.scale, t.chain, t.node, Flat::kCell,
                                 coord(view_at_.at(t.node)), n.n});
            },
            [&](const typename Pl::RealPub &) {
              fail("affine constraint reads a realization's weights");
            }},
        *pl);
  }

  // The committed witness coordinate of circuit input I (PackedLayout when
  // bits are packed), before relative packing.
  size_t coord(size_t i) const {
    const size_t c = tplan_->layout->input_L[i];
    check(c != TreeLayout<F>::kNone, "no coordinate for a public input");
    return c;
  }
  // The batches' places in the tree plan's layout: each one's first pad, its
  // tables' node and its table words' coordinates (BatchPlan). The compile
  // and the load of a runtime file, which stores none of them, both call it.
  void place_batches() {
    const auto &N = nodes();
    for (size_t i = 0; i < bplan_.size(); ++i) {
      BatchPlan &bp = bplan_[i];
      bp.pad_coord = coord(bp.pad_input);
      bp.word_at = {};
      for (size_t id : btables_[i]) {
        if (id == BatchSpace::kRun) {
          // The packed run's groups: words of the bit node's parent (an
          // aliased group is the word it aliases).
          const auto &l = *tplan_->layout;
          check(l.bits >= 0,
                "a batch reads the packed run, which has no node");
          const auto &rg = l.region[size_t(l.bits)];
          check(rg.groups * word_bits_ == run_end_ - run_begin_,
                "the packed run's groups");
          bp.table_node = tree_.node_of(word_bits_);
          Positions(rg.group_at).each([&](size_t, size_t at, size_t n) {
            push_positions(bp.word_at, at, n);
          });
          continue;
        }
        bp.table_node = tree_.node_of(degree_of(id));
        const size_t first = cells_.at(id);
        Positions(tplan_->layout->input_L, first, first + N[id].n)
            .each([&](size_t, size_t at, size_t n) {
              check(at != TreeLayout<F>::kNone,
                    "no coordinate for a public input");
              push_positions(bp.word_at, at, n);
            });
      }
    }
  }
  // The link circuit's place in the layout, when the domain has one: its
  // pads' and its private inputs' L positions, and its rows in the plan
  // (TreePlan::second). The compile and the load both call it.
  void place_link() {
    if (!link_circuit_) return;
    LinkCircuit &k = *link_circuit_;
    const TreeLayout<F> &l = *tplan_->layout;
    k.pad_L = coord(k.pad_input);
    for (size_t j = 0; j < k.pads; ++j)
      check(coord(k.pad_input + j) == k.pad_L + j,
            "the link circuit's pads are consecutive cells of the root");
    k.input_L = {};
    push_positions(k.input_L, TreeLayout<F>::kNone, k.c->npub_in);
    uint64_t nodes = 0;
    Positions(k.input, k.c->npub_in, k.c->ninputs)
        .each([&](size_t, size_t in, size_t n) {
          for (size_t j = in; j < in + n; ++j) {
            const size_t at = coord(j);
            push_positions(k.input_L, at);
            if (j >= tplan_->in.run_begin && j < tplan_->in.run_end) {
              check(l.bits >= 0, "the link circuit reads the packed run");
              nodes |= uint64_t(1) << l.bits;
            } else {
              nodes |= uint64_t(1) << l.node_of(at);
            }
          }
        });
    tplan_->second = true;
    tplan_->second_layers = k.c->nl;
    tplan_->second_input = nodes;
  }
  // A Bit cell: a phase-0 Bit variable, or a GF(2) pad in characteristic 2.
  bool bit_cell(size_t id) const {
    const Node &n = nodes()[id];
    if (n.kind == Kind::kPad)
      return d_.resolve(n.pad_space) == Space::kPrime &&
             d_.prime == Space::kPrime;
    return n.type.base == Base::kBit;
  }
  // Committed cells an affine expression term reads.
  void affine_cells(size_t id, std::set<size_t> &out) const {
    const Node &n = nodes()[id];
    const auto pl = placement(id);
    if (!pl) return;
    auto terms = [&]() {
      if (n.domain != d_.index) return;
      for (const auto &t : expr(id).terms) affine_cells(t.node, out);
    };
    std::visit(Visit{[&](const typename Pl::Defined &x) {
                       // An expression value: flatten refuses it.
                       if (x.def != nullptr &&
                           !std::holds_alternative<ExprDef<F>>(*x.def))
                         terms();
                     },
                     [&](const typename Pl::Bound &) { terms(); },
                     [&](const typename Pl::Late &l) { out.insert(l.pad); },
                     [&](const typename Pl::Cell &) { out.insert(id); },
                     [&](const typename Pl::BitView &) { out.insert(id); },
                     [](const typename Pl::Public &) {},
                     [](const typename Pl::Challenge &) {},
                     [](const typename Pl::RealPub &) {}},
               *pl);
  }

  // The affine expression a derived node is, or a bound node is read as.
  const Lin<F> &expr(size_t id) const {
    auto b = d_.bound_.find(id);
    if (b != d_.bound_.end() && plan_.bound.count(id)) return b->second;
    return d_.lins_.at(id);
  }
  // The circuit expansion of an operator without dependencies.
  static Wires expand(const CLogic &lc, const OpSpec<F> &op, const Wires &w) {
    return expand_operator<F>(lc, op, w);
  }
  // The storage-binding checks B1-B5.
  void check_bindings() const;
  // Places each predicate (PredPlan).
  // With DEC (a realized program's), the stored placements and groups, and
  // only the forms they use: affine forms of the predicates placed in
  // affine rows, batched forms of those placed in a batch.
  struct Decisions;
  void place_predicates(const Decisions *dec = nullptr);

  // A measurement hook: CompileOptions::placement_force ("D/NAME=TARGET;...",
  // NAME a predicate's name with '*' matching any characters, or "boolean"
  // for the domain's Boolean checks; TARGET affine, quadratic, circuit or
  // batch) pins what PIN leaves to the rule, so that a benchmark can force
  // each admissible target of a placement and measure it. Empty, it changes
  // nothing.
  Placement forced(const std::string &name, Placement pin) const {
    if (pin != Placement::kAuto) return pin;
    const std::string &spec = plan_.options.placement_force;
    if (spec.empty()) return pin;
    auto match = [](const std::string &pat, const std::string &s) {
      // Glob with '*'.
      std::vector<std::vector<bool>> m(pat.size() + 1,
                                       std::vector<bool>(s.size() + 1));
      m[0][0] = true;
      for (size_t i = 1; i <= pat.size(); ++i)
        for (size_t j = 0; j <= s.size(); ++j)
          m[i][j] = pat[i - 1] == '*'
                        ? (m[i - 1][j] || (j > 0 && m[i][j - 1]))
                        : (j > 0 && m[i - 1][j - 1] && pat[i - 1] == s[j - 1]);
      return bool(m[pat.size()][s.size()]);
    };
    size_t at = 0;
    while (at <= spec.size()) {
      size_t end = spec.find(';', at);
      if (end == std::string::npos) end = spec.size();
      const std::string item = spec.substr(at, end - at);
      at = end + 1;
      const size_t slash = item.find('/'), eq = item.find('=');
      if (slash == std::string::npos || eq == std::string::npos || eq < slash)
        continue;
      if (!match(item.substr(0, slash), d_.name)) continue;
      if (!match(item.substr(slash + 1, eq - slash - 1), name)) continue;
      const std::string t = item.substr(eq + 1);
      if (t == "affine") return Placement::kAffine;
      if (t == "quadratic") return Placement::kQuadratic;
      if (t == "circuit") return Placement::kCircuit;
      if (t == "batch") return Placement::kBatch;
    }
    return pin;
  }

  // ------------------------------------------------- batch candidates --

  // The kind of value a batch operand's leaf reads, by node: a public value
  // (a Bit, or any type), a bit view of committed words, a Bit cell of the
  // packed run, or a committed cell of any type.
  enum class LeafKind : uint8_t {
    kPublicBit,
    kPublic,
    kBitView,
    kRunBit,
    kCell
  };
  // Whether the column round counts the prefix-row test's term
  // (compiler/ligero_choice.h's SUBFIELD_ROWS): exactly when the layout
  // has prefix cells, SUB_CELLS (TreeLayout's prefix masks and flat
  // subfield coordinates) nonzero. This is the condition of the opening
  // test's proved bound, whose column term reads the prefix cells only
  // where there are some (formal/GordieHowe/ProofSystem/PolyTest/
  // Decoded.lean), and of the plan reader (EvalNumsCheck.lean:
  // subfieldRows == (prefixCells != 0)). A domain that declares a
  // subfield but lays out no prefix cell (a field without relative
  // packing: F_p256) is charged no term.
  static bool prefix_term(size_t sub_cells) { return sub_cells != 0; }
  // The same for the laid-out tableau.
  bool prefix_term() const {
    return prefix_term(tplan_->layout->prefix + tplan_->layout->nflat);
  }
  // Before the packing tree is laid out (the opened-columns estimate of
  // coord_bytes): whether the domain can have prefix cells at all, a
  // declared subfield under relative packing.
  bool prefix_term_possible() const {
    return d_.p_.has_subfield && relative_packing<F>();
  }
  // Whether the domain packs bits (characteristic 2, relative packing).
  bool packs_bits() const {
    return F::kCharacteristicTwo && d_.has_subfield && relative_packing<F>() &&
           !d_.no_bit_packing;
  }
  // Under the no_bit_packing ablation in characteristic 2, a Bit cell is a
  // coordinate of the designated subfield, with an explicit Boolean check.
  bool unpacked_bits() const {
    return F::kCharacteristicTwo && d_.no_bit_packing;
  }
  // The kind and degree of the value node ID holds, or why a batch does
  // not read it.
  std::string base_kind(size_t id, LeafKind &k, size_t &deg) const {
    const Node &n = nodes()[id];
    if (is_public(n.kind)) {
      if (n.fobj != d_.fobj)
        return "it reads '" + n.name + "' of another field";
      if (n.type.base == Base::kBytes)
        return "it reads the Bytes statement '" + n.name + "'";
      k = n.type.base == Base::kBit ? LeafKind::kPublicBit : LeafKind::kPublic;
      deg = 0;
      return "";
    }
    if (n.domain != d_.index)
      return "it reads '" + n.name + "' of another domain";
    if (n.kind == Kind::kBitView) {
      const size_t w = n.deps.at(0);
      if (!plan_.cell(w) || nodes()[w].type.base != Base::kSubfield ||
          !in_subfield_region(w))
        return "it reads the bit view '" + n.name +
               "' of a value that is no phase-0 subfield cell";
      k = LeafKind::kBitView;
      deg = degree_of(w);
      return "";
    }
    if (plan_.late(id)) return "it reads the late value '" + n.name + "'";
    if (const ValueDef<F> *x = d_.def(id);
        x != nullptr && n.kind == Kind::kDerived &&
        std::holds_alternative<ExprDef<F>>(*x))
      return "it reads the expression value '" + n.name + "'";
    if (plan_.bound.count(id))
      return "it reads '" + n.name + "', whose storage is a view";
    if (n.kind == Kind::kDerived)
      return "it reads the derived value '" + n.name + "'";
    if (!plan_.cell(id) || n.kind == Kind::kPad || n.kind == Kind::kPadCopy)
      return "it reads '" + n.name + "', which is no phase-0 cell";
    if (n.type.base == Base::kBit && packs_bits()) {
      k = LeafKind::kRunBit;
      deg = 1;
      return "";
    }
    k = LeafKind::kCell;
    deg = degree_of(id);
    return "";
  }
  // The leaves' kinds of the operands of Q, or why a batch does not read
  // them; a wiring view by its sources.
  std::string leaf_kinds(const BatchForm<F> &q,
                         std::set<std::pair<LeafKind, size_t>> &out) const {
    std::set<const ExprNode<F> *> seen;
    std::vector<const ExprNode<F> *> st;
    for (const auto &a : q.atoms) st.push_back(a.get());
    auto one = [&](size_t id) {
      LeafKind k;
      size_t deg = 0;
      const std::string why = base_kind(id, k, deg);
      if (why.empty()) out.insert({k, deg});
      return why;
    };
    while (!st.empty()) {
      const ExprNode<F> *x = st.back();
      st.pop_back();
      if (!seen.insert(x).second) continue;
      for (const auto &k : x->kids) st.push_back(k.get());
      if (x->op != ExprOp::kLin) continue;
      for (const auto &t : x->lin.terms) {
        const Wiring *w = wiring_of(t.node);
        if (w == nullptr) {
          const std::string why = one(t.node);
          if (!why.empty()) return why;
          continue;
        }
        std::set<size_t> bases;
        for (size_t node : w->srcs.nodes()) bases.insert(node);
        for (size_t b : bases) {
          const std::string why = one(b);
          if (!why.empty()) return why;
        }
      }
    }
    return "";
  }
  // The batch class of Q (its evaluator and the node degree of its
  // committed leaves), or why it has none.
  std::string batch_class(const BatchForm<F> &q, BatchEval &eval,
                          size_t &deg) const {
    std::set<std::pair<LeafKind, size_t>> kinds;
    const std::string why = leaf_kinds(q, kinds);
    if (!why.empty()) return why;
    bool bits = false, cells = false, pub_any = false;
    std::set<size_t> degrees;
    for (const auto &[k, d] : kinds) {
      if (k == LeafKind::kRunBit || k == LeafKind::kBitView) {
        bits = true;
        if (k == LeafKind::kBitView) degrees.insert(d);
      } else if (k == LeafKind::kCell) {
        cells = true;
        degrees.insert(d);
      } else if (k == LeafKind::kPublic) {
        pub_any = true;
      }
    }
    if (bits && (cells || pub_any))
      return "it reads Bit values and field values together";
    if (bits) {
      if (degrees.size() > 1)
        return "it reads the bits of words of several degrees";
      for (const auto &m : q.monos)
        if (m.coeff != d_.field().one())
          return "a coefficient of its polynomial lies outside GF(2)";
      eval = BatchEval::kBitSliced;
      // Bit views' words, or the packed run's (the designated subfield's).
      deg = degrees.empty() ? designated_degree<F>() : *degrees.begin();
      if (deg != 8 && deg != 16 && deg != 32)
        return "it reads the bits of GF(2^" + std::to_string(deg) +
               ") words; bit batches read words of 8, 16 or 32 bits";
      return "";
    }
    if (!cells) return "it reads no committed value";
    if (degrees.size() > 1)
      return "its cells lie in subfields of several degrees";
    deg = *degrees.begin();
    eval = deg < field_degree<F>() ? BatchEval::kSubfield : BatchEval::kField;
    return "";
  }
  // The packing tree's chains by cost: for the
  // designated subfield's node B, when it is declared and its default path
  // reaches K through intermediates only, when the edge B < K has more than one admissible chain
  // (PackingTree::candidates) and the domain's placement rates are
  // measured, the chain of least fitted packing cost (the stage rates,
  // prover plus verifier) at the domain's N, B's region in B-coordinates
  // (its own values and its children's words), and M, the positions
  // outside it, unless that beats the default chain by no more than
  // kDefaultMarginPercent; a candidate without a rate takes no part in
  // the choice, and without the default's rate the edge keeps it.
  // Every other edge (GF(2)'s bit stage, a further declared subfield's)
  // keeps its default chain, a forced edge (CompileOptions::forced_chains)
  // its forced chain, and a profile without measured rates or under the
  // unpacked_s0 ablation the default tree.
  // NOTE gets one report line per weighed edge: each candidate's modeled
  // cost and the chain taken.
  std::map<std::pair<size_t, size_t>, std::vector<size_t>> choose_chains(
      const std::vector<size_t> &declared, const std::vector<size_t> &sub,
      const std::vector<size_t> &packed, const std::vector<size_t> &full,
      std::string &note) const {
    std::map<std::pair<size_t, size_t>, std::vector<size_t>> chosen;
    // The provisional pass keeps the default tree, and so does the
    // unpacked_s0 ablation, which commits a root child unpacked.
    if (provisional_pass() || d_.p_.unpacked_s0) return chosen;
    const auto &N = nodes();
    const size_t s0 = designated_degree<F>(), nK = field_degree<F>();
    const PackingTree base =
        PackingTree::plan(nK, s0, F::kCharacteristicTwo, declared, d_.p_.d_max,
                          {}, &plan_.options.forced_chains);
    if (!base.error.empty()) return chosen;
    // Each node's region, bottom up: its own coordinates and its children's
    // groups.
    std::vector<double> region(base.nodes.size(), 0);
    for (size_t id : sub) {
      const int x = base.node_of(degree_of(id));
      if (x > 0) region[size_t(x)] += double(N[id].n);
    }
    for (size_t id : packed) {
      const int x = base.node_of(1);
      if (x > 0) region[size_t(x)] += double(N[id].n);
    }
    double L = 0;
    for (size_t id : full) L += double(N[id].n);
    for (int x : base.bottom_up()) {
      const auto &nd = base.nodes[size_t(x)];
      const double d = double(base.nodes[size_t(nd.parent)].degree / nd.degree);
      if (nd.parent != 0) region[size_t(nd.parent)] += std::ceil(region[size_t(x)] / d);
      L += region[size_t(x)];
    }
    const PlacementRates &rates = d_.p_.rates;
    for (size_t x = 1; x < base.nodes.size(); ++x) {
      const auto &nd = base.nodes[x];
      if (!nd.declared) continue;
      if (nd.degree != s0) continue;
      bool through = true;
      double chain_region = region[x];
      for (int u = nd.parent; u != 0; u = base.nodes[size_t(u)].parent) {
        if (base.nodes[size_t(u)].declared) through = false;
        chain_region += region[size_t(u)];
      }
      if (!through) continue;
      // A forced chain (CompileOptions::forced_chains) takes the edge
      // without a choice.
      if (plan_.options.forced_chains.count({nd.degree, nK}) != 0) continue;
      const auto cands = base.candidates(nd.degree, nK);
      if (cands.size() < 2 || !rates.measured()) continue;
      const double n = region[x], m = L - chain_region;
      std::vector<double> cost;
      std::vector<bool> priced;
      std::vector<std::string> names;
      for (const auto &c : cands) {
        std::string nm;
        for (size_t dg : c) nm += (nm.empty() ? "" : "<") + std::to_string(dg);
        names.push_back(nm);
        record_rate_request(rates.field, "stage " + nm);
        const auto *r = rates.stage.find(c);
        priced.push_back(r != nullptr);
        cost.push_back(r ? r->prover(n, m) + r->verifier(n, m) : 0);
      }
      size_t best = 0;
      for (size_t i = 1; i < cands.size(); ++i)
        if (priced[i] && (!priced[best] || cost[i] < cost[best])) best = i;
      const size_t taken = best != 0 && priced[0] && priced[best] &&
                                   beats_default(cost[best], cost[0])
                               ? best
                               : 0;
      if (taken != 0) chosen[{nd.degree, nK}] = cands[taken];
      std::ostringstream o;
      o << "    chains by cost at N=" << n << " M=" << m
        << " (us, prover + verifier):";
      for (size_t i = 0; i < cands.size(); ++i) {
        char us[32];
        if (priced[i])
          std::snprintf(us, sizeof(us), "%.1f", cost[i]);
        else
          std::snprintf(us, sizeof(us), "no rates");
        o << (i == 0 ? " " : ", ") << names[i] << " " << us
          << (i == 0 ? " (default)" : "");
      }
      o << "; taken " << names[taken] << "\n";
      note += o.str();
    }
    return chosen;
  }

  // The skip width of a batch of class EVAL: 16 bit-sliced, 4 otherwise
  // (the widths the batch rates are measured at).
  static unsigned batch_width(BatchEval eval) {
    return eval == BatchEval::kBitSliced ? 16 : 4;
  }
  // The width a placed batch's kernel runs at: WIDTH, or 1 under the
  // test-only univariate-skip ablation (DomainProfile::no_skip), where the
  // first round is a multilinear round like the others.
  //
  // Under a round target that the compiler meets by strengthening
  // (round_budget), the widest power of two at most WIDTH whose skip
  // challenge meets it: the skip polynomial has degree DEGREE (w - 1) in
  // that challenge, so the round's error is DEGREE (w - 1) / |K| (a false
  // claim's skip polynomial agrees with the claimed one at no more points).
  // Width 1 has no skip challenge to charge and is taken when no wider
  // width meets the target. The batch rates are measured at the default
  // widths: the placement rule's costs are not re-priced at a narrower one.
  unsigned kernel_width(unsigned width, unsigned degree) const {
    if (d_.p_.no_skip) return 1u;
    const auto budget = round_budget();
    if (!budget) return width;
    // The narrowest width the strengthening policy allows
    // (DomainProfile::min_skip_width): a skip that misses the target there
    // keeps that width, and check_own_rounds fails the compile on its
    // round.
    const unsigned least = std::min(width, min_skip_width());
    unsigned w = width;
    while (w > least && uint64_t(degree) * (w - 1) > *budget) w /= 2;
    return w;
  }
  // The numerator B of the per-round target B / |K| that the compiler meets
  // by strengthening the domain's rounds: floor(|K| / 2^(half / 2)) of the
  // profile's target (compiler::power_budget, exact), saturated; none
  // without a target or under the fallback (LigeroTarget::
  // own_round_fallback), where a domain keeps its rounds and plans its
  // tableau at the largest of them.
  std::optional<uint64_t> round_budget() const { return d_.round_budget(); }
  // The policy's narrowest skip width, a power of two (at least 1).
  unsigned min_skip_width() const {
    const unsigned m = std::max(1u, d_.p_.min_skip_width);
    if ((m & (m - 1)) != 0)
      fail("domain " + d_.name + ": min_skip_width " + std::to_string(m) +
           " is no power of two");
    return m;
  }
  // Whether the policy lets a zerocheck point be drawn by coordinates: when
  // it lets a skip narrow at all.
  bool coordinates_allowed() const {
    return min_skip_width() < d_.p_.kNoNarrowSkip;
  }
  // The policy as the failures and the report name it.
  std::string policy_str() const {
    return "min_skip_width = " + std::to_string(min_skip_width()) +
           ", phase grinds up to " + std::to_string(kMaxGrindBits) +
           " bits";
  }
  // Report only: the highest per-round target the domain reaches under its
  // strengthening policy, in half bits, with the numerator over |K| of the
  // round that binds it: the largest of the batches' rounds at the
  // narrowest width the policy allows (a halved width adds a multilinear
  // round; the point by coordinates where the policy has it), the domain's
  // other own rounds, the evaluation test's, and its field's phases at
  // the most grind bits (kMaxGrindBits). No choice reads
  // it; it is in no key and no digest.
  struct Reach {
    uint64_t num = 0;
    std::string round;
    size_t half = 0;
    // Whether NUM is over |K| - 1 (a terminal's or a restricted first
    // round's) and not over |K|.
    bool restricted = false;
  };
  Reach reach() const {
    Reach r;
    // The largest numerator over |K| and the largest over |K| - 1, with
    // their rounds.
    uint64_t num = 0, nz = 0;
    std::string num_round, nz_round;
    auto take = [&](const Bound &b, const std::string &why) {
      const uint64_t n = b > Bound(UINT64_MAX) ? UINT64_MAX : uint64_t(b);
      if (n > num) {
        num = n;
        num_round = why;
      }
    };
    auto take_nz = [&](uint64_t n, const std::string &why) {
      if (n > nz) {
        nz = n;
        nz_round = why;
      }
    };
    auto take_round = [&](const typename OwnRounds::Round &x) {
      if (x.num == Bound(0) && x.nonzero != 0)
        take_nz(x.nonzero, x.name);
      else
        take(x.bound(), x.name);
    };
    for (const auto &bp : bplan_) {
      const auto sh = bp.kernel->shape();
      const uint64_t deg = sh.degree;
      const uint64_t merge = sh.parts.size() > 1 ? sh.parts.size() - 1 : 0;
      const unsigned wn = std::min<unsigned>(sh.width, min_skip_width());
      uint64_t rounds = sh.rounds;
      for (unsigned w = sh.width; w > wn; w /= 2) ++rounds;
      take(Bound(deg * (wn - 1)), "batch.skip of " + bp.name + " at width " +
                                      std::to_string(wn));
      take(Bound(coordinates_allowed() ? std::max<uint64_t>(merge, 1)
                                       : rounds + merge),
           "batch.point of " + bp.name);
      take(Bound(deg + (bp.kernel->selector_free() ? 0 : 1)),
           "batch.round of " + bp.name);
      if (bp.kernel->linear_terminal())
        take_nz(deg, "batch.terminal of " + bp.name);
    }
    for (const auto &x : own_rounds().rounds()) {
      if (x.name.rfind("batch", 0) == 0) continue;
      if (x.name.rfind("phase", 0) == 0) {
        // ceil(S / 2^w) at the most bits w.
        typename OwnRounds::Round at_most = x;
        at_most.grind = kMaxGrindBits;
        take(at_most.bound(), x.name + " at " +
                                  std::to_string(at_most.grind) +
                                  " grind bits");
        continue;
      }
      take_round(x);
    }
    if (lig_)
      for (const auto &x : opening_rounds(*lig_)) take_round(x);
    // The highest half-bit rung both numerators meet, each compared
    // exactly over its own challenge set.
    const auto order = compiler::field_order(d_.field());
    const auto order1 = order.minus_one();
    auto num_ok = [&](size_t h) {
      return compiler::power_budget(order, h, 1) >= std::max<uint64_t>(num, 1);
    };
    auto nz_ok = [&](size_t h) {
      return nz == 0 || compiler::power_budget(order1, h, 1) >= nz;
    };
    size_t h = d_.target_half_max();
    while (h > 0 && !(num_ok(h) && nz_ok(h))) --h;
    r.half = h;
    r.restricted = num_ok(h + 1) && !nz_ok(h + 1);
    r.num = r.restricted ? nz : num;
    r.round = r.restricted ? nz_round : num_round;
    return r;
  }
  // Whether a batch of ROUNDS zerocheck variables and PARTS merged
  // relations draws its zerocheck point one coordinate per challenge point
  // (FieldSkip::coordinate_points): when the point's one-message charge,
  // ROUNDS + PARTS - 1, exceeds the round target. Each coordinate is then a
  // round of error 1 / |K| (the claim is linear in it) and the merging
  // challenge a round of PARTS - 1.
  bool batch_coordinate_points(size_t rounds, size_t parts) const {
    const auto budget = round_budget();
    return budget && coordinates_allowed() &&
           uint64_t(rounds) + (parts > 1 ? parts - 1 : 0) > *budget;
  }
  // Why Q of class EVAL is no batch at skip width WIDTH, or "": its points
  // fit the skip domain, its operand count the evaluator, and its operands
  // are affine views.
  std::string batch_shape_error(const BatchForm<F> &q, BatchEval eval,
                                unsigned width) const {
    const unsigned D = q.degree();
    const size_t pts = size_t(D) * (width - 1) + 1;
    if (F::kCharacteristicTwo && pts > 256)
      return "of degree " + std::to_string(D) + ": D (w - 1) + 1 = " +
             std::to_string(pts) +
             " skip points exceed the 256 of the binary skip subfield";
    if (!F::kCharacteristicTwo &&
        !characteristic_above(d_.field(), Bound(pts)))
      return "of degree " + std::to_string(D) +
             ": its skip points exceed the characteristic";
    if (eval == BatchEval::kBitSliced && q.atoms.size() > kMaxBitOperands)
      return "it has " + std::to_string(q.atoms.size()) +
             " operands, above the bit-sliced kernel's " +
             std::to_string(kMaxBitOperands);
    // The operands' views, every leaf read as zeros.
    std::string why;
    const LeafResolver none = [this](size_t id,
                                     const std::vector<size_t> *coords,
                                     std::vector<SourceRef> &r,
                                     std::string &) {
      r.assign(coords ? coords->size() : nodes()[id].n, SourceRef{});
      return true;
    };
    if (!view_dag<F>(d_.field(), q.atoms, none,
                     eval == BatchEval::kBitSliced, why))
      return why;
    return "";
  }
  // The proof bytes of one committed coordinate, through Ligero's opened
  // columns at an estimated tableau: a coordinate takes 1 / k of a row, and
  // each opened column holds one element of each row; k balances the rows
  // against the opened columns.
  double coord_bytes() const {
    size_t nw = 0;
    for (size_t id = 0; id < nodes().size(); ++id)
      if (nodes()[id].domain == d_.index && plan_.cell(id))
        nw += in_subfield_region(id) ? (nodes()[id].n + 7) / 8
                                     : nodes()[id].n;
    double opened = double(d_.p_.opened());
    double k = 64;
    while (k * k < double(nw) * opened) k *= 2;
    // Under a target, the opened columns of the estimated tableau (N, k) =
    // (rate k, k), to a fixed point of the estimate.
    // The last rung's estimate is at the half-bit rung below it.
    const size_t est_half =
        d_.p_.target && d_.p_.target->set_num != 0 ? d_.round_goal().half
                                                   : d_.p_.target_half();
    for (size_t it = 0; d_.p_.target && it < 4; ++it) {
      const auto c =
          polynomial_test()
              ? compiler::choose_polynomial(
                    d_.p_.rate * size_t(k), size_t(k),
                    compiler::field_order(d_.field()), est_half,
                    prefix_term_possible(), /*products=*/true)
              : compiler::choose_ligero_half(
                    d_.p_.rate * size_t(k), size_t(k),
                    compiler::field_order(d_.field()), est_half,
                    prefix_term_possible());
      if (!c || double(c->t) == opened) break;
      opened = double(c->t);
      k = 64;
      while (k * k < double(nw) * opened) k *= 2;
    }
    return opened * double(F::kBytes) / k;
  }
  // The domain's own rounds besides Ligero's, as numerators over |K|, each
  // charged on its own (the Lean's FieldRoundsLe, formal
  // GordieHowe/ProofSystem/Program/FieldDomain.lean; ForkFigures.lean's
  // batchesNum; FieldClaim.lean's gkrRoundError):
  //   batches       its batches' errors summed: per batch r + D (w - 1) +
  //                 (D + 1) r + 1 (r rounds, degree D, width w; D r in
  //                 place of (D + 1) r with the selector-free claim), the
  //                 merging challenge's parts - 1 when merged, and 2 per
  //                 bit-phase round;
  //   gkr           a GKR round, max(3, 2 gkrWidth), gkrWidth = clog2
  //                 max(wires, inputs) (0 without GKR); a round of the
  //                 single-hand sumcheck, 2 (degree 2 in the challenge);
  //   combinations  one per packing combination (edge of the packing
  //                 tree), summed as one round; with the single-hand front
  //                 end each combination is a round of its own, 1 (a
  //                 combination is its own challenge point, one linear
  //                 condition on fresh weights: tree_zk.h);
  //   phases        per phase, the exact numerators (CompilePlan::charges)
  //                 of its challenges drawn in the domain's field, summed:
  //                 at most the Lean's phaseError times |K|, so a tableau
  //                 planned at it keeps every round at most the phase's.
  // The front end of the V2 parameters (DomainProfile::single_hand,
  // ::product_free) adds rounds, each one challenge point:
  //   batch_terminals  the linear terminals of the batches
  //                    (field_skip.h): D per batch of degree D over |K| -
  //                    1 (a false claim passes for at most D nonzero
  //                    challenges), summed with the batches;
  //   gkr_weights      layer 0's first point, the output weights and the
  //                    layer's assertion weights: 1 (one linear condition
  //                    on fresh elements);
  //   gkr_point        a later layer's first point, the previous layer's
  //                    alpha and the layer's assertion weights: 2, by the
  //                    union of alpha's one value and the weights' one
  //                    linear condition;
  //   gkr_terminal     a layer's terminal challenge: 2 over |K| - 1;
  //   gkr_alpha        the alpha after the last layer, which forms the
  //                    input weights: 1;
  //   frobenius        the Frobenius response's challenges (tree_zk.h's
  //                    TreeRows::frobenius), one point: 1.
  // LAYERS and GKR_ROUNDS count the single-hand sumcheck's layers and
  // rounds (the rounds of each kind, for rounds()).
  //
  // With the single-hand front end the batches are charged round by round
  // (BATCH_ROUNDS, in place of the sum): each entry is one challenge point
  // of a batch's reduction (field_skip.h, batch.h), whose error holds for
  // every transcript before it, so the rounds' errors are not summed.
  //   batch.point       the zerocheck point rho of r coordinates drawn in
  //                     one message, with the merging challenge gamma of a
  //                     merged batch: r + parts - 1 (the claim sum_x eq(rho,
  //                     x) sum_i gamma^i Q_i(x) = 0 is multilinear in rho
  //                     and of degree parts - 1 in gamma);
  //   batch.gamma       under coordinate points, gamma alone: parts - 1;
  //   batch.coordinate  under coordinate points, one coordinate of rho: 1
  //                     (the claim is linear in it);
  //   batch.skip        the skip challenge: D (w - 1), the degree of the
  //                     skip polynomial (none at width 1);
  //   batch.round       a multilinear round: D + 1 (degree D of the
  //                     relation and 1 of the eq factor), or D with the
  //                     selector-free claim (MaskedFieldSkip::
  //                     selector_free: the verifier's claim carries no eq
  //                     factor);
  //   batch.terminal    the linear terminal: D over |K| - 1;
  //   batch.opening     the challenges u combining the terminal operand
  //                     claims into one opening row: 1 (one linear
  //                     condition on fresh elements);
  //   batch.bit         a round of the bit phase: 2.
  // A phase is charged the sum S of its challenges' numerators in the
  // domain's field, at its grind's 2^-w (CompilePlan::phase_grind; one
  // grind at the phase's point covers every field's challenges).
  struct OwnRounds {
    uint64_t batches = 0, gkr = 0, combinations = 0;
    std::map<size_t, Bound> phases;
    // The phases' grinds (CompilePlan::phase_grind).
    std::map<size_t, unsigned> phase_grind;
    bool per_round = false;
    uint64_t batch_terminals = 0;
    uint64_t gkr_weights = 0, gkr_point = 0, gkr_terminal = 0, gkr_alpha = 0;
    uint64_t frobenius = 0;
    // A link in the exponent on its odd domain (link.h): eta, 1 over
    // |K| - 1; in the rescaled case the two rescalings, one point, whose
    // pairs that pass a false claim are conversion_count of the
    // (|K| - 1)^2, at most LINK_CONVERSION over |K| (0 in the exact case:
    // no such round). On its binary domain, the rounds of the link
    // circuit's single-hand sumcheck (LINK_ROUNDS), which run on the odd
    // domain's GKR branch in the binary domain's field: link.gkr.weights,
    // link.gkr.point, link.gkr.round, link.gkr.terminal and link.gkr.alpha,
    // each as its gkr counterpart.
    uint64_t link_eta = 0;
    Bound link_conversion = 0;
    size_t layers = 0, gkr_rounds = 0, nbatches = 0;
    // A round's error NUM / |K| + NONZERO / (|K| - 1), and how many rounds
    // of the kind the domain runs (the batches and the combinations are
    // sums charged as one round each).
    struct Round {
      std::string name;
      size_t count = 0;
      Bound num = 0;
      uint64_t nonzero = 0;
      // The round's grind bits w (a phase's, CompilePlan::phase_grind; 0
      // for every other round): its error is the above times 2^-w.
      unsigned grind = 0;
      // A numerator over |K| the round's error is at most: NONZERO /
      // (|K| - 1) <= (NONZERO + 1) / |K| for |K| > NONZERO, which every
      // field here satisfies; at a grind, ceil of that over 2^w.
      Bound bound() const {
        const Bound b =
            nonzero == 0 ? num : bound_add(num, Bound(nonzero + 1));
        if (grind == 0) return b;
        const Bound d = Bound(uint64_t{1} << grind);
        return (b + d - Bound(1)) / d;
      }
    };
    // Every round, in the order above; a kind the domain does not run is
    // left out.
    std::vector<Round> rounds() const {
      std::vector<Round> out;
      auto put = [&](const char *name, size_t count, Bound num,
                     uint64_t nonzero) {
        if (count != 0) out.push_back(Round{name, count, num, nonzero});
      };
      if (per_round)
        out.insert(out.end(), batch_rounds.begin(), batch_rounds.end());
      else
        put("batches", nbatches != 0 ? 1 : 0, Bound(batches),
            batch_terminals);
      put("gkr.weights", gkr_weights != 0 ? 1 : 0, Bound(gkr_weights), 0);
      put("gkr.point", gkr_point != 0 ? layers - 1 : 0, Bound(gkr_point), 0);
      put("gkr.round", gkr != 0 ? (layers != 0 ? gkr_rounds : 1) : 0,
          Bound(gkr), 0);
      put("gkr.terminal", gkr_terminal != 0 ? layers : 0, Bound(0),
          gkr_terminal);
      put("gkr.alpha", gkr_alpha != 0 ? 1 : 0, Bound(gkr_alpha), 0);
      put("link.eta", link_eta != 0 ? 1 : 0, Bound(0), link_eta);
      put("link.conversion", link_conversion != Bound(0) ? 1 : 0,
          link_conversion, 0);
      out.insert(out.end(), link_rounds.begin(), link_rounds.end());
      if (per_round)
        put("combinations", combinations, Bound(1), 0);
      else
        put("combinations", combinations != 0 ? 1 : 0, Bound(combinations),
            0);
      put("frobenius", frobenius != 0 ? 1 : 0, Bound(frobenius), 0);
      for (const auto &[ph, num] : phases) {
        const auto g = phase_grind.find(ph);
        out.push_back(Round{"phase" + std::to_string(ph), 1, num, 0,
                            g == phase_grind.end() ? 0u : g->second});
      }
      return out;
    }
    // The batches' rounds, one entry per kind and numerator in the order
    // of the header, COUNT summed over the batches.
    std::vector<Round> batch_rounds;
    // The link circuit's rounds on its binary domain (the header's
    // link.gkr.*).
    std::vector<Round> link_rounds;
    void batch_round(const char *name, size_t count, uint64_t num,
                     uint64_t nonzero) {
      if (count == 0 || (num == 0 && nonzero == 0)) return;
      for (auto &x : batch_rounds)
        if (x.name == name && x.num == Bound(num) && x.nonzero == nonzero) {
          x.count += count;
          return;
        }
      batch_rounds.push_back(Round{name, count, Bound(num), nonzero});
    }
  };
  OwnRounds own_rounds() const {
    OwnRounds r;
    r.per_round = d_.p_.single_hand;
    // The kinds in the header's order, each kind's entries by numerator as
    // the batches bring them.
    static const char *const kBatchKinds[] = {
        "batch.point", "batch.gamma", "batch.coordinate", "batch.skip",
        "batch.round", "batch.terminal", "batch.opening", "batch.bit"};
    for (const auto &bp : bplan_) {
      const auto sh = bp.kernel->shape();
      const uint64_t rounds = sh.rounds, deg = sh.degree;
      const uint64_t merge = sh.parts.size() > 1 ? sh.parts.size() - 1 : 0;
      // A multilinear round's bad challenges: the relation's degree, and
      // one more for the eq factor of the prefixed claim.
      const uint64_t round_num = deg + (bp.kernel->selector_free() ? 0 : 1);
      r.batches +=
          rounds + deg * (uint64_t(sh.width) - 1) + round_num * rounds + 1;
      r.batches += merge;
      r.batches += 2 * uint64_t(bp.kernel->bit_phase_rounds());
      if (bp.kernel->linear_terminal()) r.batch_terminals += deg;
      ++r.nbatches;
      if (!r.per_round) continue;
      if (bp.kernel->coordinate_points()) {
        r.batch_round("batch.gamma", 1, merge, 0);
        r.batch_round("batch.coordinate", rounds, 1, 0);
      } else {
        r.batch_round("batch.point", 1, rounds + merge, 0);
      }
      r.batch_round("batch.skip", 1, deg * (uint64_t(sh.width) - 1), 0);
      r.batch_round("batch.round", rounds, round_num, 0);
      if (bp.kernel->linear_terminal())
        r.batch_round("batch.terminal", 1, 0, deg);
      r.batch_round("batch.opening", 1, 1, 0);
      r.batch_round("batch.bit", bp.kernel->bit_phase_rounds(), 2, 0);
    }
    std::stable_sort(r.batch_rounds.begin(), r.batch_rounds.end(),
                     [](const auto &a, const auto &b) {
                       auto rank = [](const std::string &n) {
                         size_t i = 0;
                         while (n != kBatchKinds[i]) ++i;
                         return i;
                       };
                       return rank(a.name) < rank(b.name);
                     });
    if (gkr_ && d_.p_.single_hand) {
      // The single-hand sumcheck (sumcheck/single_hand.h): every round's
      // polynomial has degree 2 in its challenge.
      r.gkr = 2;
      r.layers = circ_->nl;
      for (size_t ly = 0; ly < circ_->nl; ++ly)
        r.gkr_rounds += circ_->l[ly].logw;
      if (r.layers > 0) {
        r.gkr_weights = 1;
        r.gkr_point = r.layers > 1 ? 2 : 0;
        r.gkr_terminal = 2;
        r.gkr_alpha = 1;
      }
      if (r.gkr_rounds == 0) r.gkr = 0;
    } else if (gkr_) {
      size_t wires = 0;
      for (const auto &layer : circ_->l) wires += layer.nw;
      const size_t m = std::max(wires, size_t(circ_->ninputs));
      size_t w = 0;
      while (w < 64 && (uint64_t{1} << w) < m) ++w;
      r.gkr = std::max<uint64_t>(3, 2 * w);
    }
    r.combinations = uint64_t(tree_.bottom_up().size());
    // The Frobenius response runs when the layout has chain cells
    // (TreeLayout's frobenius).
    if (d_.p_.product_free)
      for (int x : tree_.bottom_up()) {
        const auto &nd = tree_.nodes[size_t(x)];
        if (tree_.squaring_chain(x) &&
            tree_.chain_cells(nd.degree,
                              tree_.nodes[size_t(nd.parent)].degree) > 0)
          r.frobenius = 1;
      }
    // The phases: each challenge's numerator, and its grind.
    for (const auto &c : plan_.charges) {
      if (c.field != d_.field_id || c.fobj != d_.fobj) continue;
      r.phases[c.phase] += c.exact;
      // A challenge drawn outside a set U has the event n / (|K| - |U|),
      // which is at most (n + 1) / |K| when (n + 1) |U| <= |K|: with the
      // round-by-round charges the phase lists n + 1, so that the listed
      // numerator over |K| bounds the event exactly. (The published
      // format lists n, as the Lean's phase error reads it.)
      if (r.per_round && c.excluded != Bound(0)) {
        const auto u64 = [](const Bound &b) {
          return b > Bound(UINT64_MAX) ? UINT64_MAX : uint64_t(b);
        };
        if (!compiler::excluded_within_unit(compiler::field_order(d_.field()),
                                            u64(c.exact), u64(c.excluded)))
          fail("domain " + d_.name + ": the challenge '" + c.label +
               "' avoids a set too large for its field");
        r.phases[c.phase] += 1;
      }
    }
    for (const auto &[ph, n] : r.phases)
      if (const auto g = plan_.phase_grind.find(ph);
          g != plan_.phase_grind.end())
        r.phase_grind[ph] = g->second;
    if (d_.link_) {
      r.link_eta = 1;
      if (!d_.link_->shape.exact) {
        // count / (p - 1)^2 <= ceil(count p / (p - 1)^2) / p.
        const Bound p = d_.link_->p;
        const Bound den = (p - Bound(1)) * (p - Bound(1));
        const Bound count = link::conversion_count(
            p, d_.link_->shape.qbits, d_.link_->shape.group_bits);
        r.link_conversion = (count * p + den - Bound(1)) / den;
      }
    }
    if (link_circuit_) {
      const Circuit<F> &c = *link_circuit_->c;
      const size_t rounds = link_circuit_->rounds();
      auto put = [&](const char *name, size_t count, uint64_t num,
                     uint64_t nonzero) {
        if (count != 0)
          r.link_rounds.push_back(
              typename OwnRounds::Round{name, count, Bound(num), nonzero});
      };
      put("link.gkr.weights", c.nl > 0 ? 1 : 0, 1, 0);
      put("link.gkr.point", c.nl > 1 ? c.nl - 1 : 0, 2, 0);
      put("link.gkr.round", rounds, 2, 0);
      put("link.gkr.terminal", c.nl, 0, 2);
      put("link.gkr.alpha", c.nl > 0 ? 1 : 0, 1, 0);
    }
    return r;
  }
  // The largest of the domain's own rounds besides Ligero's: the masked
  // inner-product rounds, the test round's 1 and the phases' sums, as a
  // numerator over |K| (OwnRounds::Round::bound), saturated.
  uint64_t own_round_max(const OwnRounds &r) const {
    uint64_t m = 1;
    for (const auto &x : r.rounds()) {
      const Bound b = x.bound();
      m = std::max(m, b > Bound(UINT64_MAX) ? UINT64_MAX : uint64_t(b));
    }
    return m;
  }
  // Whether the round X, of error NUM / |K| + NONZERO / (|K| - 1), meets the
  // target G, compared in integers: NUM (|K| - 1) + NONZERO |K| over
  // |K| (|K| - 1) (NUM over |K|, or NONZERO over |K| - 1, when the other is
  // zero).
  // A round of grind w (a ground phase's) has its error over 2^w more:
  // NUM over |K| 2^w.
  bool round_meets(const typename OwnRounds::Round &x,
                   const compiler::RoundGoal &g) const {
    using compiler::FieldOrder;
    const FieldOrder order = compiler::field_order(d_.field());
    if (x.grind != 0) {
      check(x.nonzero == 0, "a ground round has no numerator over |K| - 1");
      FieldOrder num;
      Bound b = x.num;
      const Bound mask = Bound(UINT64_MAX);
      do {
        num.limbs.push_back(uint64_t(b & mask));
        b = b >> 64u;
      } while (b != Bound(0));
      return g.meets(num, order.shl(x.grind), 1);
    }
    auto wide = [](Bound b) {
      FieldOrder o;
      const Bound mask = Bound(UINT64_MAX);
      do {
        o.limbs.push_back(uint64_t(b & mask));
        b = b >> 64u;
      } while (b != Bound(0));
      return o;
    };
    if (x.nonzero == 0) return g.meets(wide(x.num), order, 1);
    const FieldOrder order1 = order.minus_one();
    if (x.num == Bound(0))
      return g.meets(FieldOrder::of_u64(x.nonzero), order1, 1);
    return g.meets(wide(x.num).times(order1).plus(order.times(x.nonzero)),
                   order.times(order1), 1);
  }
  // A round's error as the failures print it.
  static std::string round_str(const typename OwnRounds::Round &x) {
    if (x.grind != 0)
      return bound_str(x.num) + "/(|K| 2^" + std::to_string(x.grind) + ")";
    if (x.nonzero == 0) return bound_str(x.num) + "/|K|";
    if (x.num == Bound(0)) return std::to_string(x.nonzero) + "/(|K| - 1)";
    return bound_str(x.num) + "/|K| + " + std::to_string(x.nonzero) +
           "/(|K| - 1)";
  }
  // The target the tableau C was planned at as an exact number: a
  // fallback's GOAL_NUM / |K|, the profile's last rung (LigeroTarget::
  // set_num), or the half-bit rung.
  compiler::RoundGoal planned_goal(const compiler::LigeroChoice &c) const {
    if (c.goal_num != 0)
      return compiler::RoundGoal{0, c.goal_num,
                                 compiler::field_order(d_.field())};
    if (d_.p_.target && d_.p_.target->set_num != 0) return d_.round_goal();
    return compiler::RoundGoal{c.half, 0, {}};
  }
  // Whether one of the domain's own rounds misses the profile's target.
  bool own_rounds_out_of_reach() const {
    const compiler::RoundGoal g = d_.round_goal();
    for (const auto &x : own_rounds().rounds())
      if (!round_meets(x, g)) return true;
    return false;
  }
  // The evaluation test's rounds between the batching and the column round
  // of the choice C (LigeroMode::poly_evaluation; ligero_choice.h), as
  // rounds of error NUM / |K| + NONZERO / (|K| - 1), in the protocol's
  // order; none under another opening test:
  //   ligero.eval.gamma   gamma with alphal, one message: 2;
  //   ligero.eval.rho     rho: 1;
  //   ligero.eval.round1  the first sumcheck round: 2 over |K| - 1 when its
  //                       challenge is drawn from K without 1 (the cube
  //                       k - t is no power of two), else 2;
  //   ligero.eval.round   each of the other EVAL_ROUNDS - 1 rounds: 2.
  // The list holds for the evaluation test with gamma in the witness rows'
  // coefficients only under the argument by cases of ligero_choice.h's
  // choose_polynomial (each round the larger of the near and the far
  // case's charge, not their sum), which the Lean development proves;
  // without it the sumcheck rounds would be 3 / |K|.
  // check_own_rounds compares each with the tableau's target as it does
  // the domain's own rounds: a round over |K| - 1 by its numerator plus one
  // (OwnRounds::Round::bound), so every one of them is within the largest
  // target a domain with a batch or a GKR circuit reaches, 3 / |K|.
  std::vector<typename OwnRounds::Round> opening_rounds(
      const compiler::LigeroChoice &c) const {
    std::vector<typename OwnRounds::Round> out;
    if (c.masking != LigeroMasking::kPolynomial || !c.evaluation) return out;
    out.push_back({"ligero.eval.gamma", 1, Bound(2), 0});
    out.push_back({"ligero.eval.rho", 1, Bound(1), 0});
    if (c.eval_rounds > 0)
      out.push_back({"ligero.eval.round1", 1,
                     Bound(c.eval_first_restricted ? 0 : 2),
                     uint64_t(c.eval_first_restricted ? 2 : 0)});
    if (c.eval_rounds > 1)
      out.push_back({"ligero.eval.round", c.eval_rounds - 1, Bound(2), 0});
    return out;
  }
  // Every round of the domain besides Ligero's (OwnRounds::rounds: its
  // batches summed or round by round, a GKR round and, with the single-hand
  // sumcheck, its points and terminals, its packing combinations, the
  // Frobenius response, each phase's challenges in the domain's field)
  // meets the target the tableau C was planned at (planned_goal), compared
  // exactly (round_meets): a round of NUM bad challenges over |K| meets the
  // half-bit rung 2^-(HALF / 2) when NUM^2 2^HALF <= |K|^2, one of NONZERO
  // over |K| - 1 when NONZERO^2 2^HALF <= (|K| - 1)^2, and either meets the
  // last rung n / (M - 1) when its numerator times M - 1 is at most n
  // times its challenge set. A miss fails the compile, naming the round.
  // With the selector-free claim a multilinear round of a batch of degree 2
  // has 2 bad challenges, and the terminals' 2 / (|K| - 1) are then the
  // largest rounds of a domain with a batch or a GKR circuit: the last
  // half-bit rung such a domain reaches is the largest with 2^-(HALF / 2)
  // >= 2 / (|K| - 1), and the last rung of the ladder is 2 over the
  // challenge set.
  // Under a round target the compiler meets by strengthening
  // (round_budget), every choice above took its strongest form when none
  // met the target (kernel_width, batch_coordinate_points; the challenges'
  // pass fails on its own), so the largest round left is the domain's
  // smallest reachable error, which the failure names.
  // The evaluation test's rounds between the batching and the columns
  // (opening_rounds) are compared the same way, after the domain's own: a
  // miss fails the compile, naming the round.
  void check_own_rounds(const compiler::LigeroChoice &c) const {
    const auto order = compiler::field_order(d_.field());
    const compiler::RoundGoal g = planned_goal(c);
    const uint64_t budget = g.budget(order);
    const std::string goal =
        c.goal_num != 0 ? std::to_string(c.goal_num) + "/|K|" : g.str();
    for (const auto &x : own_rounds().rounds()) {
      if (round_meets(x, g)) continue;
      const std::string name =
          x.name == "batches" ? "batches"
          : x.name == "gkr.round" ? "GKR"
          : x.name == "combinations" ? "packing combinations"
                                     : x.name;
      if (x.name.rfind("phase", 0) == 0)
        fail("domain " + d_.name + ": phase " + x.name.substr(5) +
             "'s challenges in its field, " + round_str(x) +
             ", exceed the Ligero target " + goal);
      fail("domain " + d_.name + ": its " + name + " round, " +
           round_str(x) + ", exceeds the Ligero target " + goal +
           " (each round is charged on its own)" +
           (round_budget()
                ? "; the target's numerator is " + std::to_string(budget) +
                      "/|K| and no strengthening of the round is left under "
                      "the domain's strengthening policy (" + policy_str() +
                      "): the domain's smallest reachable per-round error is " +
                      std::to_string(own_round_max(own_rounds())) + "/|K|"
                : std::string()));
    }
    for (const auto &x : opening_rounds(c)) {
      if (round_meets(x, g)) continue;
      fail("domain " + d_.name + ": the evaluation test's round " + x.name +
           ", " + round_str(x) + ", exceeds the Ligero target " + goal +
           " (each round is charged on its own)");
    }
  }
  // The Ligero parameters of the domain under its profile's target: over
  // the profile's block grid and the low-degree repetitions rho in {1, 2,
  // 3}, each candidate block_enc's tableau (N, k) at the profile's rate
  // with the opened columns, masking and agreement threshold of
  // compiler::choose_ligero at rho (whose column round meets the target
  // on its own), and of those the one
  // with the smallest predicted proof. The prediction is LigeroParam's
  // estimate at the candidate's opened columns, masking and repetitions,
  // for the committed size of the tree's layout at the candidate's row
  // width (the subfield prefix padded to whole rows), with the subfield
  // rows' opened entries at the subfield's width and the others at the
  // field's. Candidates are evaluated in the order of their estimate at a
  // lower bound on t (the column round at the least threshold A = k), until
  // that bound cannot beat the best. The repetitions: rho = 1 unless a
  // larger rho predicts a proof more than 5% smaller (kLdtRepsSaving), and
  // then the rho of the smallest prediction.
  static constexpr double kLdtRepsSaving = 0.05;
  static constexpr size_t kMaxLdtReps = 3;
  // The polynomial opening test's parameters (DomainProfile::
  // polynomial_test) under the profile's target.
  //
  // Candidates: over the inverse rates r from the profile's rate to its
  // rate_max (the profile's rate alone when rate_max is no larger or
  // block_enc is fixed) and the profile's block grid at r, the tableau
  // (N, k) that a grid's block_enc names at r (compiler::tableau_of; the
  // test's rows are k + N long), with the parameters of
  // compiler::choose_polynomial at rho repetitions of the batching round
  // (every round of which meets the target on its own).
  //
  // A candidate's bytes are LigeroParam's estimate for the committed size
  // of the tree's layout at the candidate's row width, with the subfield
  // rows' opened entries at the subfield's width and the others at the
  // field's. Its cells are its committed rows times the cells its encoder
  // computes per row (compiler::encoded_cells): the prover's work in the
  // commitment.
  //
  // The choice at rho repetitions:
  //   1. the reference is the choice at the profile's rate: among that
  //      rate's candidates whose bytes are within 1% of the least
  //      (kShortRowMargin), the one of the fewest cells (the prover encodes
  //      and hashes fewer cells for bytes the prediction cannot tell
  //      apart);
  //   2. a candidate is admitted when its cells are at most work_percent /
  //      100 times the reference's, or its bytes at most 1 - saving_percent
  //      / 100 times the reference's (the prover-work guard; the reference
  //      is admitted); and, when it has more cells than the reference, only
  //      if the fraction of the reference's bytes it saves is at least
  //      saving_per_work_percent / 100 times the fraction of cells it adds
  //      (the exchange rate of bytes for prover work);
  //   3. among the admitted candidates whose bytes are within 1% of the
  //      least admitted bytes, the one of the fewest cells.
  // Candidates are evaluated in the order of their bytes at lower bounds on
  // t (the column round at the least cutoff, 2k) and on the batching degree
  // (0), until that bound cannot be within the margin; a candidate whose
  // bounds on bytes and cells rule out its admission is not evaluated.
  // rho = 1 unless rho = 2 predicts a proof more than 5% smaller
  // (kLdtRepsSaving) or rho = 1 has no parameters.
  //
  // The evaluation test (DomainProfile::evaluation_test): the same search
  // over the evaluation test's tableaus (one repetition;
  // compiler::choose_polynomial's EVALUATION), under the same guard against
  // the same reference (the choice at the profile's rate without the
  // evaluation test).
  //
  // Under a forced rate (CompileOptions::tableau_rate, a measurement) the
  // candidates are that rate's and the choice is step 1's.
  static constexpr size_t kMaxBatchReps = 2;
  static constexpr double kShortRowMargin = 0.01;
  // A candidate of the search with its predicted bytes and its cells.
  struct PolynomialCandidate {
    compiler::LigeroChoice choice;
    size_t rate = 0;
    uint64_t bytes = 0, cells = 0;
    size_t rows = 0;
  };
  // One line per inverse rate of the search, when the environment variable
  // GH_TABLEAU_FRONTIER is set: step 1's choice among that rate's
  // candidates, with the reference's bytes and cells, whether the guard
  // admits it and whether it is the domain's choice.
  void print_frontier(size_t reps, const PolynomialCandidate &c,
                      const PolynomialCandidate &ref, bool admitted,
                      bool chosen) const {
    std::fprintf(stderr,
                 "GH_TABLEAU_FRONTIER domain=%s field=%s reps=%zu "
                 "eval=%d rate=%zu "
                 "N=%zu k=%zu t=%zu s=%zu cutoff=%zu rows=%zu bytes=%llu "
                 "cells=%llu ref_bytes=%llu ref_cells=%llu admitted=%d "
                 "chosen=%d\n",
                 d_.name.c_str(), d_.p_.field_name.c_str(), reps,
                 c.choice.evaluation ? 1 : 0, c.rate,
                 c.choice.N, c.choice.k, c.choice.t, c.choice.s, c.choice.A,
                 c.rows, (unsigned long long)c.bytes,
                 (unsigned long long)c.cells, (unsigned long long)ref.bytes,
                 (unsigned long long)ref.cells, admitted ? 1 : 0,
                 chosen ? 1 : 0);
  }
  compiler::LigeroChoice choose_tableau_polynomial(const TreeInputs &ti) const {
    const F &f = d_.field();
    const auto order = compiler::field_order(f);
    const compiler::LigeroTarget target = *d_.p_.target;
    const TreeLayout<F> unaligned(f, tree_, ti, circ_->ninputs, circ_->npub_in,
                                  gkr_pads(), 0, d_.p_.unpacked_s0,
                                  d_.p_.product_free);
    const size_t nq = layer_products() +
                      (unaligned.frobenius() ? 0 : unaligned.nquad) +
                      circ_->input_products.size();
    const bool packed = !tree_.nodes[0].children.empty();
    const size_t sub_cells = unaligned.prefix + unaligned.nflat;
    // The inverse rates searched.
    const auto &rate_by_domain = plan_.options.domain_tableau_rate;
    const auto own_rate = rate_by_domain.find(d_.name);
    const size_t forced_rate = own_rate != rate_by_domain.end()
                                   ? own_rate->second
                                   : plan_.options.tableau_rate;
    const size_t rate_lo = forced_rate != 0 ? forced_rate : d_.p_.rate;
    const size_t rate_hi =
        forced_rate != 0 || d_.p_.block_enc_fixed != 0
            ? rate_lo
            : std::max(rate_lo, d_.p_.rate_max);
    const bool frontier = std::getenv("GH_TABLEAU_FRONTIER") != nullptr;
    // The predicted bytes, the committed rows and the cells of the tableau
    // (N, k) at T opened columns, the batching degree S and REPS
    // repetitions; none when it has no layout.
    struct Size {
      uint64_t bytes, cells;
      size_t rows;
    };
    // TEST names the opening test of a candidate: kFirst the polynomial
    // test, kEval the evaluation test (sigma, two coefficients per sumcheck
    // round and E in place of Z).  A T at which the evaluation test's cube
    // k - t is one more than a power of two is sized at T + 1, as
    // choose_polynomial takes it (a lower bound on t stays one: the least
    // admitted t at or above it is no smaller).
    enum : int { kFirst = 0, kEval = 2 };
    // The denominator of a rational target GOAL_NUM / *GOAL_DEN (the last
    // rung); null: GOAL_NUM is over |K| (a fallback), or the target is a
    // half-bit rung.
    const compiler::FieldOrder *goal_den = nullptr;
    // The column round's grind under the evaluation test (DomainProfile::
    // column_grind_bits), at the evaluation test's candidates only.
    const unsigned grind = d_.p_.column_grind_bits;
    auto size_of = [&](size_t N, size_t k, size_t t, size_t s, size_t reps,
                       int test, unsigned gw) -> std::optional<Size> {
      if (test == kEval && k >= t + 3 && ((k - t - 1) & (k - t - 2)) == 0)
        ++t;
      if (k <= t) return std::nullopt;
      const size_t w = k - t;
      const size_t prefix_padded = (sub_cells + w - 1) / w * w;
      const size_t nw =
          packed ? unaligned.nw - sub_cells + prefix_padded : unaligned.nw;
      LigeroMode mode{true, LigeroMasking::kPolynomial, reps, k, s};
      mode.salt_bytes = d_.p_.leaf_salt_bytes;
      mode.poly_evaluation = test == kEval;
      mode.grind_bits = test == kEval ? gw : 0;
      LigeroParam<F, Hash> p(typename LigeroParam<F, Hash>::LayoutOnly{}, nw,
                             nq, d_.p_.rate, t, mode);
      const size_t sz = p.layout(k + N);
      if (sz == SIZE_MAX) return std::nullopt;
      // The rows whose opened entries are sent (the rows fstar and u, R
      // under the evaluation test, are computed by the verifier).
      const uint64_t sent = p.sent_rows();
      const uint64_t sub_rows = packed ? prefix_padded / w : 0;
      const uint64_t all_sub = sent * t * F::kSubFieldBytes;
      const uint64_t exact = uint64_t(t) * (sub_rows * F::kSubFieldBytes +
                                            (sent - sub_rows) * F::kBytes);
      return Size{uint64_t(sz) - all_sub + exact,
                  uint64_t(p.nrow) *
                      compiler::encoded_cells(d_.p_.block_grid, k + N),
                  p.nrow};
    };
    // The search over the tableaus of the polynomial test (OWN_TEST kFirst)
    // or of the evaluation test (kEval) with the column round ground by W
    // bits (0: none; the evaluation test's only): its choice and its
    // predicted bytes. BYTE_CAP, when set, is kFasterProver's: the
    // evaluation test's candidates are those of predicted bytes at most it,
    // and the choice the one of the fewest cells (compiler::GrindGain).
    auto search = [&](size_t half, uint64_t goal_num, const int own_test,
                      unsigned w, std::optional<uint64_t> byte_cap)
        -> std::pair<std::optional<compiler::LigeroChoice>, uint64_t> {
      const bool eval = own_test == kEval;
      // The grind of a candidate of TEST.
      auto grind_of = [&](int test) { return test == kEval ? w : 0u; };
      // The least t at which (2k - 1)_t / (N)_t meets the target: the
      // column round is at least that at any cutoff (a >= 2k), so no
      // parameters at (N, k) open fewer. The target is widened by 2^-30
      // for the long double's rounding.
      // Under the evaluation test the cutoff is at least k + 1, and the
      // bound is (k)_t / (N)_t; a grind of w bits divides it by 2^w.
      auto t_lower = [&](size_t N, size_t k, int test) -> size_t {
        const long double goal =
            (goal_num != 0
                 ? (long double)goal_num *
                       std::exp2l(-(long double)(goal_den != nullptr
                                                     ? goal_den->log2()
                                                     : order.log2()))
                 : std::exp2l(-(long double)half / 2)) *
            std::exp2l((long double)grind_of(test)) *
            (1 + std::ldexp((long double)1, -30));
        const size_t top = test == kEval ? k + 1 : 2 * k;
        long double r = 1;
        for (size_t t = 1; t <= k && t <= N; ++t) {
          r *= (long double)(top - t) / (N - (t - 1));
          if (r <= goal) return t;
        }
        return k;
      };
      // A tableau with the lower bounds on its bytes and its cells.
      struct Cand {
        uint64_t bound, cells_bound;
        size_t rate, N, k;
      };
      // The grid's tableaus at the inverse rate RATE.
      auto cands_at = [&](size_t rate, size_t reps, int sec) {
        std::vector<Cand> cands;
        const std::vector<size_t> grid =
            d_.p_.block_enc_fixed != 0
                ? std::vector<size_t>{d_.p_.block_enc_fixed}
                : compiler::block_candidates(d_.p_.block_grid, rate,
                                             d_.p_.max_block_enc);
        for (size_t e : grid) {
          const auto nk = compiler::tableau_of(e, rate);
          if (!nk) continue;
          const auto [N, k] = *nk;
          if (N < 2 * k) continue;
          const auto b =
              size_of(N, k, t_lower(N, k, sec), 0, reps, sec, grind_of(sec));
          if (b) cands.push_back({b->bytes, b->cells, rate, N, k});
        }
        return cands;
      };
      // Among CANDS, in the order of their bounds: the admitted candidates
      // (ADMIT, given the bounds on a candidate's bytes and cells whether
      // it can be admitted, and given its bytes and cells whether it is)
      // whose bytes are within the margin of the least admitted bytes, and
      // of those the one of the fewest cells, then the fewest bytes, then
      // the lowest rate and the shortest row. Under BYTE_CAP (of the
      // evaluation test's candidates only) the admitted candidates of bytes
      // at most the cap in place of the margin.
      auto pick = [&](std::vector<Cand> cands, size_t reps, int sec,
                      const std::function<bool(uint64_t, uint64_t)> &admit)
          -> std::optional<PolynomialCandidate> {
        std::stable_sort(
            cands.begin(), cands.end(),
            [](const Cand &a, const Cand &b) { return a.bound < b.bound; });
        std::vector<PolynomialCandidate> solved;
        uint64_t least = UINT64_MAX;
        const bool capped = byte_cap.has_value() && sec == kEval;
        auto within = [&](uint64_t b) {
          if (capped) return b <= *byte_cap;
          return least == UINT64_MAX ||
                 double(b) <= (1 + kShortRowMargin) * double(least);
        };
        for (const Cand &c : cands) {
          if (!within(c.bound)) break;
          if (!admit(c.bound, c.cells_bound)) continue;
          const auto lc = compiler::choose_polynomial(
              c.N, c.k, order, half, prefix_term(sub_cells), nq > 0, reps,
              goal_num,
              sec == kEval, goal_den, grind_of(sec));
          if (!lc) continue;
          const auto sz =
              size_of(c.N, c.k, lc->t, lc->s, reps, sec, grind_of(sec));
          if (!sz || !admit(sz->bytes, sz->cells)) continue;
          solved.push_back({*lc, c.rate, sz->bytes, sz->cells, sz->rows});
          least = std::min(least, sz->bytes);
        }
        std::optional<PolynomialCandidate> best;
        for (const PolynomialCandidate &x : solved) {
          if (!within(x.bytes)) continue;
          const auto key = [](const PolynomialCandidate &y) {
            return std::make_tuple(y.cells, y.bytes, y.rate,
                                   y.choice.N + y.choice.k);
          };
          if (!best || key(x) < key(*best)) best = x;
        }
        return best;
      };
      const auto any = [](uint64_t, uint64_t) { return true; };
      auto best_at = [&](size_t reps)
          -> std::pair<std::optional<compiler::LigeroChoice>, uint64_t> {
        // 1. The reference: the choice at the profile's rate under the
        // polynomial test, for either test, so that the guard bounds the
        // prover's work against one tableau. Without a rate search the
        // test's own choice at the profile's rate.
        const auto ref =
            pick(cands_at(rate_lo, reps, kFirst), reps, kFirst, any);
        std::optional<PolynomialCandidate> best =
            eval ? pick(cands_at(rate_lo, reps, own_test), reps, own_test,
                          any)
                   : ref;
        // 2 and 3. The guard and the choice over every rate. Without a
        // reference (the profile's rate has no parameters) every candidate
        // is admitted.
        const double work = double(d_.p_.work_percent) / 100;
        const double saving = 1 - double(d_.p_.saving_percent) / 100;
        // Given lower bounds on a candidate's bytes and cells, a refusal
        // stands for the candidate: fewer bytes and fewer cells only help.
        const double rate = double(d_.p_.saving_per_work_percent) / 100;
        auto admit = [&](uint64_t bytes, uint64_t cells) {
          if (!ref || cells <= ref->cells) return true;
          if (!(double(cells) <= work * double(ref->cells) ||
                double(bytes) <= saving * double(ref->bytes)))
            return false;
          const double saved =
              (double(ref->bytes) - double(bytes)) / double(ref->bytes);
          const double added =
              (double(cells) - double(ref->cells)) / double(ref->cells);
          return saved >= rate * added;
        };
        if (rate_hi > rate_lo) {
          std::vector<Cand> all;
          for (size_t rate = rate_lo; rate <= rate_hi; ++rate) {
            const auto at = cands_at(rate, reps, own_test);
            all.insert(all.end(), at.begin(), at.end());
          }
          best = pick(std::move(all), reps, own_test, admit);
          // The reference is admitted, so the polynomial test's search has
          // a choice whenever the reference exists; the evaluation test's
          // may have none (every tableau refused by the guard).
          if (!best && !eval) best = ref;
        }
        if (frontier && best) {
          for (size_t rate = rate_lo; rate <= rate_hi; ++rate) {
            const auto at =
                pick(cands_at(rate, reps, own_test), reps, own_test, any);
            if (!at) continue;
            const bool chosen = at->choice.N == best->choice.N &&
                                at->choice.k == best->choice.k;
            print_frontier(reps, *at, ref ? *ref : *best,
                           admit(at->bytes, at->cells), chosen);
          }
          print_frontier(reps, *best, ref ? *ref : *best, true, true);
        }
        if (!best) return {std::nullopt, UINT64_MAX};
        return {best->choice, best->bytes};
      };
      std::optional<compiler::LigeroChoice> best;
      uint64_t best_bytes = UINT64_MAX;
      uint64_t base_bytes = UINT64_MAX;
      // Forced repetitions (CompileOptions), as in choose_tableau.
      const auto &by_domain = plan_.options.domain_ldt_reps;
      const auto own = by_domain.find(d_.name);
      const size_t forced =
          own != by_domain.end() ? own->second : plan_.options.ldt_reps;
      // The evaluation test has one repetition.
      for (size_t reps = 1; reps <= (eval ? 1 : kMaxBatchReps); ++reps) {
        if (forced != 0 && reps != forced) continue;
        const auto [lc, b] = best_at(reps);
        if (!lc) continue;
        if (reps == 1) base_bytes = b;
        const bool saves =
            best && double(b) < (1 - kLdtRepsSaving) * double(base_bytes) &&
            b < best_bytes;
        if (!best || saves) {
          best = lc;
          best_bytes = b;
        }
      }
      if (best) best->half = half;
      return {best, best_bytes};
    };
    // The target as an exact number; at the last rung (LigeroTarget::
    // set_num) the tableau is planned at the rational itself, and HALF is
    // the half-bit rung below it.
    const compiler::RoundGoal tg = d_.round_goal();
    const bool last_rung = target.set_num != 0;
    const size_t half = tg.half;
    if (last_rung) goal_den = &tg.den;
    // The fallback, as in choose_tableau.
    const uint64_t own = own_round_max(own_rounds());
    const bool out_of_reach = own_rounds_out_of_reach();
    const bool fallback = out_of_reach && target.own_round_fallback;
    // The search's rational target: the last rung's numerator, or a
    // fallback's over |K|.
    const uint64_t goal_arg = last_rung ? tg.num : fallback ? own : 0;
    // The evaluation test (DomainProfile::evaluation_test, the V2
    // parameters' opening test; CompileOptions::evaluation_test forces
    // either test, 1 without and 2 with): the domain takes the evaluation
    // test's choice, under the same guard against the same reference; a
    // domain with products, or with no tableau that the test's layout
    // admits (the cube k - t a
    // power of two or at least 2^(nu - 1) + 2), fails to compile.  The
    // layout itself checks the cube again (LigeroParam::check_evaluation).
    const size_t forced_eval = plan_.options.evaluation_test;
    if (forced_eval == 2 || (forced_eval == 0 && d_.p_.evaluation_test)) {
      if (nq > 0)
        fail("domain " + d_.name + ": the evaluation test needs a commitment "
             "without product constraints (" + std::to_string(nq) + ")");
      // The column round's grind (DomainProfile::column_grind_bits) spent
      // as the profile asks (compiler::GrindGain): on the smallest proof,
      // the search as without it; or on the fewest cells among the
      // tableaus of at most the bytes of the choice without a grind plus
      // the nonce's.
      std::optional<uint64_t> byte_cap;
      if (grind != 0 &&
          d_.p_.column_grind_gain == compiler::GrindGain::kFasterProver) {
        const auto plain = search(half, goal_arg, kEval, 0, std::nullopt);
        if (plain.first)
          byte_cap =
              plain.second + grind_nonce_bytes(grind, Hash::kDigestSize);
      }
      auto [ev, ev_bytes] = search(half, goal_arg, kEval, grind, byte_cap);
      if (frontier)
        std::fprintf(stderr,
                     "GH_TABLEAU_MODE domain=%s field=%s eval_bytes=%llu\n",
                     d_.name.c_str(), d_.p_.field_name.c_str(),
                     (unsigned long long)(ev ? ev_bytes : 0));
      // The solver asks 2 / (|K| - 1) of every tableau (the first round's
      // challenge from K without 1): a target below it admits none, and
      // the failure names that round.
      const compiler::RoundGoal planned =
          fallback ? compiler::RoundGoal{0, own, order} : tg;
      if (!ev && !planned.meets(compiler::FieldOrder::of_u64(2),
                                order.minus_one(), 1))
        fail("domain " + d_.name + ": the evaluation test's round "
             "ligero.eval.round1, 2/(|K| - 1), exceeds the Ligero target " +
             (fallback ? std::to_string(own) + "/|K|" : tg.str()) +
             ": the target's numerator is " +
             std::to_string(planned.budget(order)) + "/|K| and the test's "
             "smallest reachable per-round error is 2/(|K| - 1)");
      if (!ev)
        fail("domain " + d_.name + ": no tableau on its block grid meets the "
             "Ligero target with the evaluation test (cutoff k + 2s + 1, "
             "the cube k - t a power of two or at least 2^(nu - 1) + 2)");
      ev->fallback = fallback;
      ev->goal_num = fallback ? own : 0;
      ev->ip_bits = double(order.log2()) - std::log2(double(own));
      return *ev;
    }
    if (last_rung)
      fail("domain " + d_.name + ": the target " + tg.str() +
           " is planned with the evaluation test alone");
    auto [best, best_bytes] =
        search(half, fallback ? own : 0, kFirst, 0, std::nullopt);
    if (!best)
      fail("domain " + d_.name + ": no tableau on its block grid meets the " +
           "Ligero target 2^-" + std::to_string(half / 2) +
           (half % 2 ? ".5" : "") +
           (fallback ? " or its fallback " + std::to_string(own) + "/|K|"
                     : std::string()) +
           " with the polynomial opening test");
    best->fallback = fallback;
    best->goal_num = fallback ? own : 0;
    best->ip_bits = double(order.log2()) - std::log2(double(own));
    return *best;
  }
  compiler::LigeroChoice choose_tableau(const TreeInputs &ti) const {
    if (polynomial_test()) return choose_tableau_polynomial(ti);
    const F &f = d_.field();
    const auto order = compiler::field_order(f);
    const compiler::LigeroTarget target = *d_.p_.target;
    const size_t rate = d_.p_.rate;
    const TreeLayout<F> unaligned(f, tree_, ti, circ_->ninputs, circ_->npub_in,
                                  gkr_pads(), 0, d_.p_.unpacked_s0,
                                  d_.p_.product_free);
    const size_t nq = layer_products() +
                      (unaligned.frobenius() ? 0 : unaligned.nquad) +
                      circ_->input_products.size();
    const bool packed = !tree_.nodes[0].children.empty();
    const size_t sub_cells = unaligned.prefix + unaligned.nflat;
    // The predicted bytes of block_enc E at T opened columns, MASKING and
    // REPS low-degree repetitions.
    auto bytes = [&](size_t e, size_t t, LigeroMasking masking,
                     size_t reps) -> uint64_t {
      const size_t k = (e + 1) / (rate + 2);
      if (k <= t) return UINT64_MAX;
      const size_t w = k - t;
      const size_t prefix_padded = (sub_cells + w - 1) / w * w;
      const size_t nw =
          packed ? unaligned.nw - sub_cells + prefix_padded : unaligned.nw;
      LigeroParam<F, Hash> p(nw, nq, rate, t,
                             LigeroMode{true, masking, reps});
      const size_t sz = p.layout(e);
      if (sz == SIZE_MAX) return UINT64_MAX;
      const uint64_t sub_rows = packed ? prefix_padded / w : 0;
      const uint64_t all_sub = uint64_t(p.nrow) * t * F::kSubFieldBytes;
      const uint64_t exact =
          uint64_t(t) * (sub_rows * F::kSubFieldBytes +
                         (uint64_t(p.nrow) - sub_rows) * F::kBytes);
      return uint64_t(sz) - all_sub + exact;
    };
    // The search at the target 2^-(HALF/2), or GOAL_NUM/|K| when nonzero.
    auto search = [&](size_t half, uint64_t goal_num)
        -> std::optional<compiler::LigeroChoice> {
      // The least t at which the column round alone, at A = k, meets the
      // target with split masks: no choice at (N, k) opens fewer.
      auto t_lower = [&](size_t N, size_t k) -> size_t {
        const long double goal =
            goal_num != 0 ? (long double)goal_num *
                                std::exp2l(-(long double)order.log2())
                          : std::exp2l(-(long double)half / 2);
        for (size_t t = 1; t <= k; ++t) {
          long double r = 1, m = 1;
          for (size_t i = 0; i < t; ++i) {
            r *= (long double)(k - 1 - i) / (N - i);
            m *= (long double)(2 * k - 1 - i) / (N - i);
          }
          if (r + m <= goal) return t;
        }
        return k;
      };
      struct Cand {
        uint64_t bound;
        size_t e, N, k;
      };
      // The best choice at REPS repetitions and its predicted bytes.
      auto best_at = [&](size_t reps)
          -> std::pair<std::optional<compiler::LigeroChoice>, uint64_t> {
        std::vector<Cand> cands;
        const std::vector<size_t> grid =
            d_.p_.block_enc_fixed != 0
                ? std::vector<size_t>{d_.p_.block_enc_fixed}
                : compiler::block_candidates(d_.p_.block_grid, rate,
                                             d_.p_.max_block_enc);
        for (size_t e : grid) {
          const auto nk = compiler::tableau_of(e, rate);
          if (!nk) continue;
          const auto [N, k] = *nk;
          const size_t tl = t_lower(N, k);
          // The bound at untested masks is no lower (four fewer rows, more
          // columns), so split masks bound both.
          const uint64_t b =
              std::min(bytes(e, tl, LigeroMasking::kSplit, reps),
                       bytes(e, tl, LigeroMasking::kUntested, reps));
          if (b != UINT64_MAX) cands.push_back({b, e, N, k});
        }
        std::stable_sort(
            cands.begin(), cands.end(),
            [](const Cand &a, const Cand &b) { return a.bound < b.bound; });
        std::optional<compiler::LigeroChoice> best;
        uint64_t best_bytes = UINT64_MAX;
        size_t best_e = 0;
        // Both maskings, split masks first (they keep a tie), or the
        // ablation's forced one (CompileOptions::ligero_masking).
        const auto forced = plan_.options.ligero_masking;
        const std::vector<LigeroMasking> maskings =
            forced ? std::vector<LigeroMasking>{*forced}
                   : std::vector<LigeroMasking>{LigeroMasking::kSplit,
                                                LigeroMasking::kUntested};
        for (const Cand &c : cands) {
          if (c.bound > best_bytes) break;
          for (const LigeroMasking m : maskings) {
            const auto lc = compiler::choose_ligero_half(
                c.N, c.k, order, half, prefix_term(sub_cells), reps, m,
                goal_num);
            if (!lc) continue;
            const uint64_t b = bytes(c.e, lc->t, lc->masking, reps);
            if (b < best_bytes || (b == best_bytes && c.e < best_e)) {
              best = lc;
              best_bytes = b;
              best_e = c.e;
            }
          }
        }
        return {best, best_bytes};
      };
      std::optional<compiler::LigeroChoice> best;
      uint64_t best_bytes = UINT64_MAX;
      // rho = 1's prediction (UINT64_MAX when rho = 1 has no choice).
      uint64_t base_bytes = UINT64_MAX;
      // Forced repetitions (CompileOptions): this domain's (by name), else
      // every domain's, else none.
      const auto &by_domain = plan_.options.domain_ldt_reps;
      const auto own = by_domain.find(d_.name);
      const size_t forced =
          own != by_domain.end() ? own->second : plan_.options.ldt_reps;
      for (size_t reps = 1; reps <= kMaxLdtReps; ++reps) {
        if (forced != 0 && reps != forced) continue;
        const auto [lc, b] = best_at(reps);
        if (!lc) continue;
        if (reps == 1) base_bytes = b;
        // rho > 1 replaces the choice only when more than 5% smaller than
        // rho = 1's (or when rho = 1 has none), and smaller than the best.
        const bool saves =
            best && double(b) < (1 - kLdtRepsSaving) * double(base_bytes) &&
            b < best_bytes;
        if (!best || saves) {
          best = lc;
          best_bytes = b;
        }
      }
      if (best) best->half = half;
      return best;
    };
    if (target.set_num != 0)
      fail("domain " + d_.name + ": the target " + d_.round_goal().str() +
           " is planned with the evaluation test alone");
    const size_t half = compiler::target_half(target);
    // The fallback: a domain at a target with the fallback (the classical
    // target 2^-113.5) one of whose own rounds besides Ligero's
    // (own_round_max: its masked inner-product rounds, the test round, and
    // per phase the challenges drawn in its field) exceeds it is planned
    // at the largest of them, OWN/|K|, its field-limited ceiling: no round
    // of the domain is then above that round.
    const uint64_t own = own_round_max(own_rounds());
    const bool out_of_reach = own > compiler::power_budget(order, half, 1);
    const bool fallback = out_of_reach && target.own_round_fallback;
    auto best = search(half, fallback ? own : 0);
    if (!best)
      fail("domain " + d_.name + ": no tableau on its block grid meets the " +
           "Ligero target 2^-" + std::to_string(half / 2) +
           (half % 2 ? ".5" : "") +
           (fallback ? " or its fallback " + std::to_string(own) + "/|K|"
                     : std::string()));
    best->fallback = fallback;
    best->goal_num = fallback ? own : 0;
    best->ip_bits = double(order.log2()) - std::log2(double(own));
    return *best;
  }
  // The counted bytes of a batch of N instances of relation REL at skip
  // WIDTH: its messages, and its pads as committed coordinates.
  double batch_bytes(size_t n, const FieldRelation<F> &rel,
                     unsigned width) const {
    const MaskedFieldSkip<F> sk(d_.field(), rel, n, width,
                                d_.p_.product_free);
    return double(sk.message_elts() * F::kBytes) +
           double(sk.layout.count) * coord_bytes();
  }
  // The counted bytes of DEPTH layers of a circuit of TERMS quad terms:
  // per layer its sumcheck rounds (two per input bit, three elements each)
  // and its claims.
  static double circuit_bytes(size_t depth, size_t terms) {
    size_t lg = 1;
    while ((size_t(1) << lg) < terms) ++lg;
    return double(depth) * double(2 * lg * 3 + 4) * double(F::kBytes);
  }
  // A key of E's structure for its circuit cost: its operations and sizes,
  // each view by its size (a view is wiring, so which coordinates it reads
  // costs no term), constants by value (put_values). A plain leaf (one
  // term, no operator) has no size of its own: the circuit gives each
  // coordinate the predicate reads an input, and the others one shared
  // input no gate reads, so its size changes the inputs only; an operation
  // that reads its operands whole (any but a view) carries their sizes.
  // Predicates of one structure share their circuit cost.
  std::vector<uint8_t> structure_key(const ExprPtr<F> &e) const {
    std::vector<uint8_t> out;
    std::map<const ExprNode<F> *, size_t> index;
    auto plain = [](const ExprNode<F> &x) {
      return x.op == ExprOp::kLin && x.lin.terms.size() == 1 &&
             x.lin.terms[0].chain.empty();
    };
    std::function<size_t(const ExprNode<F> &)> go =
        [&](const ExprNode<F> &x) -> size_t {
      auto it = index.find(&x);
      if (it != index.end()) return it->second;
      std::vector<size_t> kids;
      for (const auto &k : x.kids) kids.push_back(go(*k));
      put_u64(out, uint64_t(x.op));
      put_u64(out, plain(x) ? 0 : x.n);
      put_u64(out, x.w);
      put_u64(out, (x.imm ? 1 : 0) | (x.bit ? 2 : 0));
      put_u64(out, x.value);
      put_u64(out, kids.size());
      for (size_t k : kids) put_u64(out, k);
      if (x.op != ExprOp::kGather)
        for (const auto &k : x.kids) put_u64(out, k->n);
      if (x.op == ExprOp::kLin) {
        put_u64(out, x.lin.terms.size());
        for (const auto &t : x.lin.terms) {
          put_u64(out, plain(x) ? uint64_t(t.in_n == x.n) : t.in_n);
          put_u64(out, t.chain.size());
          for (const auto &op : t.chain) put_str(out, op->name);
        }
      }
      if (x.op == ExprOp::kApply) put_str(out, x.apply->name);
      if (x.op == ExprOp::kConst || x.op == ExprOp::kScale) {
        if (x.has_cdigest) {
          out.insert(out.end(), x.cdigest.begin(), x.cdigest.end());
        } else {
          put_values(d_.field(), out, x.c);
        }
      }
      const size_t k = index.size();
      index[&x] = k;
      return k;
    };
    go(*e);
    // The predicate's size (a plain leaf's own is left out above).
    put_u64(out, e->n);
    return out;
  }
  // The coordinates of each node expression E reads through its affine
  // leaves (a superset): coordinate i of a view reads the coordinates its
  // index maps name, of a group operation the group, of a coordinatewise
  // operation the same coordinate; anything else reads every coordinate.
  static std::map<size_t, std::vector<bool>> read_coordinates(
      const ExprPtr<F> &e) {
    std::vector<const ExprNode<F> *> order;
    std::set<const ExprNode<F> *> seen;
    std::function<void(const ExprNode<F> &)> visit =
        [&](const ExprNode<F> &x) {
          if (!seen.insert(&x).second) return;
          for (const auto &k : x.kids) visit(*k);
          order.push_back(&x);
        };
    visit(*e);
    std::map<const ExprNode<F> *, std::vector<bool>> want;
    want[e.get()].assign(e->n, true);
    std::map<size_t, std::vector<bool>> out;
    for (size_t q = order.size(); q-- > 0;) {
      const ExprNode<F> &x = *order[q];
      auto it = want.find(&x);
      if (it == want.end()) continue;
      const std::vector<bool> &dm = it->second;
      auto mark = [&](const ExprNode<F> &k, size_t j) {
        auto &v = want[&k];
        if (v.empty()) v.assign(k.n, false);
        v[j] = true;
      };
      auto all = [&](const ExprNode<F> &k) { want[&k].assign(k.n, true); };
      switch (x.op) {
        case ExprOp::kLin:
          for (const auto &t : x.lin.terms) {
            auto &v = out[t.node];
            if (v.empty()) v.assign(t.in_n, false);
            if (!t.chain.empty() || t.in_n != x.n) {
              v.assign(t.in_n, true);
              continue;
            }
            for (size_t i = 0; i < x.n; ++i)
              if (dm[i]) v[i] = true;
          }
          break;
        case ExprOp::kConst:
          break;
        case ExprOp::kGather:
          for (size_t i = 0; i < x.n; ++i) {
            if (!dm[i]) continue;
            size_t j = x.idx[i], k = 0;
            while (j >= x.kids[k]->n) j -= x.kids[k++]->n;
            mark(*x.kids[k], j);
          }
          break;
        case ExprOp::kBroadcast:
          for (size_t i = 0; i < x.n; ++i)
            if (dm[i]) mark(*x.kids[0], i % x.kids[0]->n);
          break;
        case ExprOp::kSum:
        case ExprOp::kProd:
        case ExprOp::kAny:
        case ExprOp::kAll:
        case ExprOp::kLt:
        case ExprOp::kLeq:
        case ExprOp::kEq:
          // Groups of G contiguous coordinates of each kid.
          for (const auto &k : x.kids) {
            if (x.n == 0 || k->n % x.n != 0) {
              all(*k);
              continue;
            }
            const size_t g = k->n / x.n;
            for (size_t i = 0; i < x.n; ++i)
              if (dm[i])
                for (size_t j = 0; j < g; ++j) mark(*k, i * g + j);
          }
          break;
        case ExprOp::kAdd:
        case ExprOp::kScale:
        case ExprOp::kMul:
        case ExprOp::kNot:
        case ExprOp::kAnd:
        case ExprOp::kOr:
        case ExprOp::kXor:
        case ExprOp::kMux:
        case ExprOp::kMaterialize:
          for (const auto &k : x.kids) {
            if (k->n != x.n) {
              all(*k);
              continue;
            }
            for (size_t i = 0; i < x.n; ++i)
              if (dm[i]) mark(*k, i);
          }
          break;
        default:
          for (const auto &k : x.kids) all(*k);
          break;
      }
    }
    return out;
  }

  // The quad terms and layers of predicate P alone, emitted as the circuit
  // would, its cells read as inputs: the coordinates it reads, each its own
  // input; the rest one shared input, which nothing the predicate checks
  // reads (so a predicate over a few coordinates of a large cell does not
  // build the cell's every input).
  std::pair<size_t, size_t> predicate_terms(
      const typename D::PredDecl &p) const {
    const NodeList &N = nodes();
    QuadCircuit<F> Q(d_.field());
    const typename D::Backend cbk(&Q);
    const CLogic lc(&cbk, d_.field());
    Q.private_input();
    const auto reads = read_coordinates(p.e);
    std::optional<typename Wires::value_type> unread;
    std::map<size_t, Wires> in;
    ExprEmitter<F, CLogic> em(lc, [&](const Term<F> &t) {
      auto it = in.find(t.node);
      if (it == in.end()) {
        Wires w(N[t.node].n);
        const auto r = reads.find(t.node);
        for (size_t i = 0; i < w.size(); ++i) {
          if (r == reads.end() || i >= r->second.size() || r->second[i]) {
            w[i] = lc.eltw_input();
            continue;
          }
          if (!unread) unread = lc.eltw_input();
          w[i] = *unread;
        }
        it = in.emplace(t.node, std::move(w)).first;
      }
      Wires w = it->second;
      for (const auto &op : t.chain) w = expand(lc, *op, w);
      return w;
    });
    em.lean_views(true);
    if (p.truth)
      em.assert_true(p.e);
    else
      em.assert_zero(p.e);
    return Q.mkcircuit_size(/*nc=*/1);
  }

  // The domain's circuit inputs of the Bit value ID, coordinate by
  // coordinate, appended to OUT: a cell's, a bit view's, or through a
  // wiring its sources'. A value with no inputs of its own (an expression,
  // a public value, a zero coordinate) is a CompileError.
  void inputs_of(size_t id, std::vector<size_t> &out) const {
    const Node &n = nodes()[id];
    if (auto it = cells_.find(id); it != cells_.end()) {
      for (size_t j = 0; j < n.n; ++j) out.push_back(it->second + j);
      return;
    }
    if (auto it = view_at_.find(id); it != view_at_.end()) {
      for (size_t j = 0; j < n.n; ++j) out.push_back(it->second + j);
      return;
    }
    if (const auto *src = d_.view_sources(id)) {
      std::map<size_t, std::vector<size_t>> part;
      for (const auto &[node, k] : src->list()) {
        if (node == kZeroCoordinate)
          fail("domain " + d_.name + ": the link in the exponent reads '" +
               n.name + "', which has a constant coordinate");
        auto it = part.find(node);
        if (it == part.end()) {
          it = part.emplace(node, std::vector<size_t>{}).first;
          inputs_of(node, it->second);
        }
        out.push_back(it->second.at(k));
      }
      return;
    }
    fail("domain " + d_.name + ": the link in the exponent reads '" + n.name +
         "', which has no committed bits of its own (a cell, a bit view or a "
         "wiring of them)");
  }
  // The link's circuit (LinkCircuit) of the domain's LinkTree: the product
  // trees over the public values and the domain's bits, its id under the
  // protocol hash, its index, the domain's circuit input behind each of its
  // private inputs, and its pad count.
  std::unique_ptr<LinkCircuit> build_link_circuit() const {
    const LinkTree<F> &lt = *d_.link_tree_;
    const link::Shape &sh = lt.shape;
    auto k = std::make_unique<LinkCircuit>();
    QuadCircuit<F> q(d_.field());
    const typename D::Backend cbk(&q);
    const CLogic lc(&cbk, d_.field());
    Wires pub(sh.publics()), x(sh.shared), mask(sh.mask_total()),
        pad(sh.pad_bits());
    for (auto &w : pub) w = lc.eltw_input();
    q.private_input();
    q.begin_full_field();
    for (auto &w : x) w = lc.eltw_input();
    for (auto &w : mask) w = lc.eltw_input();
    for (auto &w : pad) w = lc.eltw_input();
    link::link_tree(lc, sh, x, mask, pad, pub, lt.qc, &k->logs);
    k->c = q.template mkcircuit<Hash>(1);
    // The certificate keeps every node the trees' records name.
    std::vector<size_t> named;
    for (const link::TreeLog &g : k->logs) {
      named.insert(named.end(), g.leaves.begin(), g.leaves.end());
      for (const auto &x : g.prods) named.push_back(x.out);
      named.push_back(g.z);
    }
    k->cert = q.take_certificate(named);
    {
      const std::string why = k->cert->mismatch(*k->c, d_.field());
      if (!why.empty()) fail("the link circuit's certificate: " + why);
    }
    check(k->c->npub_in == 1 + sh.publics() &&
              k->c->ninputs == k->c->npub_in + sh.shared + sh.mask_total() +
                                   sh.pad_bits(),
          "the link circuit's inputs");
    k->ix = SingleHand<F>::index(*k->c, d_.field());
    std::vector<size_t> in;
    for (size_t id : lt.x) inputs_of(id, in);
    check(in.size() == sh.shared, "the link's shared bits");
    for (size_t id : {lt.mask, lt.otp}) inputs_of(id, in);
    push_positions(k->input, kNoIndex, k->c->npub_in);
    for (size_t i : in) push_positions(k->input, i);
    check(k->input.size() == k->c->ninputs, "the link circuit's input map");
    k->pads = SingleHand<F>::pad_size(*k->c);
    return k;
  }
  // The kernel of batch group G: its operand map from the predicates'
  // views, after the cells are laid out (a Bit cell's source is its place
  // in the packed run).
  std::shared_ptr<BatchKernel<F, Hash>> group_kernel(const Group &g) {
    std::vector<BatchSpace> spaces;
    std::optional<CompileRegion> r;
    r.emplace(compile_times_on() ? "operands" : "");
    auto ops = group_operands(d_.field(), g, false, spaces);
    r.reset();
    r.emplace(compile_times_on() ? "kernel" : "");
    group_spaces_.push_back(spaces);
    auto kernel = std::make_shared<BatchKernel<F, Hash>>(
        d_.field(), std::move(ops), kernel_width(g.width, g.degree),
        d_.p_.bit_phase, d_.p_.product_free);
    set_point_form(*kernel);
    return kernel;
  }
  // KERNEL's zerocheck point by coordinates when the round target asks for
  // it (batch_coordinate_points), and its verifier's claim in the profile's
  // form (DomainProfile::selector_free).
  void set_point_form(BatchKernel<F, Hash> &kernel) const {
    kernel.set_coordinate_points(batch_coordinate_points(
        kernel.shape().rounds, kernel.relations()));
    kernel.set_selector_free(d_.p_.selector_free);
  }
  // The work of one proof of group G as the placement rule weighs it
  // (op_counts.h): its kernel over CountingField<F>, its operand map built
  // from the views before the cells are laid out, each node read as a
  // table of its own (PROVISIONAL in group_operands).
  OpCounts group_work(const Group &g) const {
    const CountingField<F> cf(d_.field());
    std::vector<BatchSpace> spaces;
    const auto t0 = std::chrono::steady_clock::now();
    auto ops = group_operands(cf, g, true, spaces);
    const auto t1 = std::chrono::steady_clock::now();
    const OpCounts c = batch_ops<F, Hash>(cf, std::move(ops), g.width);
    const auto t2 = std::chrono::steady_clock::now();
    // The count_times switch (util/diagnostics.h): each candidate's map
    // build and count times (ms).
    if (diagnostics::options().count_times)
      std::fprintf(stderr, "GH_COUNT_TIME group=%s n=%zu map=%.1f count=%.1f\n",
                   g.name.c_str(), g.n,
                   std::chrono::duration<double, std::milli>(t1 - t0).count(),
                   std::chrono::duration<double, std::milli>(t2 - t1).count());
    return c;
  }
  // The operands of batch group G over the field FG (F, or
  // CountingField<F>): its operand map from the predicates' views, SPACES
  // the spaces they read. PROVISIONAL (before the cells are laid out):
  // every node read is a table of its own, its coordinates (bits, for a
  // bit-sliced batch) in order.
  template <class G>
  std::shared_ptr<const BatchOperands<G>> group_operands(
      const G &fg, const Group &g, bool provisional,
      std::vector<BatchSpace> &spaces) const {
    spaces.clear();
    if (g.merged) {
      // One part per predicate, each over its own spaces, the parts'
      // spaces in order.
      std::vector<std::shared_ptr<const BatchOperands<G>>> parts;
      std::vector<size_t> counts;
      for (size_t k : g.preds) {
        Group part = g;
        part.merged = false;
        part.preds = {k};
        part.name = d_.preds_[k].name;
        part.degree = pplan_[k].form->degree();
        std::vector<BatchSpace> sp;
        parts.push_back(group_operands(fg, part, provisional, sp));
        counts.push_back(sp.size());
        spaces.insert(spaces.end(), sp.begin(), sp.end());
      }
      const std::string e = merged_batch_error(parts);
      if (!e.empty()) fail("merged batch '" + g.name + "': " + e);
      return std::make_shared<MergedOperands<G>>(
          fg, std::move(parts), kernel_width(g.width, g.degree),
          std::move(counts));
    }
    const NodeList &N = nodes();
    const F &f = d_.field();
    const bool bits = g.eval == BatchEval::kBitSliced;
    std::map<size_t, uint32_t> space_of;
    auto space = [&](BatchSpace::Kind k, size_t node, size_t size) {
      auto it = space_of.find(node);
      if (it == space_of.end()) {
        it = space_of.emplace(node, uint32_t(spaces.size())).first;
        spaces.push_back(BatchSpace{k, node, size});
      }
      return it->second;
    };
    // Where node ID's coordinates lie as sources: its space (registered at
    // its first use) and the place of its coordinate 0 there, or, for a bit
    // view, its selection of its source's words.
    struct Base {
      uint32_t space = 0;
      size_t first = 0;
      size_t D = 0;
      const WordSelect *sel = nullptr;
    };
    auto base_of = [&](size_t id) -> Base {
      const Node &n = N[id];
      if (is_public(n.kind)) return {space(BatchSpace::kPublic, id, n.n)};
      if (n.kind == Kind::kBitView) {
        const size_t w = n.deps.at(0);
        const size_t D = degree_of(w);
        return {space(BatchSpace::kTable, w, D * N[w].n), 0, D,
                &d_.views_.at(id)};
      }
      if (provisional) return {space(BatchSpace::kTable, id, n.n)};
      if (bits) {
        // The packed run's groups are words of the bit node's parent.
        if (word_bits_ != g.word_degree)
          fail("batch '" + g.name + "' reads the packed run's bits, words of " +
               std::to_string(word_bits_) + " bits, and bits of GF(2^" +
               std::to_string(g.word_degree) + ") words");
        return {space(BatchSpace::kTable, BatchSpace::kRun,
                      run_end_ - run_begin_),
                cells_.at(id) - run_begin_};
      }
      return {space(BatchSpace::kTable, id, n.n)};
    };
    // Coordinate C of a node at B as a source.
    auto ref_at = [](const Base &b, size_t c) -> SourceRef {
      if (b.sel != nullptr)
        return {b.space, b.D * b.sel->at(c / b.D) + c % b.D};
      return {b.space, b.first + c};
    };
    const LeafResolver resolve = [&](size_t id,
                                     const std::vector<size_t> *coords,
                                     std::vector<SourceRef> &r,
                                     std::string &) {
      r.clear();
      const Wiring *w = wiring_of(id);
      const size_t n = coords ? coords->size() : N[id].n;
      r.reserve(n);
      if (w == nullptr) {
        if (n == 0) return true;
        const Base b = base_of(id);
        for (size_t i = 0; i < n; ++i)
          r.push_back(ref_at(b, coords ? (*coords)[i] : i));
        return true;
      }
      // A wired node's coordinates lie in other nodes, runs of one node
      // in the common case: the last node's base is kept.
      size_t last = kZeroCoordinate;
      Base b;
      for (size_t i = 0; i < n; ++i) {
        const size_t c = coords ? (*coords)[i] : i;
        const auto [node, k] = w->srcs[c];
        if (node == kZeroCoordinate) {
          r.push_back(SourceRef{});
          continue;
        }
        if (node != last) {
          b = base_of(node);
          last = node;
        }
        r.push_back(ref_at(b, k));
      }
      return true;
    };
    // Each predicate's views, resolved (the spaces they read registered at
    // first use) and added to MAP, which learns the new spaces first; one
    // predicate's views are held at a time.
    auto add_one = [&](auto &map, const std::vector<ExprPtr<F>> &atoms,
                       const std::string &name) {
      std::string why;
      std::optional<CompileRegion> r;
      r.emplace(compile_times_on() ? "view dag" : "");
      const auto dag = view_dag<F>(f, atoms, resolve, bits, why);
      r.reset();
      if (!dag) fail("predicate '" + name + "' in a batch: " + why);
      r.emplace(compile_times_on() ? "operand map" : "");
      for (size_t s = map.spaces().size(); s < spaces.size(); ++s)
        map.add_space(spaces[s]);
      map.add(*dag, name);
    };
    auto add_all = [&](auto &map) {
      if (!bits) {
        for (size_t k : g.preds)
          add_one(map, pplan_[k].form->atoms, d_.preds_[k].name);
        return;
      }
      // Bit-sliced: the predicates of one form over the same values (a
      // hash's round at every round of a block, say), in order, merge into
      // instances of up to kMergeCoordinates coordinates, each operand the
      // concatenation of theirs. Their conjunction is the same relation;
      // an instance's lanes read consecutive rows where the predicates read
      // consecutive rows of the same values, and the map's work per
      // instance (the lane programs' steps, the weights) is paid once per
      // merged instance. The key (the values read, the size, each operand's
      // operation and size) is a cheap stand-in for the structure: two
      // predicates of one key but another structure merge into a larger
      // template, which is the same relation.
      constexpr size_t kMergeCoordinates = 2048;
      std::vector<std::vector<uint8_t>> keys;
      std::map<std::vector<uint8_t>, std::vector<size_t>> runs;
      for (size_t k : g.preds) {
        std::vector<uint8_t> key;
        put_u64(key, d_.preds_[k].e->n);
        for (const auto &a : pplan_[k].form->atoms) {
          put_u64(key, uint64_t(a->op));
          put_u64(key, a->kids.size());
        }
        for (size_t id : expr_deps(d_.preds_[k].e)) put_u64(key, id);
        auto [it, fresh] = runs.try_emplace(key);
        if (fresh) keys.push_back(key);
        it->second.push_back(k);
      }
      for (const auto &key : keys) {
        const std::vector<size_t> &ks = runs.at(key);
        for (size_t i = 0; i < ks.size();) {
          size_t j = i, n = 0;
          while (j < ks.size() &&
                 (j == i || n + d_.preds_[ks[j]].e->n <= kMergeCoordinates)) {
            n += d_.preds_[ks[j]].e->n;
            ++j;
          }
          if (j == i + 1) {
            add_one(map, pplan_[ks[i]].form->atoms, d_.preds_[ks[i]].name);
            i = j;
            continue;
          }
          // Operand a of the instance: the predicates' operands a, side by
          // side (a view of them).
          std::vector<ExprPtr<F>> atoms;
          for (size_t a = 0; a < pplan_[ks[i]].form->atoms.size(); ++a) {
            std::vector<ExprPtr<F>> parts;
            for (size_t q = i; q < j; ++q)
              parts.push_back(pplan_[ks[q]].form->atoms.at(a));
            std::vector<size_t> idx(n);
            for (size_t c = 0; c < n; ++c) idx[c] = c;
            atoms.push_back(expr_internal::gather_node<F>(
                std::move(parts), ViewIndex{{}, 0, std::move(idx)}, {n}));
          }
          add_one(map, atoms, d_.preds_[ks[i]].name);
          i = j;
        }
      }
    };
    const auto rel = form_relation(*pplan_[g.preds[0]].form, g.name);
    const unsigned K = rel.operands;
    // REL over G: the same monomials and coefficients.
    FieldRelation<G> rg;
    rg.name = rel.name;
    rg.operands = rel.operands;
    for (const auto &m : rel.monomials)
      rg.monomials.push_back({m.coeff, m.ops});
    std::shared_ptr<const BatchOperands<G>> ops;
    if (bits) {
      if constexpr (F::kCharacteristicTwo) {
        // Its words: the packed run's groups (words of the bit node's
        // parent; base_of checks them), or the bit views' words, on the path
        // from the bit node up.
        if (!provisional && g.word_degree != word_bits_ &&
            !above_bits(g.word_degree))
          fail("batch '" + g.name + "' reads the bits of GF(2^" +
               std::to_string(g.word_degree) + ") words, but domain " + d_.name +
               "'s packing tree has no path from GF(2) to them below K");
        auto make = [&](auto wtag) {
          constexpr size_t W = decltype(wtag)::value;
          std::vector<Elt> dual;
          if constexpr (W == F::kSubFieldBits) {
            const PackedBasis<F> basis(f);
            for (size_t j = 0; j < W; ++j) dual.push_back(basis.dual(j));
          } else {
            dual = PackingStage<F>(f, 1, W).dual;
          }
          auto map = std::make_shared<BitViewMap<F, W>>(
              f, g.name, K, std::vector<BatchSpace>{}, std::move(dual));
          add_all(*map);
          map->finish();
          std::shared_ptr<const BitViewMap<G, W>> mg;
          if constexpr (std::is_same_v<G, F>)
            mg = std::move(map);
          else
            mg = std::make_shared<BitViewMap<G, W>>(fg, *map);
          return std::shared_ptr<const BatchOperands<G>>(
              std::make_shared<ViewBitOperands<G, W>>(fg, rg, std::move(mg),
                                                      kernel_width(
                                                          g.width, g.degree)));
        };
        if (g.word_degree == 16)
          ops = make(std::integral_constant<size_t, 16>{});
        else if (g.word_degree == 8)
          ops = make(std::integral_constant<size_t, 8>{});
        else
          ops = make(std::integral_constant<size_t, 32>{});
      }
    } else {
      auto map = std::make_shared<FieldViewMap<F>>(f, g.name, K,
                                                   std::vector<BatchSpace>{});
      add_all(*map);
      std::shared_ptr<const FieldViewMap<G>> mg;
      if constexpr (std::is_same_v<G, F>)
        mg = std::move(map);
      else
        mg = std::make_shared<FieldViewMap<G>>(fg, *map);
      ops = std::make_shared<ViewFieldOperands<G>>(fg, rg, std::move(mg),
                                                   g.word_degree, g.eval);
    }
    return ops;
  }

  void build();

  // ------------------------------------------- the domain's realization --
  // The domain's decisions beyond the realized program's elements
  // (ir::DomainRealization::decisions): each predicate's reasons and costs
  // and its batched form's class, the batch groups with their choices and
  // counted work (a group placed in a batch without its predicates and
  // width, which are its batch's), the packing chains and their report
  // note, the Boolean group's choice (without its target, which is its
  // checks') and work, and the Ligero choice. The placements, the triples'
  // operands, the batches' parts and widths and the Boolean checks' target
  // are read from the program (read_realization).
  struct Decisions {
    std::vector<PredPlan> preds;
    std::vector<Group> groups;
    std::map<std::pair<size_t, size_t>, std::vector<size_t>> chains;
    std::string chain_costs;
    PlacementChoice bit_choice;
    OpCounts bool_work;
    std::optional<compiler::LigeroChoice> lig;
    // The target of each Boolean check, by node, from the program.
    std::map<size_t, Placement> type_where;
  };
  static void put_counts(std::vector<uint8_t> &out, const OpCounts &c) {
    for (uint64_t x : {c.mul, c.add, c.mac, c.reduce, c.inv, c.lane_lookup,
                       c.lane_mul, c.lane_term, c.lin, c.map_mul, c.map_add,
                       c.map_mac, c.region})
      put_u64(out, x);
  }
  static OpCounts get_counts(compiler::ByteReader &r) {
    OpCounts c;
    for (uint64_t *x : {&c.mul, &c.add, &c.mac, &c.reduce, &c.inv,
                        &c.lane_lookup, &c.lane_mul, &c.lane_term, &c.lin,
                        &c.map_mul, &c.map_add, &c.map_mac, &c.region})
      *x = r.u64();
    return c;
  }
  // A placement choice, its target written when WHERE.
  static void put_choice(std::vector<uint8_t> &out, const PlacementChoice &c,
                         bool where = true) {
    if (where) put_u64(out, uint64_t(c.where));
    put_u64(out, c.width);
    put_str(out, c.why);
    put_u64(out, c.candidates.size());
    for (const auto &k : c.candidates) {
      put_u64(out, uint64_t(k.where));
      put_u64(out, k.admissible ? 1 : 0);
      compiler::put_f64(out, k.us);
      compiler::put_f64(out, k.bytes);
      put_u64(out, k.terms);
      put_u64(out, k.width);
      put_str(out, k.why_not);
    }
    compiler::put_f64(out, c.growth);
  }
  static Placement get_placement(compiler::ByteReader &r) {
    const uint64_t p = r.u64();
    if (p > uint64_t(Placement::kBatch)) r.fail();
    return Placement(uint8_t(p));
  }
  static BatchEval get_eval(compiler::ByteReader &r) {
    const uint64_t e = r.u64();
    if (e > uint64_t(BatchEval::kField)) r.fail();
    return BatchEval(uint8_t(e));
  }
  static PlacementChoice get_choice(compiler::ByteReader &r,
                                    bool where = true) {
    PlacementChoice c;
    if (where) c.where = get_placement(r);
    c.width = unsigned(r.u64());
    c.why = r.str();
    const size_t n = r.count(48);
    for (size_t i = 0; r.ok() && i < n; ++i) {
      PlacementCandidate k;
      k.where = get_placement(r);
      k.admissible = r.u64() != 0;
      k.us = r.f64();
      k.bytes = r.f64();
      k.terms = r.u64();
      k.width = unsigned(r.u64());
      k.why_not = r.str();
      c.candidates.push_back(std::move(k));
    }
    c.growth = r.f64();
    return c;
  }
  // This domain's realization record, as read_realization reads it.
  std::vector<uint8_t> realization_bytes() const {
    std::vector<uint8_t> out;
    put_u64(out, pplan_.size());
    for (const PredPlan &pp : pplan_) {
      put_str(out, pp.why);
      put_str(out, pp.costs);
      put_u64(out, uint64_t(pp.eval));
      put_u64(out, pp.word_degree);
      put_u64(out, pp.operands);
      // A batched predicate's group is its batch's.
      put_u64(out, pp.where == Placement::kBatch ? 0 : uint64_t(pp.group + 1));
      put_u64(out, uint64_t(pp.pin));
    }
    put_u64(out, groups_.size());
    for (const Group &g : groups_) {
      const bool batched = g.choice.where == Placement::kBatch;
      put_u64(out, batched ? 1 : 0);
      if (!batched) {
        put_u64(out, g.preds.size());
        for (size_t k : g.preds) put_u64(out, k);
        put_u64(out, g.width);
      }
      put_u64(out, uint64_t(g.eval));
      put_u64(out, g.word_degree);
      put_u64(out, g.n);
      put_u64(out, g.degree);
      put_str(out, g.name);
      put_choice(out, g.choice, !batched);
      put_u64(out, g.pinned ? 1 : 0);
      put_counts(out, g.work);
    }
    put_u64(out, chains_.size());
    for (const auto &[edge, chain] : chains_) {
      put_u64(out, edge.first);
      put_u64(out, edge.second);
      put_u64(out, chain.size());
      for (size_t x : chain) put_u64(out, x);
    }
    put_str(out, chain_costs_);
    put_choice(out, bit_choice_, false);
    put_counts(out, bool_work_);
    put_u64(out, lig_ ? 1 : 0);
    if (lig_) {
      const compiler::LigeroChoice &c = *lig_;
      for (uint64_t x : {uint64_t(c.N), uint64_t(c.k), uint64_t(c.t),
                         uint64_t(c.masking), uint64_t(c.reps),
                         uint64_t(c.half), uint64_t(c.fallback ? 1 : 0),
                         c.goal_num,
                         uint64_t(c.A), uint64_t(c.a), uint64_t(c.l),
                         c.cert.count,
                         uint64_t(c.cert.unique_decoding ? 1 : 0), c.cert.m,
                         c.cert.bj, c.cert.h})
        put_u64(out, x);
      for (double x : {c.ip_bits, c.commit, c.test, c.column})
        compiler::put_f64(out, x);
      // The polynomial opening test's batching degree.
      if (c.masking == LigeroMasking::kPolynomial) {
        put_u64(out, c.s);
        // 0 the polynomial test, 2 the evaluation test (1 is no test).
        put_u64(out, c.evaluation ? 2 : 0);
        if (c.evaluation) {
          put_u64(out, c.eval_rounds);
          put_u64(out, c.eval_first_restricted ? 1 : 0);
          put_u64(out, c.grind_bits);
        }
      }
    }
    return out;
  }

  // The program P's target of predicate Q as a placement: its own (equal),
  // or its realization's (an integer mod_0); the realized predicate's for a
  // predicate realized by another (Target::kRealized); none for another
  // body.
  static std::optional<Placement> placement_of(const ir::Program &P,
                                               const ir::Predicate &q,
                                               int depth = 0) {
    const ir::Target *t = nullptr;
    if (q.body == ir::Predicate::kEqual) t = &q.target;
    if (q.body == ir::Predicate::kMod && q.mod.target) t = &*q.mod.target;
    if (t == nullptr) return std::nullopt;
    if (t->kind == ir::Target::kRealized) {
      if (t->id >= P.predicates.size() || depth > 0) return std::nullopt;
      return placement_of(P, P.predicates[t->id], depth + 1);
    }
    switch (t->kind) {
      case ir::Target::kAffine:
        return Placement::kAffine;
      case ir::Target::kQuadratic:
        return Placement::kQuadratic;
      case ir::Target::kBatch:
        return Placement::kBatch;
      default:
        return Placement::kCircuit;
    }
  }
  // The node of leaf E of program P, or none.
  static std::optional<size_t> leaf_node(const ir::Program &P, ir::Id e) {
    if (e == ir::kNone || e >= P.nodes.size()) return std::nullopt;
    const ir::Expr &x = P.nodes[e];
    if (x.op != ir::Expr::kLeaf || x.x >= P.values.size()) return std::nullopt;
    const ir::Id c = P.values[x.x].cnode;
    if (c == ir::kNone) return std::nullopt;
    return size_t(c);
  }

  // The decisions of this domain: from the realized program P, each
  // predicate's placement (its predicate's target), a triple's operands,
  // each batch group's predicates and width (its batch's parts and width)
  // and the Boolean checks' targets; the rest from the realization record
  // B. None, with misfit_ set, when B is malformed or the program does not
  // hold this domain's declarations.
  std::optional<Decisions> read_realization(const ir::Program &P,
                                            const std::vector<uint8_t> &b) {
    const ir::Id di = ir::Id(d_.index);
    // The program's predicates of the domain's declarations.
    std::vector<const ir::Predicate *> decl(d_.preds_.size(), nullptr);
    Decisions d;
    for (const ir::Predicate &q : P.predicates) {
      if (q.origin.domain != di) continue;
      if (q.origin.kind == ir::Origin::kDecl) {
        if (q.origin.index >= decl.size() || decl[q.origin.index] != nullptr) {
          misfit_ = "the realized program's predicate '" + q.name +
                    "' is no declaration of the domain";
          return std::nullopt;
        }
        decl[q.origin.index] = &q;
      } else if (q.origin.kind == ir::Origin::kTypeCheck) {
        const auto w = placement_of(P, q);
        if (w) d.type_where[size_t(q.origin.index)] = *w;
      }
    }
    for (size_t k = 0; k < decl.size(); ++k)
      if (decl[k] == nullptr) {
        misfit_ = "the predicate '" + d_.preds_[k].name +
                  "' is no predicate of the realized program";
        return std::nullopt;
      }
    compiler::ByteReader r(b);
    const size_t np = r.count(48);
    if (np != d_.preds_.size()) {
      misfit_ = "its realization has another number of predicates";
      return std::nullopt;
    }
    for (size_t k = 0; r.ok() && k < np; ++k) {
      PredPlan pp;
      pp.why = r.str();
      pp.costs = r.str();
      pp.eval = get_eval(r);
      pp.word_degree = r.u64();
      pp.operands = r.u64();
      pp.group = long(r.u64()) - 1;
      pp.pin = get_placement(r);
      const auto w = placement_of(P, *decl[k]);
      if (!w) {
        misfit_ = "the predicate '" + d_.preds_[k].name + "' has no target";
        return std::nullopt;
      }
      pp.where = *w;
      if (pp.where == Placement::kQuadratic) {
        const ir::Expr *l = decl[k]->lhs < P.nodes.size() ? &P.nodes[decl[k]->lhs]
                                                          : nullptr;
        const auto a = l && l->op == ir::Expr::kMul ? leaf_node(P, l->a) : std::nullopt;
        const auto bb = l && l->op == ir::Expr::kMul ? leaf_node(P, l->b) : std::nullopt;
        const auto c = leaf_node(P, decl[k]->rhs);
        if (!a || !bb || !c) {
          misfit_ = "the triple '" + d_.preds_[k].name + "' is not a b = c";
          return std::nullopt;
        }
        pp.tri = TripleForm{*a, *bb, *c};
      }
      if (pp.where == Placement::kBatch) pp.group = -1;
      d.preds.push_back(std::move(pp));
    }
    const size_t ng = r.count(8);
    for (size_t i = 0; r.ok() && i < ng; ++i) {
      Group g;
      const bool batched = r.u64() != 0;
      if (!batched) {
        const size_t n = r.count(8);
        for (size_t j = 0; r.ok() && j < n; ++j) {
          const size_t k = r.u64();
          if (k >= np) r.fail();
          g.preds.push_back(k);
        }
        g.width = unsigned(r.u64());
      }
      g.eval = get_eval(r);
      g.word_degree = r.u64();
      g.n = r.u64();
      g.degree = unsigned(r.u64());
      g.name = r.str();
      g.choice = get_choice(r, !batched);
      if (batched) {
        // Its predicates and width are its batch's.
        g.choice.where = Placement::kBatch;
        const ir::Batch *bt = nullptr;
        for (const ir::Batch &x : P.batches)
          if (x.domain == di && x.name == g.name) bt = &x;
        if (bt == nullptr) {
          misfit_ = "the batch '" + g.name + "' is no batch of the realized program";
          return std::nullopt;
        }
        for (ir::Id part : bt->parts) {
          const ir::Predicate &q = P.predicates.at(part);
          if (q.origin.kind != ir::Origin::kDecl || q.origin.domain != di ||
              q.origin.index >= np) {
            misfit_ = "a part of the batch '" + g.name +
                      "' is no predicate of the domain";
            return std::nullopt;
          }
          g.preds.push_back(size_t(q.origin.index));
          if (d.preds[q.origin.index].where != Placement::kBatch) r.fail();
          d.preds[q.origin.index].group = long(i);
        }
        g.width = unsigned(bt->width);
        g.merged = bt->merged;
      }
      g.pinned = r.u64() != 0;
      g.work = get_counts(r);
      d.groups.push_back(std::move(g));
    }
    for (const PredPlan &pp : d.preds)
      if (pp.group >= long(ng) || pp.group < -1 ||
          (pp.where == Placement::kBatch && pp.group < 0))
        r.fail();
    const size_t nc = r.count(24);
    for (size_t i = 0; r.ok() && i < nc; ++i) {
      const size_t lo = r.u64(), hi = r.u64();
      std::vector<size_t> chain(r.count(8));
      for (size_t &x : chain) x = r.u64();
      d.chains[{lo, hi}] = std::move(chain);
    }
    d.chain_costs = r.str();
    d.bit_choice = get_choice(r, false);
    d.bool_work = get_counts(r);
    if (r.u64() != 0) {
      compiler::LigeroChoice c;
      c.N = r.u64();
      c.k = r.u64();
      c.t = r.u64();
      const uint64_t m = r.u64();
      if (m > uint64_t(LigeroMasking::kPolynomial)) r.fail();
      c.masking = LigeroMasking(m);
      c.reps = r.u64();
      c.half = r.u64();
      c.fallback = r.u64() != 0;
      c.goal_num = r.u64();
      c.A = r.u64();
      c.a = r.u64();
      c.l = r.u64();
      c.cert.count = r.u64();
      c.cert.unique_decoding = r.u64() != 0;
      c.cert.m = r.u64();
      c.cert.bj = r.u64();
      c.cert.h = r.u64();
      c.ip_bits = r.f64();
      c.commit = r.f64();
      c.test = r.f64();
      c.column = r.f64();
      if (c.masking == LigeroMasking::kPolynomial) {
        c.s = r.u64();
        const uint64_t test = r.u64();
        if (test != 0 && test != 2) r.fail();
        c.evaluation = test == 2;
        if (c.evaluation) {
          c.eval_rounds = r.u64();
          c.eval_first_restricted = r.u64() != 0;
          const uint64_t g = r.u64();
          if (g > kMaxGrindBits) r.fail();
          c.grind_bits = unsigned(g);
        }
      }
      d.lig = c;
    }
    if (!r.done()) return std::nullopt;
    return d;
  }

  // The checks that every element of this domain's realization is one of
  // the realized program P's, and every element of P on the domain one of
  // its: the batches in order, the lowerings' affine rows and the declared
  // triples, the circuit and its emission order. Sets misfit_ on the first
  // that fails.
  void check_claims(const ir::Program &P) {
    const ir::Id di = ir::Id(d_.index);
    auto fail_claim = [&](const std::string &why) {
      if (misfit_.empty()) misfit_ = why;
    };
    // The batches, in the kernels' order, each with its parts.
    std::vector<const ir::Batch *> bs;
    for (const ir::Batch &b : P.batches)
      if (b.domain == di) bs.push_back(&b);
    if (bs.size() != bplan_.size())
      fail_claim("the realized program has " + std::to_string(bs.size()) +
                 " batches of the domain, its realization " +
                 std::to_string(bplan_.size()));
    for (size_t i = 0; i < bs.size() && i < bplan_.size(); ++i) {
      const auto sh = bplan_[i].kernel->shape();
      if (bs[i]->name != bplan_[i].name || bs[i]->instances != sh.instances ||
          bs[i]->degree != sh.degree || bs[i]->rounds != sh.rounds)
        fail_claim("the batch '" + bplan_[i].name +
                   "' is not the realized program's batch " + std::to_string(i));
    }
    // The lowerings' affine rows and the declared triples.
    std::set<uint64_t> rows, quads;
    for (const ir::Predicate &q : P.predicates) {
      if (q.origin.domain != di) continue;
      if (q.origin.kind == ir::Origin::kAffineRow &&
          placement_of(P, q) == Placement::kAffine)
        rows.insert(q.origin.index);
      if (q.origin.kind == ir::Origin::kQuad &&
          placement_of(P, q) == Placement::kQuadratic)
        quads.insert(q.origin.index);
    }
    for (size_t i = 0; i < d_.affine_.size(); ++i)
      if (d_.affine_[i].pred < 0 && !rows.count(i))
        fail_claim("the affine row '" + d_.affine_[i].name +
                   "' is no predicate of the realized program");
    for (size_t i = 0; i < d_.quads_.size(); ++i)
      if (!quads.count(i))
        fail_claim("a declared triple of the domain is no predicate of the "
                   "realized program");
    // The circuit and its emission order.
    // The domain's own circuit is its first; a link circuit follows it.
    const ir::Circuit *c = nullptr;
    for (const ir::Circuit &x : P.circuits)
      if (x.domain == di && c == nullptr) c = &x;
    if ((c != nullptr) != gkr_) {
      fail_claim(gkr_ ? "the realized program has no circuit of the domain"
                      : "the realized program has a circuit of a domain "
                        "without GKR");
      return;
    }
    if (c == nullptr) return;
    if (c->entries.size() != circuit_entries_.size()) {
      fail_claim("the realized program's circuit has another emission order");
      return;
    }
    using CE = DomainPlan::CircuitEntry;
    for (size_t i = 0; i < circuit_entries_.size(); ++i) {
      const CE &e = circuit_entries_[i];
      const ir::CircuitEntry &x = c->entries[i];
      bool same = false;
      switch (e.kind) {
        case CE::kTypeCheck: {
          const ir::Predicate *q =
              x.id < P.predicates.size() ? &P.predicates[x.id] : nullptr;
          same = x.kind == ir::CircuitEntry::kTypeCheck && q != nullptr &&
                 q->origin.kind == ir::Origin::kTypeCheck &&
                 q->origin.index == e.id;
          break;
        }
        case CE::kAlignment:
          same = x.kind == ir::CircuitEntry::kAlignment && x.id == e.id;
          break;
        case CE::kPredicate: {
          const ir::Predicate *q =
              x.id < P.predicates.size() ? &P.predicates[x.id] : nullptr;
          same = x.kind == ir::CircuitEntry::kPred && q != nullptr &&
                 q->origin.kind == ir::Origin::kDecl && q->origin.index == e.id;
          break;
        }
        default:
          same = x.kind == ir::CircuitEntry::kRealization && x.real.name == e.name;
      }
      if (!same) {
        fail_claim("entry " + std::to_string(i) +
                   " of the circuit is not the realized program's");
        return;
      }
    }
  }

  const D &d_;
  const CompilePlan &plan_;
  Provisional *prov_ = nullptr;
  // The inputs-only provisional pass, and its bit_groups().
  bool inputs_only_ = false;
  size_t bit_groups_ = 0;
  // The expression emitter of the circuit being built (build() only).
  ExprEmitter<F, CLogic> *emitter_ = nullptr;
  std::unique_ptr<Circuit<F>> circ_;
  // The translation-validation certificate of circ_, when compiled here or
  // by the donor of a fresh compile.
  std::shared_ptr<const GkrCertificate<F>> gkr_cert_;
  // The realization record build() reads, whether the domain was built
  // from it, and what the circuit's record holds beyond its layers (the
  // scheduler's packed bits).
  // The realized program the domain is built from (build() only).
  const DomainSource *source_ = nullptr;
  // Whether the domain was read from a runtime file's state (FromState),
  // which holds no GKR certificate.
  bool from_state_ = false;
  // During a load (FromState): the runtime file, the domain's section
  // prefix and the party the load is for.
  const RuntimeFile *rt_ = nullptr;
  std::string rt_prefix_;
  RuntimeRole rt_role_ = RuntimeRole::kBoth;
  // A loaded domain's range requests (range_checks) and link in the
  // exponent's spec (link), from its state.
  std::vector<RangeCheck> range_checks_;
  std::shared_ptr<const LinkSpec<F>> link_spec_;
  bool loaded_ = false;
  // A domain read from a runtime file: its batches' kernels, and the plan
  // and report its compile computed (state_io).
  std::vector<std::shared_ptr<const BatchKernel<F, Hash>>> state_kernels_;
  DomainPlan state_plan_;
  std::string state_report_;
  // The tableau's opened columns and Ligero mode the tree plan was built
  // with.
  size_t tree_opened_ = 0;
  LigeroMode tree_mode_;
  // Why a record did not restore the domain ("" when it did, or none was
  // given).
  std::string misfit_;
  std::vector<std::pair<size_t, size_t>> sched_packed_;
  std::vector<Slot> slots_;
  std::map<size_t, size_t> cells_;  // node id -> first circuit input
  // A link's uncommitted inputs (LinkSpec::inputs): node id -> first
  // circuit input, in [link_begin_, link_begin_ + link_n_).
  std::map<size_t, size_t> link_cells_;
  size_t link_begin_ = 0, link_n_ = 0;
  // The link's circuit on its binary domain (link_circuit()).
  std::unique_ptr<LinkCircuit> link_circuit_;
  std::map<std::pair<size_t, bool>, Wires> pub_wires_;
  std::map<size_t, Wires> cell_wires_;
  std::set<size_t> views_read_;          // bit views a circuit reads
  std::map<size_t, size_t> view_at_;     // bit view -> first circuit input
  std::map<size_t, Wires> view_wires_;
  IndexMap filler_;                      // zero inputs (alignment)
  PackingTree tree_;
  // The packing chains' modeled costs (choose_chains), for the report.
  std::string chain_costs_;
  // The packing chains taken (choose_chains; empty: the default tree).
  std::map<std::pair<size_t, size_t>, std::vector<size_t>> chains_;
  std::unique_ptr<TreePlan<F, Hash>> tplan_;
  size_t word_bits_ = 0;                 // bits per packed word
  PrefixSubfieldTest<F, Hash> subfield_;
  std::vector<Rows> rows_;
  std::vector<PredPlan> pplan_;
  size_t ncircuits_ = 0;  // circuit constraints: closures and predicates
  // Whether the domain runs GKR: false when it has no circuit constraint.
  bool gkr_ = true;
  std::vector<BatchPlan> bplan_;
  // Each batch's table nodes, parallel to bplan_ (the declared batches,
  // then the batched Boolean checks).
  std::vector<std::vector<size_t>> btables_;
  // The Boolean checks' group: its placement and the costs weighed; the
  // Bit cells checked as triples; the batch's kernel and tables (null when
  // it is not batched).
  static constexpr size_t kBitCheckTerms = 3;
  PlacementChoice bit_choice_;
  OpCounts bool_work_;
  size_t bit_group_n_ = 0;
  std::set<size_t> triple_bits_;
  // The Boolean checks by value and target (DomainPlan::type_checks).
  std::vector<DomainPlan::TypeCheck> type_checks_;
  // The circuit's constraints in emission order (DomainPlan).
  std::vector<DomainPlan::CircuitEntry> circuit_entries_;
  // The walk of the circuit's expression emission (expr.h's EmitWalk), when
  // emitted here or by the donor of a fresh compile; null otherwise: its
  // nodes, their wires, and per circuit entry its block.
  std::shared_ptr<EmitWalk<F>> walk_;
  std::shared_ptr<BatchKernel<F, Hash>> bool_kernel_;
  std::vector<size_t> bool_tables_;
  // The kernels of the declared batches (Domain::batch), in order.
  std::vector<std::shared_ptr<const BatchKernel<F, Hash>>> decl_kernels_;
  // The predicates' batch groups (merged for costing; placed in a batch or
  // not), and the kernels of those placed in a batch.
  std::vector<Group> groups_;
  std::vector<std::shared_ptr<BatchKernel<F, Hash>>> group_kernels_;
  // Each batch group's spaces, in table order.
  std::vector<std::vector<BatchSpace>> group_spaces_;
  // The packed run of Bit cells and bit views: its first and last inputs.
  size_t run_begin_ = 0, run_end_ = 0;
  // The viewed words of the packed run (aliased and composed), in input
  // order (the plan export's Circuit.aliases).
  std::vector<DomainPlan::ViewWord> view_aliases_;
  size_t batch_bit_checks_ = 0;
  size_t total_rows_ = 0, late_bits_ = 0, bit_products_ = 0;
  size_t cell_bit_checks_ = 0, packed_bits_ = 0, packed_zero_bits_ = 0;
  // Without relative packing: each Bit cell node's Boolean check, by node
  // id (true: a circuit constraint; false: quadratic triples).
  std::map<size_t, bool> bit_checks_;
  size_t view_words_ = 0, derived_bit_checks_ = 0;
  size_t block_enc_ = 0, param_nw_ = 0, param_w_ = 0;
  std::optional<compiler::LigeroChoice> lig_;
  // The tableau: code length N = block_ext, k = block, and its rows.
  size_t param_N_ = 0, param_k_ = 0, param_nrow_ = 0;
};

template <class F, class RSF, class S>
void CompiledDomain<F, RSF, S>::check_bindings() const {
  const NodeList &N = nodes();
  const F &f = d_.field();
  for (const auto &[x, view] : d_.bound_) {
    const Node &xn = N[x];
    const std::string what = "binding of '" + xn.name + "'";
    // B1: phase-0 advice or a private input, of type Subfield or Field. A
    // view of digits does not preserve Booleanity, so a Bit is never bound.
    if ((xn.kind != Kind::kAdvice && xn.kind != Kind::kPrivateInput) ||
        plan_.phase[x] != 0)
      fail(
          what + ": only phase-0 advice and private inputs are bound; '" +
          xn.name + "' is a phase-" + std::to_string(plan_.phase[x]) + " " +
          (xn.kind == Kind::kAdvice ? "advice value" : "node of another kind"));
    if (xn.type.base == Base::kBit)
      fail(what + ": a Bit value is not bound (a view of digits does not "
           "preserve Booleanity)");
    // B2: not a batch table, a bit-view source or a quadratic operand.
    for (const auto &b : d_.batches_)
      for (size_t t : b.tables)
        if (t == x)
          fail(what + ": it is a table of the batch '" + b.name + "'");
    for (const auto &[v, sel] : d_.views_)
      if (N[v].deps.at(0) == x)
        fail(what + ": it is the source of the bit view '" + N[v].name + "'");
    for (const auto &q : d_.quads_)
      if (q.a == x || q.b == x || q.c == x)
        fail(what + ": it is a quadratic triple operand");
    for (const auto &t : view.terms) {
      const Node &tn = N[t.node];
      // B3: operator-free terms reading unbound phase-0 cells of this domain
      // computed from X alone (no chain, no cycle), and constants (the
      // offset of an x + c request).
      if (!t.chain.empty())
        fail(what + ": the view applies the operator '" + t.chain[0]->name +
             "'");
      if (tn.kind == Kind::kConstant) {
        if (xn.type.base == Base::kSubfield && d_.prime != Space::kField &&
            !subfield_contains(f, t.scale))
          fail(what + ": a coefficient lies outside the prime field");
        continue;
      }
      if (tn.domain != d_.index || !plan_.cell(t.node) ||
          tn.kind != Kind::kAdvice || tn.deps != std::vector<size_t>{x})
        fail(what + ": the view reads '" + tn.name + "', which is not a "
             "phase-0 advice cell of domain " + d_.name + " computed from '" +
             xn.name + "' alone");
      // B4: a Subfield X is viewed in S: prime-field coefficients and
      // Subfield or Bit terms. In a prime field (DomainProfile::prime =
      // kField) the designated subfield is the field, so a Field term lies
      // in it (the range planner declares its digits Field there).
      if (xn.type.base == Base::kSubfield && d_.prime != Space::kField) {
        if (!subfield_contains(f, t.scale))
          fail(what + ": a coefficient lies outside the prime field");
        if (tn.type.base == Base::kField)
          fail(what + ": the Subfield value is viewed through the Field "
               "value '" + tn.name + "'");
      }
      // B5: the digits share X's phase (0).
      if (plan_.phase[t.node] != 0)
        fail(what + ": the view reads the late value '" + tn.name + "'");
    }
  }
}

// Each predicate's placement (Placement, expr.h; placement.h). A predicate
// that reads a structured operator (no circuit expansion) is pinned to
// affine rows: a pin elsewhere, or an expression that is not affine, is a
// CompileError. Otherwise a pin decides, then affine rows when the
// expression is affine, then the placement rule. The predicates of one
// batched form (batch_form.h: one polynomial Q, operands of one class: Bit
// views in characteristic 2, or cells of one subfield, or of the field)
// merge into one group, which goes to the cheapest admissible target among
// one batch over all their instances, the circuit, and quadratic triples
// (a b - c on committed phase-0 Field cells: Ligero's quadratic test, no
// circuit term), by the profile's rates. A predicate pinned to a batch
// joins its form's batch, or makes one. The compiler adds no layer
// boundary; materialize does.
template <class F, class RSF, class S>
void CompiledDomain<F, RSF, S>::place_predicates(const Decisions *dec) {
  const NodeList &N = nodes();
  const F &f = d_.field();
  auto pub = [&](size_t id) { return is_public(N[id].kind); };
  // Whether an affine row reads ID: not a value only a circuit reads, nor
  // a view of one (flatten reads a derived or bound node through its
  // terms).
  std::map<size_t, bool> readable_at;
  std::function<bool(size_t)> readable = [&](size_t id) -> bool {
    if (d_.circuit_only(id) || N[id].type.base == Base::kBytes) return false;
    // A link's uncommitted inputs have no cell: a predicate that reads one
    // has no affine row and goes to the circuit.
    if (d_.link_ && d_.link_->is_input(id)) return false;
    if (!((N[id].kind == Kind::kDerived || plan_.bound.count(id)) &&
          N[id].domain == d_.index))
      return true;
    auto it = readable_at.find(id);
    if (it != readable_at.end()) return it->second;
    bool ok = true;
    for (const auto &t : expr(id).terms) ok = ok && readable(t.node);
    readable_at[id] = ok;
    return ok;
  };
  // A committed phase-0 Field cell of this domain, which a triple reads.
  auto field_cell = [&](size_t id) {
    return N[id].domain == d_.index && plan_.cell(id) &&
           N[id].kind != Kind::kPad && N[id].kind != Kind::kPadCopy &&
           N[id].type.base == Base::kField && !in_subfield_region(id);
  };
  const PlacementRates &rates = d_.p_.rates;
  std::vector<std::optional<TripleForm>> tris(d_.preds_.size());
  std::vector<std::string> batch_nots(d_.preds_.size());
  std::vector<size_t> pending;
  pplan_.assign(d_.preds_.size(), PredPlan{});
  // Predicates that certainly have no affine form skip affine_form, whose
  // forms of their operands cost the size of every value a view reads.
  AffineScreen<F> screen(pub, readable);
  if (dec != nullptr) {
    pplan_ = dec->preds;
    groups_ = dec->groups;
    for (size_t k = 0; k < d_.preds_.size(); ++k) {
      const auto &p = d_.preds_[k];
      PredPlan &pp = pplan_[k];
      ExprPtr<F> body = p.e;
      if (p.truth)
        body = expr_internal::binary(
            ExprOp::kAdd, expr_internal::scale(p.e, f.mone()),
            expr_internal::constant<F>(&f, {f.one()}, {}), "assert_true");
      if (pp.where == Placement::kAffine) {
        pp.aff = affine_form(body, pub, readable);
        check(pp.aff.has_value(), "a cached affine placement has a form");
      } else if (pp.where == Placement::kBatch) {
        std::string why;
        pp.form = batch_form<F>(body, why, kMaxFormMonomials,
                                /*pad_affine=*/true);
        check(pp.form.has_value(), "a cached batch placement has a form");
      }
    }
    return;
  }
  for (size_t k = 0; k < d_.preds_.size(); ++k) {
    const auto &p = d_.preds_[k];
    PredPlan &pp = pplan_[k];
    const std::string what =
        std::string(p.truth ? "assert_true" : "assert_zero") + " '" + p.name +
        "'";
    // assert_true(b) is 1 - b = 0 in affine rows.
    ExprPtr<F> body = p.e;
    if (p.truth)
      body = expr_internal::binary(
          ExprOp::kAdd, expr_internal::scale(p.e, f.mone()),
          expr_internal::constant<F>(&f, {f.one()}, {}), "assert_true");
    // assert_true's 1 - b has a form exactly when b does.
    if (screen.possible(*p.e)) pp.aff = affine_form(body, pub, readable);
    const size_t degree = expr_degree(p.e);
    std::optional<TripleForm> tri;
    if (!p.truth) tri = triple_form(body);
    if (tri &&
        !(field_cell(tri->a) && field_cell(tri->b) && field_cell(tri->c)))
      tri.reset();
    tris[k] = tri;
    const Placement pin = forced(p.name, *p.pin);
    pp.pin = pin;
    // The batched form, or why there is none.
    std::string &batch_not = batch_nots[k];
    if (p.e->structured) {
      batch_not = "it reads the structured operator '" +
                  p.e->structured_op + "'";
    } else if (pp.aff) {
      batch_not = "it is affine";
    } else if (degree == kCircuitDegree) {
      batch_not = "Logic builds its comparisons and reductions";
    } else if (degree > kMaxBatchDegree) {
      batch_not = "it is of degree " + std::to_string(degree) +
                  ", above the " + std::to_string(kMaxBatchDegree) +
                  " a batch admits";
    } else {
      // No affine form (gates on constants that only fold here): an affine
      // polynomial joins a batch in the shape a b + c.
      auto form = batch_form<F>(body, batch_not, kMaxFormMonomials,
                                /*pad_affine=*/true);
      if (!form && degree > 2)
        batch_not = "it is of degree " + std::to_string(degree) + " (" +
                    batch_not + ")";
      if (form) {
        BatchEval eval = BatchEval::kField;
        size_t wdeg = 0;
        batch_not = batch_class(*form, eval, wdeg);
        // A predicate pinned to another target needs no batch rate.
        if (batch_not.empty() && pin != Placement::kAuto &&
            pin != Placement::kBatch)
          batch_not = std::string("pinned to ") + placement_name(pin);
        if (batch_not.empty()) {
          const unsigned w =
              batch_width(eval);
          batch_not = batch_shape_error(*form, eval, w);
        }
        if (batch_not.empty()) {
          pp.form = std::move(form);
          pp.operands = pp.form->atoms.size();
          pp.eval = eval;
          pp.word_degree = wdeg;
        }
      }
    }
    if (p.e->structured) {
      const std::string op = "'" + p.e->structured_op + "'";
      if (pin == Placement::kCircuit || pin == Placement::kQuadratic ||
          pin == Placement::kBatch)
        fail(what + " reads the structured operator " + op + ", which a "
             "circuit cannot expand, so it is pinned to affine rows; the pin "
             "to " + placement_name(pin) + " is refused");
      if (!pp.aff)
        fail(what + " reads the structured operator " + op + ", so it is "
             "pinned to affine rows, but it is not affine");
      pp.where = Placement::kAffine;
      pp.why = "reads the structured operator " + op;
    } else if (pin == Placement::kAffine) {
      if (!pp.aff) fail(what + " is pinned to affine rows but is not affine");
      pp.where = Placement::kAffine;
      pp.why = "pinned";
    } else if (pin == Placement::kQuadratic) {
      if (!tri)
        fail(what + " is pinned to quadratic triples but is not a b - c on "
             "committed phase-0 Field cells");
      pp.where = Placement::kQuadratic;
      pp.tri = *tri;
      pp.why = "pinned";
    } else if (pin == Placement::kCircuit) {
      pp.where = Placement::kCircuit;
      pp.why = "pinned";
    } else if (pin == Placement::kBatch) {
      if (!pp.form)
        fail(what + " is pinned to a field batch, but " + batch_not);
      pp.where = Placement::kBatch;
      pp.why = "pinned";
      pending.push_back(k);
    } else if (pp.aff) {
      pp.where = Placement::kAffine;
      pp.why = "affine";
    } else if (!tri && !pp.form) {
      pp.where = Placement::kCircuit;
      pp.why = p.e->logic   ? "Logic gadgets"
               : degree > 2 && degree != kCircuitDegree
                   ? "degree " + std::to_string(degree)
                   : "not affine";
    } else {
      pending.push_back(k);
    }
  }

  // The circuit's quad terms and layers of predicate K, shared by the
  // predicates of one structure, and kept on the domain for the system's
  // next compile, which then gives each predicate the cost this one did.
  std::map<std::vector<uint8_t>, std::pair<size_t, size_t>> terms_of;
  auto terms = [&](size_t k) {
    const auto &p = d_.preds_[k];
    const auto at = std::make_pair(p.e.get(), p.truth);
    auto done = d_.pred_terms_.find(at);
    if (done != d_.pred_terms_.end()) return done->second;
    const auto key = structure_key(p.e);
    auto it = terms_of.find(key);
    if (it == terms_of.end())
      it = terms_of.emplace(key, predicate_terms(p)).first;
    d_.pred_terms_.emplace(at, it->second);
    return it->second;
  };
  // A predicate's instances in a batch: bit-sliced lanes are whole.
  auto instances = [&](size_t k) {
    const size_t n = d_.preds_[k].e->n;
    return pplan_[k].eval == BatchEval::kBitSliced ? (n + 63) / 64 * 64 : n;
  };

  // The merged batches (Domain::merge_batch): each one group of its
  // predicates, in declaration order, of one operand class and the same
  // coordinates, at the class's skip width.
  std::vector<bool> in_merge(d_.preds_.size(), false);
  std::vector<Group> merges;
  for (const auto &m : d_.merges_) {
    Group g;
    g.merged = true;
    g.pinned = true;
    g.name = m.name;
    for (const Placement *key : m.preds) {
      size_t k = 0;
      while (k < d_.preds_.size() && d_.preds_[k].pin.get() != key) ++k;
      if (k == d_.preds_.size())
        fail("merge_batch '" + m.name + "' of domain " + d_.name +
             ": a predicate of another domain");
      if (in_merge[k])
        fail("merge_batch '" + m.name + "': the predicate '" +
             d_.preds_[k].name + "' is merged twice");
      in_merge[k] = true;
      g.preds.push_back(k);
    }
    if (g.preds.size() < 2)
      fail("merge_batch '" + m.name + "': fewer than two predicates");
    std::sort(g.preds.begin(), g.preds.end());
    const size_t k0 = g.preds[0];
    g.eval = pplan_[k0].eval;
    g.word_degree = pplan_[k0].word_degree;
    g.n = instances(k0);
    for (size_t k : g.preds) {
      const PredPlan &pp = pplan_[k];
      if (pp.eval != g.eval || pp.word_degree != g.word_degree)
        fail("merge_batch '" + m.name + "': the predicates '" +
             d_.preds_[k0].name + "' and '" + d_.preds_[k].name +
             "' read operands of different classes");
      if (d_.preds_[k].e->n != d_.preds_[k0].e->n)
        fail("merge_batch '" + m.name + "': the predicates '" +
             d_.preds_[k0].name + "' and '" + d_.preds_[k].name +
             "' have different coordinates");
      g.degree = std::max(g.degree, pp.form->degree());
    }
    g.choice.where = Placement::kBatch;
    g.choice.width = batch_width(g.eval);
    g.choice.why = "merged";
    g.width = g.choice.width;
    merges.push_back(std::move(g));
  }

  // Groups by form: the evaluator, the leaves' degree and Q.
  auto key_of = [&](size_t k) {
    const PredPlan &pp = pplan_[k];
    std::vector<uint8_t> key = pp.form->shape_key(f);
    put_u64(key, uint64_t(pp.eval));
    put_u64(key, pp.word_degree);
    return key;
  };
  std::map<std::vector<uint8_t>, size_t> auto_of, pin_of;
  std::vector<Group> autos, pins;
  for (size_t k : pending) {
    const PredPlan &pp = pplan_[k];
    if (!pp.form || in_merge[k]) continue;
    const bool pinned = pp.pin == Placement::kBatch;
    auto &of = pinned ? pin_of : auto_of;
    auto &gs = pinned ? pins : autos;
    const auto key = key_of(k);
    auto it = of.find(key);
    if (it == of.end()) {
      it = of.emplace(key, gs.size()).first;
      Group g;
      g.eval = pp.eval;
      g.word_degree = pp.word_degree;
      g.degree = pp.form->degree();
      g.name = d_.preds_[k].name;
      g.pinned = pinned;
      gs.push_back(std::move(g));
    }
    Group &g = gs[it->second];
    g.preds.push_back(k);
    g.n += instances(k);
  }
  // The costs of a group (or of one predicate without a form) for
  // choose_placement(rates, cg, PIN). Its circuit's terms are counted last,
  // predicate by predicate, and only until the choice no longer reads them
  // (circuit_settled): then CheckGroup::circuit_partial.
  auto check_group = [&](const std::vector<size_t> &ks, const Group *g,
                         Placement pin) {
    CheckGroup cg;
    for (size_t k : ks) {
      cg.n += g ? instances(k) : d_.preds_[k].e->n;
      if (!tris[k]) cg.triple_not = "not a b - c on full-field cells";
    }
    if (d_.p_.product_free && cg.triple_not.empty())
      cg.triple_not = kProductFree;
    cg.bytes_triple = triple_coords() * double(cg.n) * coord_bytes();
    // Only an admissible triple's cost reads the provisional tableau.
    if (cg.triple_not.empty()) {
      cg.triple_rows = triple_rows(cg.n);
      cg.triple_hash_blocks = triple_hash_blocks(cg.n);
      cg.block_enc = prov_ ? prov_->tableau().block_enc : 0;
    }
    auto count_circuit = [&] {
      size_t depth = 0;
      for (size_t i = 0; i < ks.size(); ++i) {
        if (circuit_settled(rates, cg, pin)) {
          cg.circuit_partial = true;
          break;
        }
        const auto [t, l] = terms(ks[i]);
        cg.circuit_terms += t;
        depth = std::max(depth, l);
      }
      cg.bytes_circuit = circuit_bytes(depth, cg.circuit_terms);
    };
    if (g == nullptr) {
      cg.batch_not = batch_nots[ks[0]];
      count_circuit();
      return cg;
    }
    const auto &q = *pplan_[ks[0]].form;
    cg.degree = q.degree();
    cg.eval = g->eval;
    cg.parts = ks.size();
    cg.operands = q.atoms.size();
    cg.batch_not = batch_shape_error(q, g->eval, batch_width(g->eval));
    // A batch without rates takes no part in the choice (placement.h), so
    // its work is not counted.
    if (cg.batch_not.empty() && !rates.or_unit().unit_rates &&
        !provisional_pass() && rates.has_batch(g->eval)) {
      Group tg = *g;
      tg.preds = ks;
      tg.width = batch_width(g->eval);
      cg.work = group_work(tg);
      // A bit-sliced batch's claim row at the root: its forms over the bit
      // node's region (OpCounts::region), at the provisional tableau's.
      if (g->eval == BatchEval::kBitSliced && prov_)
        cg.work.region = uint64_t(g->word_degree) * prov_->bit_groups();
    }
    // The relation its bytes are counted on: the forms' monomials (a
    // merged group's parts side by side, their operands offset), whose
    // pads grow with the monomials.
    FieldRelation<F> rel;
    for (size_t k : g->merged ? ks : std::vector<size_t>{ks[0]}) {
      const auto &qk = *pplan_[k].form;
      for (const auto &m : qk.monos) {
        std::vector<unsigned> ops;
        for (unsigned j : m.ops) ops.push_back(rel.operands + j);
        rel.monomials.push_back({d_.field().one(), std::move(ops)});
      }
      rel.operands += unsigned(qk.atoms.size());
    }
    const size_t n = cg.n;
    cg.bytes_batch = [this, n, rel = std::move(rel)](unsigned w) {
      return batch_bytes(n, rel, w);
    };
    count_circuit();
    return cg;
  };
  auto assign = [&](size_t k, const PlacementChoice &ch, long group) {
    PredPlan &pp = pplan_[k];
    pp.where = ch.where;
    pp.why = ch.why;
    pp.costs = ch.costs();
    pp.group = group;
    if (ch.where == Placement::kQuadratic) pp.tri = *tris[k];
  };
  // Predicates with a triple and no batched form: triples or the circuit.
  for (size_t k : pending) {
    if (pplan_[k].form) continue;
    const CheckGroup cg = check_group({k}, nullptr, Placement::kAuto);
    assign(k, choose_placement(rates, cg, Placement::kAuto), -1);
  }
  // Each group of the rule: one target for all its predicates.
  for (Group &g : autos) {
    // The measurement hook may force the whole group ("D/group:NAME=T",
    // NAME its first predicate's): an admissible target only.
    Placement gp = forced("group:" + g.name, Placement::kAuto);
    const CheckGroup cg = check_group(g.preds, &g, gp);
    if ((gp == Placement::kQuadratic && !cg.triple_not.empty()) ||
        (gp == Placement::kBatch && !cg.batch_not.empty()) ||
        gp == Placement::kAffine)
      fail("group '" + g.name + "' forced to " + placement_name(gp) +
           ", which it does not admit");
    g.choice = choose_placement(rates, cg, gp);
    if (gp == Placement::kBatch && g.choice.width == 0)
      g.choice.width = batch_width(g.eval);
    g.width = g.choice.width;
    g.work = cg.work;
    const long gi = long(groups_.size());
    for (size_t k : g.preds) assign(k, g.choice, gi);
    groups_.push_back(g);
  }
  // Pinned predicates join their form's batch, or make one.
  for (Group &g : pins) {
    bool joined = false;
    for (Group &a : groups_) {
      if (a.choice.where != Placement::kBatch || a.merged) continue;
      if (key_of(a.preds[0]) != key_of(g.preds[0])) continue;
      for (size_t k : g.preds) {
        a.preds.push_back(k);
        a.n += instances(k);
        pplan_[k].group = long(&a - groups_.data());
      }
      std::sort(a.preds.begin(), a.preds.end());
      joined = true;
      break;
    }
    if (joined) continue;
    const CheckGroup cg = check_group(g.preds, &g, Placement::kBatch);
    g.choice = choose_placement(rates, cg, Placement::kBatch);
    g.width = g.choice.width != 0
                  ? g.choice.width
                  : batch_width(g.eval);
    g.work = cg.work;
    const long gi = long(groups_.size());
    for (size_t k : g.preds) {
      assign(k, g.choice, gi);
      pplan_[k].why = "pinned";
    }
    groups_.push_back(g);
  }
  // The merged batches.
  for (Group &g : merges) {
    const long gi = long(groups_.size());
    for (size_t k : g.preds) {
      assign(k, g.choice, gi);
      pplan_[k].why = "merged";
    }
    groups_.push_back(std::move(g));
  }
  // Forms are kept for the batches only.
  for (PredPlan &pp : pplan_)
    if (pp.where != Placement::kBatch) pp.form.reset();
}

template <class F, class RSF, class S>
void CompiledDomain<F, RSF, S>::build() {
  const NodeList &N = nodes();
  const int di = d_.index;
  std::optional<CompileRegion> ph;
  ph.emplace(compile_times_on() ? "checks" : "");
  check_bindings();
  // Relative packing needs a designated subfield; bits pack in
  // characteristic 2 under it (the packing tree's GF(2) node).
  const bool packing = d_.has_subfield && relative_packing<F>();
  const bool char2pack =
      F::kCharacteristicTwo && packing && !d_.no_bit_packing;

  // The profile's prime field against F's characteristic: a GF(2) pad
  // masks a Bit value only in characteristic 2 (t = b + b' leaks b
  // otherwise).
  if (F::kCharacteristicTwo && d_.prime != Space::kPrime)
    fail("domain " + d_.name + " has characteristic 2, so its prime field is "
         "GF(2): DomainProfile::prime must be kPrime");
  if (!F::kCharacteristicTwo && d_.prime == Space::kPrime)
    fail("domain " + d_.name + " has odd characteristic, so its prime field "
         "is not GF(2): DomainProfile::prime must be kSubfield (the subfield "
         "is the prime field) or kField (the field is prime)");
  // kField says every value of F lies in the prime field (interval
  // propagation gives each one [0, p - 1], range.h's prime_node), so F
  // must be its designated subfield, of degree 1 over the prime field.
  if (!F::kCharacteristicTwo && d_.prime == Space::kField &&
      (domain_subfield<F>::kCoordinates != 1 || field_degree<F>() != 1))
    fail("domain " + d_.name + " declares its field prime "
         "(DomainProfile::prime = kField), but the field has degree " +
         std::to_string(field_degree<F>()) + " over its prime field and " +
         std::to_string(domain_subfield<F>::kCoordinates) +
         " coordinates over its designated subfield");
  if (d_.prime == Space::kSubfield && !d_.has_subfield)
    fail("domain " + d_.name + " places its prime field in its subfield "
         "(DomainProfile::prime = kSubfield) but declares no subfield");

  // A realization record (the realized program's, a runtime file's when
  // loading): its decisions replace the placement rule, the counting
  // kernels, the chain choice and the tableau search below, and its circuit
  // is loaded in place of emitting and scheduling one. A record whose
  // decisions do not read back is not used (loaded() is false; a load
  // refuses the file).
  const ir::DomainRealization *rec = nullptr;
  std::optional<Decisions> dec;
  if (source_ != nullptr) {
    const ir::Program &P = *source_->program;
    if (source_->domain >= P.realizations.size()) {
      misfit_ = "the realized program has no realization of it";
    } else {
      rec = &P.realizations[source_->domain];
      dec = read_realization(P, rec->decisions);
      if (!dec && misfit_.empty()) misfit_ = "its realization does not read back";
    }
  }
  if (!dec) rec = nullptr;
  ph.reset();
  ph.emplace(compile_times_on() ? "placement" : "");
  place_predicates(dec ? &*dec : nullptr);
  ph.reset();
  ph.emplace(compile_times_on() ? "cells" : "");

  // Bit views that affine rows read: their bits are packed run inputs, as
  // a circuit's are.
  {
    std::set<size_t> affine_read;
    for (const auto &a : d_.affine_) {
      const Lin<F> &e = a.pred >= 0 && pplan_[a.pred].aff
                            ? pplan_[a.pred].aff->lin
                            : a.e;
      if (a.pred >= 0 && pplan_[a.pred].where != Placement::kAffine) continue;
      for (const auto &t : e.terms) affine_cells(t.node, affine_read);
    }
    for (size_t id : affine_read)
      if (N[id].kind == Kind::kBitView) views_read_.insert(id);
  }

  // Cells, and capability checks on types. SUB: unpacked subfield cells;
  // PACKED: bit-packed Bit cells; FULL: ambient cells. BIT_GROUP: the Bit
  // cells whose Boolean check the placement rule places (Bit cells, and
  // GF(2) pads, committed as full-field cells without relative packing;
  // relatively packed Bit cells in odd characteristic). CHECKED_BITS: those
  // whose check is a circuit constraint.
  std::vector<size_t> sub, packed, full, late_bits, checked_bits, bit_group;
  for (size_t id = 0; id < N.size(); ++id) {
    const Node &n = N[id];
    if (n.domain != di) continue;
    if (n.kind != Kind::kPad && n.type.base == Base::kSubfield &&
        !d_.has_subfield)
      fail("'" + n.name + "' has type Subfield but domain " + d_.name +
           " declares no source subfield");
    if (n.kind == Kind::kPad && d_.resolve(n.pad_space) == Space::kSubfield &&
        !d_.has_subfield)
      fail("subfield pad in domain " + d_.name +
           ", which declares no source subfield");
    // The no_bit_packing ablation has no GF(2) node, so a GF(2) pad (a late
    // Bit's) would need a Boolean check of its own, which it does not
    // implement.
    if (unpacked_bits() && n.kind == Kind::kPad &&
        d_.resolve(n.pad_space) == Space::kPrime)
      fail("GF(2) pad '" + n.name + "' in domain " + d_.name +
           " under the no_bit_packing ablation, which supports no late Bit");
    if (n.kind == Kind::kBitView) {
      const size_t w = n.deps.at(0);
      if (!char2pack)
        fail("bit view '" + n.name + "' in domain " + d_.name +
             ", which does not pack bits (characteristic 2 with relative "
             "packing)");
      if (N[w].domain != di || !plan_.cell(w) || N[w].kind == Kind::kPad ||
          N[w].kind == Kind::kPadCopy || N[w].type.base != Base::kSubfield)
        fail("bit view '" + n.name + "' reads '" + N[w].name +
             "', which is not a phase-0 Subfield variable of domain " +
             d_.name);
      continue;
    }
    // A link's uncommitted inputs (allocated below, among the public
    // inputs): no cell, and no Boolean check here (the binary domain
    // commits them as bits).
    if (d_.link_ && d_.link_->is_input(id)) continue;
    if (plan_.cell(id)) {
      // Subfield membership comes from relative packing and the domain's
      // subfield step, so a domain without them commits no Subfield cell,
      // unless its field is prime (DomainProfile::prime = kField): the
      // designated subfield is then the field itself, and every cell lies
      // in it (F_p256).
      if (!packing && subfield_cell(id) && d_.prime != Space::kField)
        fail("'" + n.name + "' is a Subfield cell of domain " + d_.name +
             ", whose field has no relative packing (ExtensionTraits), so "
             "nothing would check its subfield membership; declare it Field, "
             "or use a field that supports relative packing");
      if (!in_subfield_region(id)) {
        full.push_back(id);
        // Without relative packing a Bit cell's Boolean check is the triple
        // b * b = b or a circuit constraint.
        if (bit_cell(id)) bit_group.push_back(id);
      } else if (F::kCharacteristicTwo && degree_of(id) == 1) {
        // GF(2): bit packed (the tree's degree-1 node is the bit stage, with
        // squaring-chain masks).
        packed.push_back(id);
      } else {
        sub.push_back(id);
        // Under relative packing a subfield cell enters no quadratic row,
        // so a Bit's Boolean check is a circuit constraint or a field batch.
        if (boolean_checked(id)) bit_group.push_back(id);
      }
    } else if (plan_.late(id) && n.type.base == Base::kBit) {
      late_bits.push_back(id);
    }
  }

  // Quadratic triples act on committed phase-0 cells only (design section 1),
  // and, under relative packing, on ambient cells only.
  for (const auto &q : d_.quads_) {
    for (size_t id : {q.a, q.b, q.c}) {
      if (plan_.late(id))
        fail("late variable '" + N[id].name + "' (phase " +
             std::to_string(plan_.phase[id]) +
             ") in a quadratic triple; write the product as a circuit "
             "constraint");
      if (!plan_.cell(id) || N[id].domain != di)
        fail("quadratic triple operand '" + N[id].name +
             "' is not a committed phase-0 variable of domain " + d_.name);
      if (packing && in_subfield_region(id))
        fail("quadratic triple operand '" + N[id].name + "' is a " +
             type_name(N[id].type) + " cell, which domain " + d_.name +
             " packs relative to its source subfield; quadratic rows read "
             "Field cells only, so write the product as a circuit "
             "constraint, which reads packed cells through relative packing");
    }
  }

  // The packing tree: the degrees of the domain's subfield cells in
  // declaration order (a Bit cell's is 1: GF(2), bit packed, in
  // characteristic 2, and the prime field otherwise), and GF(2) when bits
  // are viewed or a bit batch reads them.
  ph.reset();
  ph.emplace(compile_times_on() ? "packing tree" : "");
  const size_t s0 = designated_degree<F>(), nK = field_degree<F>();
  std::vector<size_t> declared;
  {
    std::set<size_t> in_sub(sub.begin(), sub.end());
    std::set<size_t> in_packed(packed.begin(), packed.end());
    for (size_t id = 0; id < N.size(); ++id) {
      if (N[id].domain != di) continue;
      if (in_packed.count(id) || N[id].kind == Kind::kBitView)
        declared.push_back(1);
      if (in_sub.count(id)) declared.push_back(degree_of(id));
    }
    // A bit batch's claim is on bits: the tree has GF(2). The
    // no_bit_packing ablation has no GF(2) node, so it takes no bit batch.
    for (const auto &b : d_.batches_)
      if (b.ops && b.ops->bit_operands()) {
        if (unpacked_bits())
          fail("batch '" + b.name + "' of domain " + d_.name +
               " reads bits, which the no_bit_packing ablation does not "
               "pack");
        declared.push_back(1);
      }
    for (const auto &g : groups_)
      if (g.choice.where == Placement::kBatch &&
          g.eval == BatchEval::kBitSliced)
        declared.push_back(1);
  }
  if (dec) {
    chains_ = dec->chains;
    chain_costs_ = dec->chain_costs;
  } else if (packing) {
    chains_ = choose_chains(declared, sub, packed, full, chain_costs_);
  }
  tree_ = PackingTree::plan(nK, s0, F::kCharacteristicTwo,
                            packing ? declared : std::vector<size_t>{},
                            d_.p_.d_max, chains_,
                            &plan_.options.forced_chains);
  if (!tree_.error.empty())
    fail("domain " + d_.name + ": packing tree: " + tree_.error);
  const int bit_node = tree_.node_of(1);
  const bool bitpack =
      char2pack && bit_node >= 0 && tree_.squaring_chain(bit_node);
  // Bits per packed word: the degree of the bit node's parent.
  word_bits_ =
      bitpack ? tree_.nodes[size_t(tree_.nodes[size_t(bit_node)].parent)].degree
              : 0;
  if (bitpack && word_bits_ > 64)
    fail("domain " + d_.name + ": bits pack into words of " +
         std::to_string(word_bits_) + " bits; at most 64 are supported");
  const size_t W = word_bits_;

  for (const auto &c : d_.circuits_)
    if (c.pred < 0 || pplan_[c.pred].where == Placement::kCircuit) ++ncircuits_;

  // The Boolean checks of BIT_GROUP, one group of the placement rule
  // (placement.h): quadratic triples without relative packing, the circuit
  // (x - x x, in the input layer), or one field batch x^2 - x over their
  // coordinates in node order under relative packing in odd
  // characteristic. The circuit keeps them when it would otherwise be
  // empty.
  ph.reset();
  ph.emplace(compile_times_on() ? "boolean group" : "");
  if (!bit_group.empty()) {
    const F &f = d_.field();
    CheckGroup g;
    for (size_t id : bit_group) g.n += N[id].n;
    bit_group_n_ = g.n;
    g.circuit_terms = kBitCheckTerms * g.n;
    // In the circuit the checks join the input layer, which adds no layer
    // and so no counted bytes; a triple opens its three coordinates.
    // A hit reads the choice, so it needs none of its costs.
    g.bytes_triple = dec ? 0 : triple_coords() * double(g.n) * coord_bytes();
    std::vector<FieldBatchPart<F>> parts;
    if (!packing && d_.p_.product_free) g.triple_not = kProductFree;
    if (packing) {
      g.triple_not = "relatively packed subfield cells";
      FieldRelation<F> rel;
      rel.name = "boolean";
      rel.operands = 1;
      rel.monomials = {{f.one(), {0, 0}}, {f.negf(f.one()), {0}}};
      parts = {{rel, std::make_shared<const ColumnMap<F>>(
          f, "boolean", 1, g.n)}};
      g.batch_not = field_batch_error(f, parts, 4);
      const size_t n = g.n;
      g.bytes_batch = [this, n, rel](unsigned w) {
        return batch_bytes(n, rel, w);
      };
      if (!dec && d_.p_.rates.measured() && !provisional_pass() &&
          d_.p_.rates.has_batch(g.eval)) {
        // The batch's work (op_counts.h): its kernel over the counting
        // field (none without rates: the batch takes no part in the
        // choice).
        const CountingField<F> cf(f);
        FieldRelation<CountingField<F>> crel;
        crel.name = rel.name;
        crel.operands = rel.operands;
        for (const auto &m : rel.monomials)
          crel.monomials.push_back({m.coeff, m.ops});
        std::vector<FieldBatchPart<CountingField<F>>> cparts = {
            {crel, std::make_shared<const ColumnMap<CountingField<F>>>(
                       cf, "boolean", 1, g.n)}};
        g.work = batch_ops<F, Hash>(
            cf,
            std::make_shared<FieldOperands<CountingField<F>>>(
                cf, std::move(cparts), designated_degree<F>()),
            4);
      }
      for (size_t id : bit_group)
        if (degree_of(id) != degree_of(bit_group[0]))
          g.batch_not = "Bit cells in subfields of several degrees";
    } else {
      g.batch_not = "no relative packing";
    }
    // Only an admissible triple's cost reads the provisional tableau.
    if (!dec && g.triple_not.empty()) {
      g.triple_rows = triple_rows(g.n);
      g.triple_hash_blocks = triple_hash_blocks(g.n);
      g.block_enc = prov_ ? prov_->tableau().block_enc : 0;
    }
    const bool other = ncircuits_ > 0 || !late_bits.empty() ||
                       !d_.checked_derived_.empty();
    const Placement pin = forced("boolean", d_.bit_pin_);
    if (pin == Placement::kQuadratic && !g.triple_not.empty())
      fail("domain " + d_.name + ": Boolean checks pinned to quadratic "
           "triples, but its Bit cells are " + g.triple_not);
    if (pin == Placement::kBatch && !g.batch_not.empty())
      fail("domain " + d_.name + ": Boolean checks pinned to a field batch, "
           "but " + g.batch_not);
    if (dec) {
      // The choice's reasons from the realization; its target is the
      // program's Boolean checks'.
      bit_choice_ = dec->bit_choice;
      bool_work_ = dec->bool_work;
      auto it = dec->type_where.find(bit_group[0]);
      if (it == dec->type_where.end()) {
        if (misfit_.empty())
          misfit_ = "the Boolean check of '" + N[bit_group[0]].name +
                    "' is no predicate of the realized program";
      } else {
        bit_choice_.where = it->second;
      }
      for (size_t id : bit_group) {
        auto jt = dec->type_where.find(id);
        if ((jt == dec->type_where.end() || jt->second != bit_choice_.where) &&
            misfit_.empty())
          misfit_ = "the Boolean checks of the realized program are not one "
                    "group's";
      }
    } else {
      bit_choice_ = choose_placement(d_.p_.rates, g, pin);
      bool_work_ = g.work;
    }
    if (bit_choice_.where != Placement::kCircuit && !other &&
        bit_choice_.where != Placement::kQuadratic) {
      bit_choice_.where = Placement::kCircuit;
      bit_choice_.why = "the circuit would otherwise be empty";
    }
    for (size_t id : bit_group)
      type_checks_.push_back({id, bit_choice_.where});
    if (bit_choice_.where == Placement::kCircuit) {
      checked_bits = bit_group;
    } else if (bit_choice_.where == Placement::kQuadratic) {
      triple_bits_.insert(bit_group.begin(), bit_group.end());
    } else {
      // A Boolean check x^2 - x has degree 2.
      const unsigned w = kernel_width(bit_choice_.width, 2);
      bool_kernel_ = make_field_batch<Hash>(f, std::move(parts), w,
                                            degree_of(bit_group[0]),
                                            d_.p_.product_free);
      set_point_form(*bool_kernel_);
      bool_tables_ = bit_group;
      batch_bit_checks_ = g.n;
    }
  }
  // A domain with no circuit constraint (its predicates affine rows,
  // triples or batches) runs no GKR.
  gkr_ = ncircuits_ > 0 || !late_bits.empty() || !checked_bits.empty() ||
         !d_.checked_derived_.empty();

  ph.reset();
  ph.emplace(compile_times_on() ? "input allocation" : "");
  // Public slots and bit views read by circuits.
  std::set<std::pair<size_t, bool>> keys;
  for (const auto &c : d_.circuits_) {
    if (c.pred >= 0 && pplan_[c.pred].where != Placement::kCircuit) continue;
    for (size_t r : c.reads) need(r, keys);
  }
  for (size_t id : d_.checked_derived_) need(id, keys);
  // The link circuit reads its binary side's bits as the domain's circuit
  // inputs: a bit view among them gets its inputs.
  if (d_.link_tree_)
    for (size_t id : d_.link_tree_->x) need(id, keys);
  for (size_t id : late_bits) keys.insert({id, true});

  QuadCircuit<F> Q(d_.field());
  const typename D::Backend cbk(&Q);
  const CLogic lc(&cbk, d_.field());
  // With a record the circuit comes from it, and the
  // inputs-only pass builds none: the inputs are counted (their positions,
  // the public and subfield boundaries), and the circuit builder creates
  // none.
  const bool counting = rec != nullptr || inputs_only_;
  size_t counted_pub = 0, counted_sub = 0;
  size_t at = 1;
  for (const auto &k : keys) {
    const size_t n = N[k.first].n;
    slots_.push_back(Slot{k.first, k.second, at});
    at += n;
    if (counting) continue;
    Wires w(n);
    for (auto &x : w) x = lc.eltw_input();
    pub_wires_[k] = std::move(w);
  }
  // A link's uncommitted inputs, the last of the public inputs: the prover
  // fills them, the verifier's public binding leaves them out, and the
  // input row takes them through the link's message (tree_zk.h's
  // LinkStep).
  if (d_.link_) {
    if (!d_.p_.single_hand)
      fail("domain " + d_.name + ": a link in the exponent needs the "
           "single-hand sumcheck (DomainProfile::single_hand)");
    link_begin_ = at;
    for (size_t id : d_.link_->inputs) {
      link_cells_[id] = at;
      at += N[id].n;
      if (counting) continue;
      Wires w(N[id].n);
      for (auto &x : w) x = lc.eltw_input();
      cell_wires_[id] = std::move(w);
    }
    link_n_ = at - link_begin_;
    // The mask is read by the input row alone.
    for (const auto &[what, roots] : d_.constraint_reads())
      for (size_t r : roots)
        if (r == d_.link_->mask)
          fail("domain " + d_.name + ": '" + what + "' reads the link's "
               "mask '" + N[r].name + "'");
  }
  // On a link's binary side, no constraint of the domain reads the mask's
  // bits or the one-time-pad bits: the link's circuit alone does.
  if (d_.link_tree_) {
    if (!d_.p_.single_hand)
      fail("domain " + d_.name + ": a link in the exponent needs the "
           "single-hand sumcheck (DomainProfile::single_hand)");
    for (size_t id : {d_.link_tree_->mask, d_.link_tree_->otp})
      for (const auto &[what, roots] : d_.constraint_reads())
        for (size_t r : roots)
          if (r == id)
            fail("domain " + d_.name + ": '" + what + "' reads '" +
                 N[id].name + "', which only the link's circuit reads");
  }
  if (counting)
    counted_pub = at;
  else
    Q.private_input();
  auto alloc = [&](size_t id) {
    cells_[id] = at;
    at += N[id].n;
    if (counting) return;
    Wires w(N[id].n);
    for (auto &x : w) x = lc.eltw_input();
    cell_wires_[id] = std::move(w);
  };
  auto zero_input = [&]() -> size_t {
    push_positions(filler_, at++);
    return counting ? 0 : lc.eltw_input();
  };
  // N inputs without wires: a batch's pads.
  auto pad_inputs = [&](size_t n) {
    at += n;
    if (counting) return;
    for (size_t j = 0; j < n; ++j) (void)lc.eltw_input();
  };
  // The alignment inputs before the packed run, asserted zero below.
  Wires alignment;
  for (size_t id : sub) alloc(id);
  std::vector<std::pair<size_t, size_t>> aliases;
  std::vector<TreeInputs::Composed> composed;
  size_t run_begin = at;
  view_aliases_.clear();
  if (bitpack && (!packed.empty() || !views_read_.empty())) {
    while (at % W) alignment.push_back(zero_input());
    run_begin = at;
    // Bit views first, each word's D wires aligned onto the word: a word of
    // the bit node's parent (D = W) aliases one run group; a word of a node
    // above it is a composed view of D / W groups (ComposedBits).
    for (size_t id : views_read_) {
      const size_t words = N[id].deps.at(0);
      const size_t D = degree_of(words);
      if (!above_bits(D))
        fail("bit view '" + N[id].name + "' reads '" + N[words].name +
             "', of type " + type_name(N[words].type) + ", but domain " +
             d_.name + "'s packing tree has no path from GF(2) to GF(2^" +
             std::to_string(D) + ") below K");
      const auto &sel = d_.views_.at(id);
      view_at_[id] = at;
      Wires w(counting ? 0 : N[id].n);
      for (size_t k = 0; k < sel.size(); ++k) {
        view_aliases_.push_back({at + D * k, cells_.at(words) + sel[k], D});
        if (D == W)
          aliases.push_back({at + D * k, cells_.at(words) + sel[k]});
        else
          composed.push_back({at + D * k, cells_.at(words) + sel[k], D});
        if (counting) continue;
        for (size_t j = 0; j < D; ++j) w[D * k + j] = lc.eltw_input();
      }
      at += N[id].n;
      view_words_ += sel.size();
      if (!counting) view_wires_[id] = std::move(w);
    }
    for (size_t id : packed) {
      alloc(id);
      packed_bits_ += N[id].n;
    }
    while (at % W) {
      zero_input();
      ++packed_zero_bits_;
    }
    packed_bits_ += packed_zero_bits_;
  }
  const size_t run_end = at;
  run_begin_ = run_begin;
  run_end_ = run_end;
  if (counting)
    counted_sub = at;
  else
    Q.begin_full_field();
  for (size_t id : full) alloc(id);

  ph.reset();
  ph.emplace(compile_times_on() ? "batch kernels" : "");
  // Batched relations: tables are phase-0 Subfield variables of this domain;
  // each reduction's pads are committed ambient cells after every variable.
  for (const auto &b : d_.batches_) {
    if (!b.ops) fail("batched relation '" + b.name + "': " + b.missing);
    // Its operands were built at the declared width, which the ablation
    // cannot change.
    if (d_.p_.no_skip)
      fail("batched relation '" + b.name + "': a declared batch keeps its "
           "declared skip width " + std::to_string(b.width) + ", so "
           "DomainProfile::no_skip does not apply to it");
    {
      auto declared = std::make_shared<BatchKernel<F, Hash>>(
          d_.field(), b.ops, b.width, /*bit_phase=*/false, d_.p_.product_free);
      set_point_form(*declared);
      decl_kernels_.push_back(std::move(declared));
    }
    const BatchKernel<F, Hash> &kernel = *decl_kernels_.back();
    size_t words = 0;
    for (size_t id : b.tables) {
      const Node &n = N[id];
      if (n.domain != di || !plan_.cell(id) || n.kind == Kind::kPad ||
          n.kind == Kind::kPadCopy || n.type.base != Base::kSubfield)
        fail("batched relation '" + b.name + "' reads '" + n.name +
             "', which is not a phase-0 Subfield variable of domain " +
             d_.name);
      if (kernel.bit_operands() &&
          (bit_node < 0 || !above_bits(kernel.word_degree())))
        fail("batched relation '" + b.name + "' reads the bits of GF(2^" +
             std::to_string(kernel.word_degree()) + ") words, but domain " +
             d_.name + "'s packing tree has no path from GF(2) to them "
             "below K");
      if (degree_of(id) != kernel.word_degree())
        fail("batched relation '" + b.name + "' reads '" + n.name +
             "' of type " + type_name(n.type) + "; its realization reads "
             "words of degree " + std::to_string(kernel.word_degree()));
      words += n.n;
    }
    if (words != kernel.words())
      fail("batched relation '" + b.name + "': its tables hold " +
           std::to_string(words) + " words, its operand map reads " +
           std::to_string(kernel.words()));
    bplan_.push_back(BatchPlan{b.name, &kernel, at, 0, {}});
    btables_.push_back(b.tables);
    pad_inputs(kernel.pads());
  }
  // The predicates' batches, in group order, then the batched Boolean
  // checks. A batch's operand map is built from its predicates' views; its
  // tables are the cells (and the packed run) the views read, the Boolean
  // checks' the relatively packed Bit cells.
  // The donor (DomainSource::donor) when its layout is this one's: its
  // group kernels are taken for the groups that match.
  const CompiledDomain *donor = nullptr;
  if (source_ != nullptr && source_->donor != nullptr) {
    donor = dynamic_cast<const CompiledDomain *>(
        static_cast<const CompiledDomainBase<S> *>(source_->donor));
    if (donor != nullptr && (donor->cells_ != cells_ ||
                             donor->view_at_ != view_at_ ||
                             donor->groups_.size() != groups_.size()))
      donor = nullptr;
  }
  size_t donor_space = 0;
  for (Group &g : groups_) {
    if (g.choice.where != Placement::kBatch) {
      group_kernels_.push_back(nullptr);
      continue;
    }
    std::shared_ptr<BatchKernel<F, Hash>> kernel;
    const size_t gi = size_t(&g - groups_.data());
    if (donor != nullptr) {
      const Group &h = donor->groups_[gi];
      if (h.choice.where == Placement::kBatch && h.preds == g.preds &&
          h.merged == g.merged &&
          h.eval == g.eval && h.word_degree == g.word_degree &&
          h.width == g.width && h.n == g.n && h.degree == g.degree &&
          donor->group_kernels_.at(gi) && donor_space < donor->group_spaces_.size()) {
        kernel = donor->group_kernels_[gi];
        group_spaces_.push_back(donor->group_spaces_[donor_space]);
      }
    }
    if (donor != nullptr && donor->groups_[gi].choice.where == Placement::kBatch)
      ++donor_space;
    if (!kernel) kernel = group_kernel(g);
    std::vector<size_t> tables;
    for (const auto &s : group_spaces_.back())
      if (s.kind == BatchSpace::kTable) tables.push_back(s.node);
    bplan_.push_back(BatchPlan{g.name, kernel.get(), at, 0, {}, 0, g.work});
    btables_.push_back(std::move(tables));
    pad_inputs(kernel->pads());
    group_kernels_.push_back(std::move(kernel));
  }
  // The operand maps hold what the batches read; the batched forms (new
  // expression nodes per predicate, hundreds of MB in the post-quantum
  // mDL's hash domain) are not needed after them.
  for (PredPlan &pp : pplan_) pp.form.reset();
  if (bool_kernel_) {
    for (size_t id : bool_tables_)
      check(degree_of(id) == bool_kernel_->word_degree(),
            "batched Boolean checks: one word degree");
    bplan_.push_back(BatchPlan{d_.name + ".boolean", bool_kernel_.get(), at,
                               0, {}, 0, bool_work_});
    btables_.push_back(bool_tables_);
    pad_inputs(bool_kernel_->pads());
  }
  // The link's circuit on its binary side, and its sumcheck's pads: inputs
  // of the root that no gate reads, as the batches' pads are.
  if (d_.link_tree_) {
    link_circuit_ = build_link_circuit();
    link_circuit_->pad_input = at;
    pad_inputs(link_circuit_->pads);
  }

  // The tree's inputs: each of the NINPUTS circuit inputs' node, and the
  // packed run (its aliases and composed views are the caller's).
  auto tree_inputs = [&](size_t ninputs) {
    TreeInputs ti;
    std::vector<int> node(ninputs, -1);
    for (const auto &[id, first] : cells_) {
      const int nd = tree_.node_of(degree_of(id));
      for (size_t i = 0; i < N[id].n; ++i) node[first + i] = nd;
    }
    for (uint32_t i : filler_.entries())
      node[i] = tree_.node_of(i >= run_begin && i < run_end ? 1 : W);
    for (const auto &bp : bplan_)
      for (size_t j = 0; j < bp.kernel->pads(); ++j)
        node[bp.pad_input + j] = 0;
    if (link_circuit_)
      for (size_t j = 0; j < link_circuit_->pads; ++j)
        node[link_circuit_->pad_input + j] = 0;
    if (run_end > run_begin) {
      ti.run_begin = run_begin;
      ti.run_end = run_end;
      for (size_t i = run_begin; i < run_end; ++i) node[i] = bit_node;
    }
    ti.set_nodes(node);
    return ti;
  };
  // The inputs-only pass ends at the bit node's region of the tree's
  // layout, which the packed run fixes: the GKR pads and the row width,
  // which the circuit and the tableau fix, do not enter it.
  if (inputs_only_) {
    TreeInputs ti = tree_inputs(at);
    ti.set_aliases(aliases, W);
    ti.composed = composed;
    const TreeLayout<F> layout(d_.field(), tree_, ti, at, counted_pub,
                               /*gkr_pads=*/0, /*w=*/0, d_.p_.unpacked_s0);
    if (layout.bits >= 0)
      bit_groups_ = layout.region[size_t(layout.bits)].groups;
    return;
  }

  // The record's scheduled circuit is loaded when its input counts are the
  // ones counted above; the constraints below then add their bookkeeping
  // without emitting gates.
  ph.reset();
  ph.emplace(compile_times_on() ? "circuit load" : "");
  std::unique_ptr<Circuit<F>> loaded;
  if (rec && gkr_ && !rec->circuit.empty()) {
    loaded = compiler::circuit_of_record(d_.field(), rec->circuit,
                                         sched_packed_);
    if (loaded == nullptr) {
      misfit_ = "its circuit record is malformed";
    } else if (loaded->ninputs != at || loaded->npub_in != counted_pub ||
               loaded->subfield_boundary != counted_sub) {
      misfit_ = "its circuit's inputs (" + std::to_string(loaded->ninputs) +
                ", public " + std::to_string(loaded->npub_in) +
                ", subfield " + std::to_string(loaded->subfield_boundary) +
                ") are not the domain's (" + std::to_string(at) + ", " +
                std::to_string(counted_pub) + ", " +
                std::to_string(counted_sub) + ")";
      loaded.reset();
    }
  } else if (rec && gkr_) {
    misfit_ = "its record has no circuit";
  } else if (rec && !rec->circuit.empty()) {
    misfit_ = "its record has a circuit, but it runs no GKR";
  }
  loaded_ = rec && misfit_.empty() &&
            (gkr_ ? loaded != nullptr : rec->circuit.empty());
  // A record that does not fit leaves the domain unbuilt (no wires to emit
  // from); the system compiles every domain afresh (system.h).
  if (counting && !loaded_) return;
  const bool emit = loaded == nullptr;

  // Expressions (expr.h) emit through one emitter, so a node that several
  // constraints or views read is emitted once. An affine term's wires are
  // its node's view through its operators' circuit expansions; a staged
  // transform refuses its expansion (OpSpec::emit), so it is never dense.
  ph.reset();
  ph.emplace(compile_times_on() ? "emission" : "");
  ExprEmitter<F, CLogic> emitter(lc, [this, &lc](const Term<F> &t) {
    Wires w = view(lc, t.node);
    for (const auto &op : t.chain) {
      if (!circuit_expandable(*op))
        fail("an expression read by a circuit applies the structured "
             "operator '" + op->name + "', which has no circuit expansion; "
             "place it in affine rows");
      w = expand(lc, *op, w);
    }
    return w;
  });
  emitter_ = &emitter;
  // The walk of this emission, for the expression export.
  walk_.reset();
  if (emit) {
    walk_ = std::make_shared<EmitWalk<F>>();
    emitter.record_walk(walk_.get());
  }

  // Boolean checks the circuit carries: late bits, x (x - 1) = 0 on the
  // private view x = t - P, and the Bit cells whose check the placement rule
  // puts in the circuit (full-field Bit cells without relative packing,
  // relatively packed Bit cells in odd characteristic). A bit-packed Bit
  // cell has none.
  using CE = DomainPlan::CircuitEntry;
  for (size_t id : late_bits) {
    type_checks_.push_back({id, Placement::kCircuit});
    circuit_entries_.push_back({CE::kTypeCheck, id, ""});
    if (emit) bool_view_check(lc, id);
    ++late_bits_;
  }
  // Alignment only: each input is zero (fill_cells writes it so). Only the
  // GKR input row reads these inputs, so a domain without GKR checks none.
  if (gkr_ && !alignment.empty()) {
    circuit_entries_.push_back({CE::kAlignment, alignment.size(), ""});
    if (emit) walk_->begin_block();
  }
  if (gkr_ && emit) {
    std::vector<size_t> z;
    for (size_t x : alignment) z.push_back(lc.assert0(x));
    if (!alignment.empty())
      walk_->end_block(SIZE_MAX, std::move(z),
                       std::vector<size_t>(alignment.begin(), alignment.end()));
  }
  // A Bit cell is a circuit input, so its check x - x x = 0 is in the
  // input layer: x x and -x are two terms of layer 1, the assertion one
  // term of layer 2 (kBitCheckTerms).
  for (size_t id : checked_bits) {
    circuit_entries_.push_back({CE::kTypeCheck, id, ""});
    if (emit) bool_cell_check(lc, id);
    cell_bit_checks_ += N[id].n;
    if (!packing) bit_checks_[id] = true;
  }
  // derive(Bit{}): each coordinate of the view is 0 or 1.
  for (size_t id : d_.checked_derived_) {
    type_checks_.push_back({id, Placement::kCircuit});
    circuit_entries_.push_back({CE::kTypeCheck, id, ""});
    if (emit) bool_view_check(lc, id);
    derived_bit_checks_ += N[id].n;
  }
  for (const auto &c : d_.circuits_) {
    if (c.pred >= 0) {
      // A predicate placed in the circuit: its expression, emitted once.
      if (pplan_[c.pred].where != Placement::kCircuit) continue;
      circuit_entries_.push_back({CE::kPredicate, size_t(c.pred), ""});
      const auto &p = d_.preds_[size_t(c.pred)];
      if (!emit) continue;
      walk_->begin_block();
      std::vector<size_t> z =
          p.truth ? emitter.assert_true(p.e) : emitter.assert_zero(p.e);
      // The entry's root: the predicate's expression, and for an asserted
      // truth its step ones - root (the asserted value, wire 1 - w).
      size_t root = walk_->expr_id.at(p.e.get());
      if (p.truth) {
        const F &f = d_.field();
        std::vector<typename EmitWalk<F>::Wire> nw;
        for (const auto &b : walk_->nodes[root].W)
          nw.push_back({f.addf(f.one(), f.mulf(f.mone(), b.c0)),
                        f.mulf(f.mone(), b.c1), b.x});
        root = walk_->step(EmitWalk<F>::kTrueNot, root, SIZE_MAX, std::move(nw));
      }
      walk_->end_block(root, std::move(z));
      continue;
    }
    circuit_entries_.push_back({CE::kRealization, 0, c.name});
    if (!emit) continue;
    walk_->begin_block();
    // A realization's reads are views like any other (its family record
    // points at them), and its closure reports what it built.
    std::vector<Wires> w;
    for (size_t r : c.reads) {
      w.push_back(view(lc, r));
      walk_->blocks.back().reads.push_back(walk_->last_view(r));
    }
    FamilyLog &log = walk_->blocks.back().fam;
    if (c.record)
      c.record(lc, w, &log);
    else
      c.emit(lc, w);
    std::vector<size_t> z;
    if (log.z != SIZE_MAX) z.push_back(log.z);
    walk_->end_block(SIZE_MAX, std::move(z));
  }
  emitter_ = nullptr;
  // The provisional pass reads the circuit's shape only (its layers' input
  // wires, which fix the GKR pads, and its inputs): the scheduler's quads,
  // the id and the Boolean plan are not built.
  ph.reset();
  ph.emplace(compile_times_on() ? "mkcircuit" : "");
  const bool shape_only =
      provisional_pass() && !plan_.options.full_provisional;
  gkr_cert_.reset();
  if (gkr_ && !emit) {
    circ_ = std::move(loaded);
    // A fresh compile's domain built from its realized program shares the
    // certificate and the emission log its compiler recorded
    // (DomainSource::donor) for the same circuit.
    if (source_ != nullptr && source_->donor != nullptr) {
      const auto *dn = dynamic_cast<const CompiledDomain *>(
          static_cast<const CompiledDomainBase<S> *>(source_->donor));
      if (dn != nullptr && dn->gkr_cert_ != nullptr && dn->circ_ != nullptr &&
          std::equal(dn->circ_->id, dn->circ_->id + sizeof(dn->circ_->id),
                     circ_->id)) {
        gkr_cert_ = dn->gkr_cert_;
        walk_ = dn->walk_;
      }
    }
  } else if (gkr_ && shape_only) {
    circ_ = Q.mkcircuit_shape(/*nc=*/1);
  } else if (gkr_) {
    // The id once, below, after the input products it covers.
    circ_ = Q.mkcircuit_without_id(/*nc=*/1);
    sched_packed_ = circ_->packed_bits;
    // The certificate's DAG keeps every node the walk's wires, assertions
    // and family records name (emit_export.h's relational check reads
    // them).
    std::vector<size_t> named;
    if (walk_ != nullptr) {
      for (const auto &en : walk_->nodes) {
        for (const auto &b : en.W) named.push_back(b.x);
        for (const auto &b : en.aux) named.push_back(b.x);
      }
      for (const auto &b : walk_->blocks) {
        named.insert(named.end(), b.Z.begin(), b.Z.end());
        named.insert(named.end(), b.U.begin(), b.U.end());
        // A family record's wires.
        const FamilyLog &g = b.fam;
        named.insert(named.end(), g.dens.begin(), g.dens.end());
        for (const auto &x : g.inner) {
          named.push_back(x.num);
          named.push_back(x.den);
        }
        if (g.sum != SIZE_MAX) named.push_back(g.sum);
        named.insert(named.end(), g.chunks.begin(), g.chunks.end());
      }
    }
    gkr_cert_ = Q.take_certificate(named);
  } else {
    // No layers: the circuit only lays out the inputs.
    circ_ = std::make_unique<Circuit<F>>();
    circ_->nc = 1;
    circ_->ninputs = counting ? at : Q.ninput();
    circ_->npub_in = counting ? counted_pub : Q.npub_input_;
    circ_->subfield_boundary = counting ? counted_sub : Q.subfield_boundary_;
  }
  if (run_end > run_begin) circ_->packed_bits.push_back({run_begin, run_end});
  circ_->packed_input_aliases = std::move(aliases);
  circ_->extension_packing = packing && !d_.p_.unpacked_s0;

  ph.reset();
  ph.emplace(compile_times_on() ? "input products and id" : "");
  // Quadratic rows: Boolean cells (b * b = b) placed there, and user
  // triples.
  if (!packing) {
    for (const auto &[id, first] : cells_) {
      if (!triple_bits_.count(id)) continue;
      bit_checks_[id] = false;
      for (size_t i = 0; i < N[id].n; ++i) {
        circ_->input_products.push_back({first + i, first + i, first + i});
        ++bit_products_;
      }
    }
  }
  for (const auto &q : d_.quads_)
    for (size_t i = 0; i < N[q.a].n; ++i)
      circ_->input_products.push_back(
          {cells_.at(q.a) + i, cells_.at(q.b) + i, cells_.at(q.c) + i});
  // Predicates placed as quadratic triples.
  for (const auto &pp : pplan_) {
    if (pp.where != Placement::kQuadratic) continue;
    for (size_t i = 0; i < N[pp.tri.a].n; ++i)
      circ_->input_products.push_back({cells_.at(pp.tri.a) + i,
                                       cells_.at(pp.tri.b) + i,
                                       cells_.at(pp.tri.c) + i});
  }
  // Batch pads: products of terminal pads, squaring chains.
  for (const auto &bp : bplan_)
    for (const auto &q : bp.kernel->pad_quadratic())
      circ_->input_products.push_back(
          {bp.pad_input + q.x, bp.pad_input + q.y, bp.pad_input + q.z});
  if (!shape_only) {
    // A circuit from a realization record carries its id.
    if (!(gkr_ && !emit))
      ::proofs::circuit_id<F, Hash>(circ_->id, *circ_, d_.field());
    circ_->set_optimizations(d_.p_.optimizations);
  }

  TreeInputs ti = tree_inputs(circ_->ninputs);
  ti.set_aliases(circ_->packed_input_aliases, W);
  ti.composed = std::move(composed);

  ph.reset();
  ph.emplace(compile_times_on() ? "ligero choice" : "");
  // Ligero parameters, the tree's layout and the subfield step.
  {
    const size_t nw0 =
        (circ_->ninputs - circ_->npub_in) + gkr_pads();
    size_t opened = d_.p_.opened();
    LigeroMode mode = d_.p_.ligero_mode();
    if (d_.p_.target) {
      lig_ = dec && dec->lig ? *dec->lig : choose_tableau(ti);
      check_own_rounds(*lig_);
      opened = lig_->t;
      if (lig_->masking == LigeroMasking::kPolynomial) {
        // Rows of k logical positions and N leaves.
        block_enc_ = lig_->N + lig_->k;
        mode = LigeroMode{true, lig_->masking, lig_->reps, lig_->k, lig_->s};
        mode.poly_evaluation = lig_->evaluation;
        mode.grind_bits = lig_->grind_bits;
      } else {
        block_enc_ = lig_->N + 2 * lig_->k - 1;
        mode = LigeroMode{true, lig_->masking, lig_->reps};
      }
      mode.salt_bytes = d_.p_.leaf_salt_bytes;
    } else {
      block_enc_ = d_.p_.block_enc
                       ? d_.p_.block_enc(*circ_, nw0,
                                         ZkCommon<F>::num_quadratic(*circ_))
                       : 0;
    }
    ph.reset();
    ph.emplace(compile_times_on() ? "tree plan" : "");
    tree_opened_ = opened;
    tree_mode_ = mode;
    tplan_ = std::make_unique<TreePlan<F, Hash>>(
        d_.field(), *circ_, tree_, std::move(ti), d_.p_.rate, opened,
        block_enc_, mode, d_.p_.unpacked_s0, gkr_, front_end());
    // The row's positions have distinct evaluation points (LigeroParam::
    // points_ok), under either opening test.
    if (!tplan_->param->points_ok(d_.field()))
      fail("domain " + d_.name + ": a row of " +
           std::to_string(tplan_->param->block_enc) + " positions over a "
           "field with " + std::to_string(d_.field().max_rs_domain()) +
           " distinct evaluation points (" + tplan_->param->kPointsError + ")");
    // The polynomial tests' column round has its subfield term exactly
    // when the tableau has prefix rows (ligero_choice.h's
    // subfield_term_error).
    if (lig_ && lig_->masking == LigeroMasking::kPolynomial) {
      const std::string why =
          compiler::subfield_term_error(prefix_term(), tplan_->prefix_rows());
      if (!why.empty()) fail("domain " + d_.name + ": " + why);
    }
    // The evaluation test's numbers are functions of (N, k, s, t), the four
    // the parameters module states (ligero_choice.h's
    // eval_definition_error): every domain compiled under the test is held
    // to them here, by name.
    if (lig_ && tplan_->param->mode.evaluation()) {
      const auto &q = *tplan_->param;
      const std::string why = compiler::eval_definition_error(
          q.block_ext, q.block, q.mode.poly_s, q.nreq, q.block_enc, lig_->A,
          q.w, q.nk, q.evaluation_first_restricted(), q.r);
      if (!why.empty())
        fail("domain " + d_.name + ": the evaluation test's " + why);
      // The choice's own record of the rounds and of the first round's
      // kind, which a decision read from a realization record carries, is
      // the layout's (a fresh choice and a stored one are held alike: LIG_
      // is either).
      if (lig_->N != q.block_ext || lig_->k != q.block || lig_->s != q.mode.poly_s ||
          lig_->t != q.nreq || lig_->eval_rounds != q.nk ||
          lig_->eval_first_restricted != q.evaluation_first_restricted() ||
          lig_->grind_bits != q.mode.grind_bits)
        fail("domain " + d_.name + ": the evaluation test's choice (N, k, s, "
             "t, rounds, first round, grind) is not its layout's");
    }
    param_nw_ = tplan_->param->nw;
    param_w_ = tplan_->param->w;
    param_N_ = tplan_->param->block_ext;
    param_k_ = tplan_->param->block;
    param_nrow_ = tplan_->param->nrow;
    place_link();
    // The provisional pass ends at the tableau (provisional_tableau).
    if (provisional_pass()) return;
    subfield_ = PrefixSubfieldTest<F, Hash>(tplan_->prefix_rows(),
                                            tplan_->layout->prefix,
                                            tplan_->layout->nflat);
  }
  ph.reset();
  ph.emplace(compile_times_on() ? "batch coordinates and rows" : "");
  place_batches();

  // Affine rows, predicates placed there among them.
  for (const auto &a : d_.affine_) {
    if (a.pred >= 0) {
      const PredPlan &pp = pplan_[size_t(a.pred)];
      if (pp.where != Placement::kAffine) continue;
      const AffineForm<F> &af = *pp.aff;
      const size_t n = af.c.size();
      Rows r{a.name, total_rows_, n, {}};
      for (const auto &t : af.lin.terms) {
        if (t.out_n() != n) fail("predicate '" + a.name + "': term length");
        flatten(t, r.terms);
      }
      bool constant = false;
      for (const auto &c : af.c) constant |= c != d_.field().zero();
      if (constant)
        r.terms.push_back(Flat{d_.field().one(), {}, SIZE_MAX, Flat::kConst,
                               0, n, af.c});
      // Constants through operators of public values: instantiated with
      // the row's other operators (extra).
      for (const auto &k : af.kc)
        r.terms.push_back(Flat{k.scale, k.chain, SIZE_MAX, Flat::kConst, 0,
                               k.values.size(), k.values});
      total_rows_ += n;
      rows_.push_back(std::move(r));
      continue;
    }
    Rows r{a.name, total_rows_, a.e.n, {}};
    for (const auto &t : a.e.terms) {
      if (t.out_n() != a.e.n) fail("affine '" + a.name + "': term length");
      flatten(t, r.terms);
    }
    total_rows_ += a.e.n;
    rows_.push_back(std::move(r));
  }
  ph.reset();
  ph.emplace(compile_times_on() ? "route" : "");
  tplan_->route(extra_nodes());
  // Built from a realized program: every element of the domain is one of
  // the program's.
  if (source_ != nullptr && misfit_.empty()) check_claims(*source_->program);
  if (!misfit_.empty()) loaded_ = false;
}

// The link's challenges on its odd domain's GKR transcript (link.h). eta,
// nonzero: a label first, which closes the sumcheck's last challenge
// point, so that eta is a round of its own. The rescalings of the rescaled
// case, nonzero, from one point (the one mu's write opens); none in the
// exact case.
template <class F, class Hash>
typename F::Elt link_eta(BasicTranscript<Hash> &ts, const F &f) {
  static const char kLabel[] = "gordiehowe.link.eta";
  ts.write(reinterpret_cast<const uint8_t *>(kLabel), sizeof(kLabel) - 1);
  return nonzero_challenge(ts, f);
}
template <class F, class Hash>
std::vector<typename F::Elt> link_rescalings(BasicTranscript<Hash> &ts,
                                             const F &f,
                                             const link::Shape &sh) {
  std::vector<typename F::Elt> alpha(sh.rescalings());
  if (alpha.empty()) return alpha;
  ts.extend_point_budget_for(alpha.size(), f);
  for (auto &a : alpha) a = nonzero_challenge(ts, f);
  return alpha;
}
// The label that precedes the link circuit's sumcheck on the odd domain's
// GKR branch, after the link's last message.
template <class Hash>
void link_tree_label(BasicTranscript<Hash> &ts) {
  static const char kLabel[] = "gordiehowe.link.tree";
  ts.write(reinterpret_cast<const uint8_t *>(kLabel), sizeof(kLabel) - 1);
}

template <class F, class RSF, class S>
class DomainProver final : public DomainProverBase<S> {
 public:
  using Hash = typename S::Hash;
  using Transcript = BasicTranscript<Hash>;
  using BatchTamper = typename DomainProverBase<S>::BatchTamper;
  using Elt = typename F::Elt;
  explicit DomainProver(const CompiledDomain<F, RSF, S> &cd)
      : cd_(cd),
        scratch_(cd.scratch()),
        f_(cd.domain().field()),
        zk_(cd.circuit(), *cd.tree_plan().param, cd.tree_plan().packed_m(),
            cd.tree_plan().root_m()),
        p_(cd.tree_plan(), f_, *cd.domain().profile().rsf),
        W_(1, 0) {
    large_row(W_, cd.circuit().ninputs, Elt{});
    p_.scratch = &*scratch_;
    if (cd.tree_plan().fe.single_hand && cd.tree_plan().gkr)
      zk_.use_single_hand();
  }
  // The scratch's proofs: from the next one on, it keeps its buffers.
  ~DomainProver() override { ++scratch_->proofs; }
  void commit_compute(const ValueStore<S> &v, RandomEngine &rng) override {
    // The phase timers (util/prover_profile.h).
    {
      profiling::Scope sc(F::kCharacteristicTwo ? "bin.fill" : "odd.fill");
      cd_.fill_cells(W_, v);
      for (const auto &b : cd_.batches())
        b.kernel->fill_pads(&W_.v_[b.pad_input], rng);
      // The pads of the link circuit's sumcheck.
      if (const auto *lt = cd_.link_circuit())
        cd_.fill_link_pads(&W_.v_[lt->pad_input], rng);
    }
    p_.commit_compute(zk_, W_, rng);
  }
  void commit_write(Transcript &t) override { p_.commit_write(zk_, t); }
  void ldt(Transcript &t) override {
    if (cd_.list_radius()) p_.ldt_commit(zk_, t);
  }
  // The batches' masked skips and GKR, each on its branch of the nested
  // fork of T (transcript_fork.h), on POOL when given, and the join. On
  // the odd domain of a link the GKR branch goes on with the link's step
  // (link_prove), which ends with the link circuit's sumcheck in the
  // binary domain's field (LinkRun::tree).
  bool reduce(const ValueStore<S> &v, Transcript &t, bool require_satisfied,
              const BatchTamper &batch_tamper, const BatchTamper &batch_words,
              int swap_round, internal::TaskPool *pool) override {
    auto pub_scope = std::make_unique<profiling::Scope>(
        F::kCharacteristicTwo ? "bin.public" : "odd.public");
    cd_.fill_public(W_, v);
    pub_scope.reset();
    p_.require_satisfied = require_satisfied;
    if (const LinkSpec<F> *L = cd_.link()) {
      check(link_run_ != nullptr, "a domain with a link proves with its run");
      step_.begin = cd_.link_begin();
      step_.n = cd_.link_n();
      step_.mask_L =
          cd_.tree_plan().layout->input_L[cd_.link_mask_input()];
      step_.run = [this, L, &v](Transcript &ts, const std::vector<Elt> &ws) {
        return link_prove(*L, v, ts, ws);
      };
      p_.link_step = &step_;
    }
    const size_t nb = cd_.batches().size();
    const std::vector<std::unique_ptr<Transcript>> br =
        fork::split(t, cd_.domain_index(), cd_.field_name(), nb + 1);
    runs_.assign(nb, {});
    msgs_.assign(nb, {});
    rows_ = p_.new_rows();
    auto &rows = rows_;
    auto &runs = runs_;
    rows->rows.scratch = &*scratch_;
    bool gkr_ok = true;
    const auto branch = [&](size_t i) {
      std::string pname;
      if (profiling::enabled() || GkrTrace::on())
        pname = cd_.branch_profile_name(i);
      profiling::Session ses("gh.prove.branch", pname.c_str(), i, 0);
      // The branch's kernel calls (GH_GKR_TRACE, sumcheck/prover_layers.h).
      parallel::ChunkTrace ct;
      parallel::ChunkTrace *const prev_trace = parallel::trace;
      const auto t0 = std::chrono::steady_clock::now();
      if (GkrTrace::on()) parallel::trace = &ct;
      struct TraceEnd {
        std::function<void()> f;
        ~TraceEnd() { f(); }
      } trace_end{[&] {
        if (!GkrTrace::on()) return;
        parallel::trace = prev_trace;
        std::fprintf(stderr,
                     "BRANCH_TRACE %s us=%.3f thread=%u calls=%zu items=%zu "
                     "chunks=%zu split=%zu threads=%zu max_threads=%zu\n",
                     pname.c_str(),
                     std::chrono::duration<double, std::micro>(
                         std::chrono::steady_clock::now() - t0)
                         .count(),
                     parallel::thread_slot(), ct.calls, ct.items, ct.chunks,
                     ct.split, ct.threads, ct.max_threads);
      }};
      Transcript &bt = *br[i];
      if (i == nb) {
        gkr_ok = p_.prove_gkr(zk_, W_, bt, *rows);
        return;
      }
      const auto &b = cd_.batches()[i];
      // The batch's buffers, its own while the branch runs (prover_scratch.h).
      const auto lease = scratch_->batches.lease();
      BatchScratch<F> &bs = *lease;
      bs.keep = scratch_->keep();
      profiling::Scope sc(F::kCharacteristicTwo ? "bin.batch" : "odd.batch");
      TableWords<F> words = cd_.batch_words(b, v, W_.v_.data());
      // The tests' change to the words (DomainOptions::batch_words), on a
      // copy.
      std::vector<typename F::Elt> changed;
      if (batch_words) {
        typename S::Value a = S::template wrap<F>(words.vector());
        batch_words(i, a);
        changed = S::template get<F>(a);
        words = TableWords<F>::of(f_, changed);
      }
      typename BatchKernel<F, Hash>::Tamper tamper;
      tamper.swap_round = swap_round;
      if (batch_tamper)
        tamper.messages = [&batch_tamper, i](std::vector<typename F::Elt> &m) {
          typename S::Value a = S::template wrap<F>(m);
          batch_tamper(i, a);
          m = S::template get<F>(a);
        };
      runs[i] = b.kernel->reduce(bt, msgs_[i], b.pad_coord, &words,
                                 &W_.v_[b.pad_input], tamper,
                                 cd_.batch_publics(b, v), &bs);
      if (!scratch_->keep()) bs = BatchScratch<F>{};
    };
    internal::run_tasks(pool, nb + 1, branch, cd_.heaviest_branch());
    fork::join(t, br, cd_.domain_index());
    return gkr_ok && link_ok_;
  }
  // After the join (and, in a system with a link, after every domain's
  // reductions): the domain's rows, the packing stages and the opening on
  // T. On the binary domain of a link the link circuit's rows, which the
  // odd domain's step left (link_tree_prove), follow the domain's GKR rows.
  bool open(const ValueStore<S> &v, Transcript &t) override {
    check(rows_ != nullptr, "a domain opens after its reductions");
    if (cd_.link_circuit() != nullptr) {
      check(link_tree_done_, "the link circuit's sumcheck ran before the "
                             "binary domain's opening");
      auto &tr = rows_->rows;
      tr.add_sparse(link_a_, link_b_, 0);
      tr.rows.push_back(std::move(link_row_));
      tr.order.push_back({false, tr.rows.size() - 1});
    }
    auto prof = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.rows.extra" : "odd.rows.extra");
    const auto ex = cd_.extra(v, runs_);
    prof.reset();
    check(ex.n == cd_.extra_rows(), "a domain's rows after GKR");
    return p_.prove_rest(zk_, t, ex, *rows_);
  }
  void write(std::vector<uint8_t> &out,
             DomainProofBytes *parts) const override {
    const size_t before = out.size();
    auto put = [&](const Elt &x) {
      uint8_t b[F::kBytes];
      f_.to_bytes_field(b, x);
      out.insert(out.end(), b, b + F::kBytes);
    };
    for (const auto &m : msgs_)
      for (const auto &x : m) put(x);
    if (parts != nullptr) parts->batch = out.size() - before;
    // The link's messages on its odd domain: mu, then the masked quotient
    // bits.
    if (cd_.link() != nullptr) {
      const size_t at = out.size();
      out.insert(out.end(), link_mu_.begin(), link_mu_.end());
      out.insert(out.end(), link_advice_.begin(), link_advice_.end());
      if (parts != nullptr) parts->link = out.size() - at;
    }
    // The link circuit's sumcheck messages on its binary domain.
    if (cd_.link_circuit() != nullptr) {
      const size_t at = out.size();
      for (const auto &x : link_msgs_) put(x);
      if (parts != nullptr) parts->link_gkr = out.size() - at;
    }
    zk_.write(out, f_, parts != nullptr ? &parts->zk : nullptr);
  }
  void link(LinkRun<S> *run) override {
    link_run_ = run;
    if (cd_.link_circuit() == nullptr) return;
    run->tree = [this, run](Transcript &ts, const void *publics) {
      return link_tree_prove(
          ts, *static_cast<const std::vector<Elt> *>(publics),
          run->require_satisfied);
    };
  }

 private:
  // The link's step on the transcript TS after the sumcheck (tree_zk.h's
  // LinkStep; link.h), WS the uncommitted inputs' weights: eta; mu =
  // eta <w_s, s> + R; the rescalings (the rescaled case); the quotients
  // under the one-time pad; then the link circuit's public values and its
  // sumcheck in the binary domain (LinkSpec::publish). The shared bits, R
  // and the quotients are secret: selections, masked additions and a
  // restoring division, with no branch on them.
  std::pair<typename F::Elt, typename F::Elt> link_prove(
      const LinkSpec<F> &L, const ValueStore<S> &v, Transcript &ts,
      const std::vector<typename F::Elt> &ws) {
    profiling::Scope sc("odd.link");
    const link::Shape &sh = L.shape;
    const Elt eta = link_eta(ts, f_);
    Elt acc = f_.zero();
    std::vector<uint64_t> bits(sh.shared), mask(sh.mask_total());
    for (size_t i = 0; i < sh.shared; ++i) {
      bits[i] = ct::bit_of(f_, W_.v_[cd_.link_begin() + i]);
      f_.add(acc, ct::select(ct::mask(bits[i]), ws[i], f_.zero()));
    }
    const Elt R = W_.v_[cd_.link_mask_input()];
    Elt mu = f_.addf(f_.mulf(eta, acc), R);
    const auto rn = link::canonical(f_, R, sh.stride);
    for (size_t c = 0; c < sh.coords; ++c)
      for (size_t r = 0; r < sh.mask_bits; ++r)
        mask[c * sh.mask_bits + r] = (rn[c].limb(r / 64) >> (r % 64)) & 1;
    link_mu_.assign(F::kBytes, 0);
    f_.to_bytes_field(link_mu_.data(), mu);
    if (link_run_->tamper) {
      std::vector<uint8_t> none;
      link_run_->tamper(link_mu_, none);
      if (auto x = f_.of_bytes_field(link_mu_.data())) mu = *x;
      f_.to_bytes_field(link_mu_.data(), mu);
    }
    ts.write(mu, f_);
    const std::vector<Elt> alpha = link_rescalings(ts, f_, sh);
    std::vector<Elt> wt(ws.size());
    for (size_t i = 0; i < ws.size(); ++i) wt[i] = f_.mulf(eta, ws[i]);
    const auto k = link::quotients(f_, sh, L.p, alpha.data(), wt, mu, bits,
                                   mask);
    link_advice_ = link::mask_quotients(sh, k, L.pad_bits(v));
    if (link_run_->tamper) {
      std::vector<uint8_t> same = link_mu_;
      link_run_->tamper(same, link_advice_);
      link_advice_.resize(sh.advice_bytes(), 0);
    }
    ts.write(link_advice_.data(), link_advice_.size());
    link_tree_label(ts);
    // A message the reader refuses (a test's) publishes as zero bits.
    link_ok_ = L.publish(link_run_, &ts, alpha.data(), wt, mu,
                         link::canonical_advice(sh, link_advice_)
                             ? link_advice_
                             : std::vector<uint8_t>(sh.advice_bytes(), 0));
    return {eta, mu};
  }

  // The binary domain's step of a link (LinkRun::tree): the link circuit's
  // sumcheck on TS, the odd domain's GKR branch, with the public values
  // PUB. Its private inputs are the domain's committed bits and its pads
  // the domain's committed pads; its messages and rows stay here for write
  // and open. It may run beside the domain's own reductions: it reads W_'s
  // private inputs, which they do not write, and writes its own members.
  bool link_tree_prove(Transcript &ts, const std::vector<Elt> &pub,
                       bool require_satisfied) {
    profiling::Scope sc("bin.link.gkr");
    const auto &lt = *cd_.link_circuit();
    const Circuit<F> &c = *lt.c;
    check(pub.size() + 1 == c.npub_in, "the link circuit's public values");
    Dense<F> w2(1, c.ninputs);
    w2.v_[0] = f_.one();
    for (size_t i = 0; i < pub.size(); ++i) w2.v_[1 + i] = pub[i];
    for (size_t i = c.npub_in; i < c.ninputs; ++i)
      w2.v_[i] = W_.v_[lt.input[i]];
    ZkCommon<F>::initialize_sumcheck_fiat_shamir(ts, c, f_);
    Transcript tst = ts.clone();
    ProverLayers<F> layers(f_);
    layers.require_satisfied = require_satisfied;
    typename ProverLayers<F>::inputs in;
    auto out = layers.eval_circuit(&in, &c, w2, f_);
    link_tree_done_ = true;
    link_a_.clear();
    link_b_.clear();
    bool ok = out != nullptr;
    for (size_t i = 0; ok && require_satisfied && i < out->n1_; ++i)
      ok = out->v_[i] == f_.zero();
    if (!ok) {
      // The proof is refused; the rows keep their shape for open.
      link_msgs_.assign(SingleHand<F>::message_size(c), f_.zero());
      link_row_ = typename TreeRows<F>::Row{};
      link_b_.assign(c.nl, f_.zero());
      return false;
    }
    InputWeights<F> weights;
    SingleHand<F>::prove(c, *lt.ix, in, &W_.v_[lt.pad_input], link_msgs_,
                         weights, tst, f_, require_satisfied, &w2);
    link_row_ = second_gkr_rows(c, *lt.ix, lt.pad_L, lt.input_L, w2,
                                link_msgs_, &weights, ts, link_a_, link_b_,
                                f_);
    return true;
  }

  const CompiledDomain<F, RSF, S> &cd_;
  LinkRun<S> *link_run_ = nullptr;
  LinkStep<F, Hash> step_;
  std::vector<uint8_t> link_mu_, link_advice_;
  bool link_ok_ = true;
  // This proof's working buffers, returned to CD_'s pool with the prover.
  typename ScratchPool<DomainScratch<F>>::Lease scratch_;
  const F &f_;
  ZkProof<F, Hash> zk_;
  TreeProver<F, RSF, Hash> p_;
  Dense<F> W_;
  std::vector<std::vector<Elt>> msgs_;
  // The reductions' results, which the opening reads.
  std::vector<typename CompiledDomain<F, RSF, S>::BatchRows> runs_;
  std::unique_ptr<ProofRows<F>> rows_;
  // The link circuit's sumcheck on the binary domain: its messages, its
  // layer rows and its input row.
  std::vector<Elt> link_msgs_;
  std::vector<LigeroLinearConstraint<F>> link_a_;
  std::vector<Elt> link_b_;
  typename TreeRows<F>::Row link_row_;
  bool link_tree_done_ = false;
};

template <class F, class RSF, class S>
class DomainVerifier final : public DomainVerifierBase<S> {
 public:
  using Hash = typename S::Hash;
  using Transcript = BasicTranscript<Hash>;
  using Elt = typename F::Elt;
  explicit DomainVerifier(const CompiledDomain<F, RSF, S> &cd)
      : cd_(cd),
        f_(cd.domain().field()),
        zk_(cd.circuit(), *cd.tree_plan().param, cd.tree_plan().packed_m(),
            cd.tree_plan().root_m()),
        v_(cd.tree_plan(), *cd.domain().profile().rsf, f_) {
    if (cd.tree_plan().fe.single_hand && cd.tree_plan().gkr)
      zk_.use_single_hand();
  }
  bool read(ReadBuffer &rb, ColumnCoding coding) override {
    auto elt = [&](Elt &x) {
      if (!rb.have(F::kBytes)) return false;
      auto e = f_.of_bytes_field(rb.next(F::kBytes));
      if (!e) return false;
      x = *e;
      return true;
    };
    msgs_.assign(cd_.batches().size(), {});
    for (size_t i = 0; i < msgs_.size(); ++i) {
      msgs_[i].resize(cd_.batches()[i].kernel->message_elts());
      for (auto &x : msgs_[i])
        if (!elt(x)) return false;
    }
    // The link's messages: mu, a canonical element, then the masked
    // quotient bits, with no bit beyond them.
    if (const LinkSpec<F> *L = cd_.link()) {
      if (!elt(link_mu_)) return false;
      const size_t n = L->shape.advice_bytes();
      if (!rb.have(n)) return false;
      const uint8_t *a = rb.next(n);
      link_advice_.assign(a, a + n);
      if (!link::canonical_advice(L->shape, link_advice_)) return false;
    }
    // The link circuit's sumcheck messages.
    if (const auto *lt = cd_.link_circuit()) {
      link_msgs_.resize(SingleHand<F>::message_size(*lt->c));
      for (auto &x : link_msgs_)
        if (!elt(x)) return false;
    }
    return zk_.read(rb, f_, coding);
  }
  void link(LinkRun<S> *run) override {
    link_run_ = run;
    if (cd_.link_circuit() == nullptr) return;
    run->tree = [this](Transcript &ts, const void *publics) {
      return link_tree_verify(ts,
                              *static_cast<const std::vector<Elt> *>(publics));
    };
  }
  void recv(Transcript &t) override { v_.recv_commitment(zk_, t); }
  void ldt(Transcript &t) override {
    if (cd_.list_radius()) v_.recv_ldt(zk_, t, opening_trace());
  }
  void reduce(const ValueStore<S> &v, Transcript &t,
              internal::TaskPool *pool) override {
    // The reductions' arrays (the GKR replay's block, the batches') are
    // the verification's workspace's when it has one.
    parallel::WorkspaceScope ws(this->workspace_);
    auto pub_scope = std::make_unique<profiling::Scope>(
        F::kCharacteristicTwo ? "bin.v.public" : "odd.v.public");
    // The public inputs alone (positions below npub_in), the part of the
    // input row that GKR's input binding reads (tree_zk.h's gkr_rows).
    Dense<F> pub(1, 0);
    large_row(pub, cd_.circuit().npub_in, f_.zero());
    cd_.fill_public(pub, v);
    pub_scope.reset();
    if (const LinkSpec<F> *L = cd_.link()) {
      check(link_run_ != nullptr, "a domain with a link verifies with its run");
      step_.begin = cd_.link_begin();
      step_.n = cd_.link_n();
      step_.mask_L =
          cd_.tree_plan().layout->input_L[cd_.link_mask_input()];
      // The verifier's step (link.h): eta, the sent mu, the rescalings,
      // the sent quotient bits; then the link circuit's public values and
      // its sumcheck's replay in the binary domain.
      step_.run = [this, L](Transcript &ts, const std::vector<Elt> &ws) {
        profiling::Scope sc("odd.v.link");
        const Elt eta = link_eta(ts, f_);
        ts.write(link_mu_, f_);
        const std::vector<Elt> alpha = link_rescalings(ts, f_, L->shape);
        std::vector<Elt> wt(ws.size());
        for (size_t i = 0; i < ws.size(); ++i) wt[i] = f_.mulf(eta, ws[i]);
        ts.write(link_advice_.data(), link_advice_.size());
        link_tree_label(ts);
        L->publish(link_run_, &ts, alpha.data(), wt, link_mu_, link_advice_);
        return std::pair<Elt, Elt>(eta, link_mu_);
      };
      v_.link_step = &step_;
    }
    const size_t nb = cd_.batches().size();
    const std::vector<std::unique_ptr<Transcript>> br =
        fork::split(t, cd_.domain_index(), cd_.field_name(), nb + 1);
    runs_.assign(nb, {});
    rows_ = v_.new_rows();
    auto &rows = rows_;
    auto &runs = runs_;
    rows->rows.scratch = &scratch_;
    // The GKR preamble's zero run, when the caller asks for it and the
    // domain runs GKR.
    ZeroRunRecord *zeros = nullptr;
    if (this->trace_ != nullptr && this->trace_->options.gkr_zero_run &&
        cd_.tree_plan().gkr)
      zeros = &this->trace_->gkr_zero_run.emplace();
    IssuedRounds *rounds = gkr_rounds_trace();
    const auto branch = [&](size_t i) {
      std::string pname;
      if (profiling::enabled()) pname = cd_.branch_profile_name(i);
      profiling::Session ses("gh.verify.branch", pname.c_str(), i, 0);
      Transcript &bt = *br[i];
      if (i == nb) {
        v_.verify_gkr(zk_, pub, bt, *rows, zeros, rounds);
        return;
      }
      const auto &b = cd_.batches()[i];
      profiling::Scope sc(F::kCharacteristicTwo ? "bin.v.batch" : "odd.v.batch");
      runs[i] = b.kernel->reduce(bt, msgs_[i], b.pad_coord, nullptr, nullptr,
                                 {}, cd_.batch_publics(b, v));
    };
    internal::run_tasks(pool, nb + 1, branch, cd_.heaviest_branch());
    fork::join(t, br, cd_.domain_index());
  }
  bool open(const ValueStore<S> &v, Transcript &t) override {
    // The opening's arrays (the packing stages' and the root's
    // combinations, the Ligero test's rows and the Merkle check's layers)
    // are the verification's workspace's when it has one.
    parallel::WorkspaceScope ws(this->workspace_);
    const bool ok = open_rows(v, t);
    // Nothing reads the rows or the reductions' results after the verdict,
    // an accepting or a rejecting one: their arrays go back before another
    // domain's verification takes the workspace (CompiledDomain::
    // verify_workspace's lifetimes).
    rows_.reset();
    std::vector<typename CompiledDomain<F, RSF, S>::BatchRows>().swap(runs_);
    release(scratch_.combination);
    release(scratch_.region);
    return ok;
  }

 private:
  // The opening on T after the reductions: the domain's verdict.
  bool open_rows(const ValueStore<S> &v, Transcript &t) {
    check(rows_ != nullptr, "a domain opens after its reductions");
    if (cd_.link_circuit() != nullptr) {
      // A verification whose odd domain ran no link step has no rows of
      // the link's circuit.
      if (!link_tree_done_) return false;
      auto &tr = rows_->rows;
      tr.add_sparse(link_a_, link_b_, 0);
      tr.rows.push_back(std::move(link_row_));
      tr.order.push_back({false, tr.rows.size() - 1});
    }
    auto prof = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.v.rows.extra" : "odd.v.rows.extra");
    const auto ex = cd_.extra(v, runs_);
    prof.reset();
    check(ex.n == cd_.extra_rows(), "a domain's rows after GKR");
    const bool opened = v_.verify_rest(zk_, t, ex, *rows_, opening_trace());
    // The subfield step reads the prefix rows of the same openings.
    profiling::Scope sc(F::kCharacteristicTwo ? "bin.v.subfield" : "odd.v.subfield");
    return opened && cd_.subfield_test().verify(*cd_.tree_plan().param,
                                                zk_.com_proof, f_);
  }
  // The caller's record of the Ligero opening (verifier_trace.h), or none.
  LigeroTrace<Hash> *opening_trace() const {
    return this->trace_ != nullptr ? &this->trace_->opening : nullptr;
  }
  // The single-hand GKR rounds' segment when the caller traces them
  // (DomainTrace::Options::gkr_rounds) and the domain runs single-hand
  // GKR, or none. Under kCapture a fresh record; under kDefer the caller's
  // points and outgoing state (IssuedRounds::deferred), and an empty one
  // (which no replay accepts) when it set none.
  IssuedRounds *gkr_rounds_trace() const {
    auto *t = this->trace_;
    if (t == nullptr || t->options.gkr_rounds == SegmentCheck::kAbsorb ||
        !cd_.tree_plan().gkr || !cd_.tree_plan().fe.single_hand)
      return nullptr;
    if (t->options.gkr_rounds == SegmentCheck::kCapture)
      return &t->gkr_rounds.emplace();
    if (!t->gkr_rounds.has_value()) t->gkr_rounds.emplace();
    t->gkr_rounds = t->gkr_rounds->deferred();
    return &*t->gkr_rounds;
  }
  // The binary domain's step of a link (LinkRun::tree): the replay of the
  // link circuit's sumcheck on TS with the public values PUB, on the
  // proof's messages; its rows stay here for open.
  bool link_tree_verify(Transcript &ts, const std::vector<Elt> &pub) {
    profiling::Scope sc("bin.v.link.gkr");
    const auto &lt = *cd_.link_circuit();
    const Circuit<F> &c = *lt.c;
    check(pub.size() + 1 == c.npub_in, "the link circuit's public values");
    Dense<F> w2(1, c.ninputs);
    for (auto &x : w2.v_) x = f_.zero();
    w2.v_[0] = f_.one();
    for (size_t i = 0; i < pub.size(); ++i) w2.v_[1 + i] = pub[i];
    ZkCommon<F>::initialize_sumcheck_fiat_shamir(ts, c, f_);
    link_a_.clear();
    link_b_.clear();
    link_row_ = second_gkr_rows(
        c, *lt.ix, lt.pad_L, lt.input_L, w2, link_msgs_,
        static_cast<InputWeights<F> *>(nullptr), ts,
        link_a_, link_b_, f_);
    link_tree_done_ = true;
    return true;
  }

  const CompiledDomain<F, RSF, S> &cd_;
  // The verification's working buffers (prover_scratch.h): the rows' term
  // lists and combination buffers. Before the rows, which return their
  // term lists to it when they go. Its own, never the domain's pooled
  // scratch (CompiledDomain::scratch): in its first use it gives each
  // buffer back once used, and it ends with the verification, so no
  // buffer of the verification's workspace (system.h) outlives the lease.
  DomainScratch<F> scratch_;
  const F &f_;
  ZkProof<F, Hash> zk_;
  TreeVerifier<F, RSF, Hash> v_;
  std::vector<std::vector<typename F::Elt>> msgs_;
  LinkRun<S> *link_run_ = nullptr;
  LinkStep<F, Hash> step_;
  Elt link_mu_{};
  std::vector<uint8_t> link_advice_;
  // The reductions' results, which the opening reads.
  std::vector<typename CompiledDomain<F, RSF, S>::BatchRows> runs_;
  std::unique_ptr<ProofRows<F>> rows_;
  // The link circuit's sumcheck on the binary domain: the proof's
  // messages, its layer rows and its input row.
  std::vector<Elt> link_msgs_;
  std::vector<LigeroLinearConstraint<F>> link_a_;
  std::vector<Elt> link_b_;
  typename TreeRows<F>::Row link_row_;
  bool link_tree_done_ = false;
};

template <class F, class RSF, class S>
std::unique_ptr<DomainProverBase<S>> CompiledDomain<F, RSF, S>::prover()
    const {
  return std::make_unique<DomainProver<F, RSF, S>>(*this);
}
template <class F, class RSF, class S>
std::unique_ptr<DomainVerifierBase<S>>
CompiledDomain<F, RSF, S>::verifier() const {
  return std::make_unique<DomainVerifier<F, RSF, S>>(*this);
}
}  // namespace proofs::gordiehowe::compiler

namespace proofs::gordiehowe {
template <class F, class RSF, class S>
std::unique_ptr<CompiledDomainBase<S>> DomainImpl<F, RSF, S>::compile(
    const CompilePlan &plan, const DomainSource *source) const {
  // With measured rates, a provisional pass first: every group at its
  // default target, whose tableau the placement costs count rows against.
  // The inputs-only pass gives the bit node's groups; the full pass, which
  // emits the circuit, runs when an admissible triple's cost first reads
  // its tableau. A test that records the tableau, or asks for it up front
  // (CompileOptions::eager_provisional), reads it whole.
  using CD = compiler::CompiledDomain<F, RSF, S>;
  using Tableau = typename CD::ProvisionalTableau;
  // A domain built from a realized program reads its decisions, which no
  // cost enters, so it runs no provisional pass.
  std::optional<typename CD::Provisional> prov;
  if (source == nullptr && p_.rates.measured() && !compiler::provisional_pass()) {
    auto full = [this, &plan]() -> Tableau {
      const compiler::ProvisionalPass pass;
      GH_COMPILE_REGION("provisional");
      return CD(*this, plan, nullptr).provisional_tableau();
    };
    if (plan.options.eager_provisional) {
      prov.emplace(full());
    } else {
      const compiler::ProvisionalPass pass;
      GH_COMPILE_REGION("provisional inputs");
      prov.emplace(CD(*this, plan, typename CD::InputsOnly{}).bit_groups(),
                   full);
    }
  }
  std::unique_ptr<CD> cd;
  {
    GH_COMPILE_REGION("final");
    cd = std::make_unique<CD>(*this, plan, source, prov ? &*prov : nullptr);
  }
  if (auto *r = plan.options.provisional_record; r && prov) {
    const Tableau &t = prov->tableau();
    (*r)[this->name] = {t.w, t.block_enc, t.nq, t.nrow, prov->bit_groups()};
  }
  return cd;
}

template <class F, class RSF, class S>
std::unique_ptr<CompiledDomainBase<S>> DomainImpl<F, RSF, S>::load(
    const CompilePlan &plan, const compiler::RuntimeFile &rt,
    const std::string &prefix, compiler::RuntimeRole role) const {
  using CD = compiler::CompiledDomain<F, RSF, S>;
  GH_COMPILE_REGION("domain state");
  return std::make_unique<CD>(*this, plan, typename CD::FromState{}, rt,
                              prefix, role);
}

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_COMPILED_DOMAIN_H_
