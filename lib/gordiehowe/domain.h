// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: one field domain.
//
// A domain is the unit of commitment: one field, its values and its
// predicates. Domain<F> is typed by its field alone; DomainImpl<F, RSF, S>
// is the system's implementation of it, with the profile's Reed-Solomon
// factory and Ligero parameters, which the domain's compiler
// (compiler/compiled_domain.h) turns into one Circuit<Field> proved by the
// existing ZkProver. CompilePlan, DomainPlan and the compiled domain's,
// prover's and verifier's interfaces are what the system's runtime reads.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_DOMAIN_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_DOMAIN_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "arrays/dense.h"
#include "circuits/compiler/compiler.h"
#include "circuits/logic/compiler_backend.h"
#include "circuits/logic/logic.h"
#include "gordiehowe/bit_eval.h"
#include "gordiehowe/compiler/batch.h"
#include "gordiehowe/compiler/compile_options.h"
#include "gordiehowe/compiler/ligero_choice.h"
#include "gordiehowe/compiler/placement.h"
#include "gordiehowe/compiler/placement_rates.h"
#include "gordiehowe/compiler/index_map.h"
#include "gordiehowe/compiler/recipes.h"
#include "gordiehowe/compiler/realized_program.h"
#include "gordiehowe/core.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/linear.h"
#include "gordiehowe/link.h"
#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/proof_layout.h"
#include "gordiehowe/system_core.h"
#include "gordiehowe/v2_record.h"
#include "gordiehowe/verifier_trace.h"
#include "gordiehowe/word_pack.h"
#include "sumcheck/circuit.h"
#include "sumcheck/circuit_id.h"
#include "util/optimization_options.h"
#include "util/parallel.h"
#include "zk/zk_common.h"
#include "zk/zk_proof.h"
#include "zk/zk_prover.h"
#include "zk/zk_verifier.h"

namespace proofs::gordiehowe {

// What compile() hands each domain: the graph after pad allocation, the
// inferred phases, and each late variable's pad.
struct CompilePlan {
  const NodeList *nodes = nullptr;
  // The compile's options (compile_options.h).
  CompileOptions options;
  std::vector<size_t> phase;
  std::vector<long> pad_of;  // late advice -> its pad; -1 otherwise
  // Each bounded challenge's charge with its phase and field: the phases'
  // terms the fallback reads (compiled_domain.h's choose_tableau). EXACT is
  // PlanRecords::Charge's exact numerator, else its degree: EXACT over the
  // field's order never exceeds the Lean's error of the challenge.
  // EXCLUDED is the size of the set the challenge avoids (0 for a uniform
  // challenge): its event has probability at most EXACT / (|K| - EXCLUDED).
  struct PhaseCharge {
    std::string label;
    size_t phase = 0, field = 0;
    const void *fobj = nullptr;
    Bound exact = 0;
    Bound excluded = 0;
  };
  std::vector<PhaseCharge> charges;
  // The round target's grinds (PlanRecords::phase_grinds,
  // compiler/round_target.h): phase -> its point's grind bits w (1 to
  // kMaxGrindBits). A phase not listed has no grind. The
  // prover writes a nonce of grind_nonce_bytes(w, digest) bytes before the
  // phase's challenge point (random/transcript.h's grind) and every
  // field's error at the phase is its challenges' sum times 2^-w
  // (compiled_domain.h's own_rounds).
  std::map<size_t, unsigned> phase_grind;
  // Each MAC's key form (PlanRecords::mac_keys).
  std::vector<PlanRecords::MacKeys> mac_keys;
  // Phase-0 advice whose storage is an affine view of later cells
  // (Lowering::bind_view): no cell of its own.
  std::set<size_t> bound;
  // Bit views and derived values whose values no party reads: no generator
  // depends on them and no circuit or affine row reads a bit view's bits (a
  // batch reads the words they view) or a derived value's elements (a
  // circuit reads its definition). The prover does not compute them.
  std::set<size_t> unread;
  // UNREAD as a flag per node (mark_unread), for the prover's loop.
  std::vector<uint8_t> unread_flag;
  void mark_unread(size_t id) {
    unread.insert(id);
    if (id >= unread_flag.size()) unread_flag.resize(id + 1, 0);
    unread_flag[id] = 1;
  }
  bool is_unread(size_t id) const {
    return id < unread_flag.size() && unread_flag[id] != 0;
  }
  bool late(size_t id) const {
    return (*nodes)[id].kind == Kind::kAdvice && phase[id] >= 1;
  }
  // A committed phase-0 cell: a private input, unbound phase-0 advice, a
  // pad, or a pad copy. The zero pad of an integer message
  // (Node::msg_range) is no cell: its message is the value itself, read
  // as a public message, and no constraint reads the pad.
  bool cell(size_t id) const {
    const Kind k = (*nodes)[id].kind;
    return (k == Kind::kPad && (*nodes)[id].msg_range == 0) ||
           k == Kind::kPadCopy ||
           ((k == Kind::kAdvice || k == Kind::kPrivateInput) &&
            phase[id] == 0 && !bound.count(id));
  }
};

// A value's definition (one per value, set once by Domain::set_def): an
// affine combination (derive, bit_from_unchecked over a Lin), a wiring of
// coordinates of other values ((value, coordinate), kZeroCoordinate for a
// zero; wire), or an expression (bit_from_unchecked over an expression, a
// public expression). A wiring's affine form is computed from it
// (Domain::as_lin), never stored.
template <class F>
struct Affine {
  Lin<F> lin;
};
struct Wiring {
  ViewSource srcs;
};
template <class F>
struct ExprDef {
  ExprPtr<F> e;
};
template <class F>
using ValueDef = std::variant<Affine<F>, Wiring, ExprDef<F>>;

namespace compiler {
template <class S>
class ConstraintSystemBuilder;
// The range lowering of one domain (compiler/range.h).
template <class F, class S>
void lower_ranges(Domain<F> &d, compiler::ConstraintSystemBuilder<S> &b);
// A domain's compiler (compiler/compiled_domain.h).
template <class F, class RSF, class S>
class CompiledDomain;
// The row reductions' test seams (compiler/tree_zk.h).
struct TreeTestHooks;
class Lowering;
}  // namespace compiler

namespace internal {
class TaskPool;  // threads.h
}  // namespace internal

// A domain's verification's arrays in the verification's workspace
// (util/parallel.h's Workspace), in bytes, by lifetime:
//   KEPT     from its reductions to the end of its opening;
//   PHASE    the most that its reductions or its opening hold besides;
//   SERIAL   with one thread, what the opening's affine rows hold besides
//            (one transpose run over every row);
//   ROWS     under a runner, what each row of them holds besides while a
//            chunk runs it (a transpose run of its own), the largest
//            parallel::kChunks rows, largest first.
// The system's workspace holds every domain's at once under a pool, and
// one domain at a time with one thread (system.h).
struct VerifyWorkspace {
  size_t kept = 0, phase = 0, serial = 0;
  std::vector<size_t> rows;
};

// S is the system's field set (FieldSet); S::Hash is the protocol hash of
// every domain of the system (DomainProfile).
template <class S>
struct LinkRun;
template <class S>
class DomainProverBase {
 public:
  using Transcript = BasicTranscript<typename S::Hash>;
  virtual ~DomainProverBase() = default;
  // The commitment in two parts: COMMIT_COMPUTE fills, encodes and hashes
  // the witness (RNG also draws the batched relations' reduction pads) and
  // touches no transcript, so the domains' computations may run
  // concurrently; COMMIT_WRITE then absorbs the commitment into T.
  virtual void commit_compute(const ValueStore<S> &v, RandomEngine &rng) = 0;
  virtual void commit_write(Transcript &t) = 0;
  void commit(const ValueStore<S> &v, Transcript &t, RandomEngine &rng) {
    commit_compute(v, rng);
    commit_write(t);
  }
  // The low-degree round of list-radius Ligero (DomainProfile::list_radius),
  // after every domain's commitment; nothing otherwise.
  virtual void ldt(Transcript &t) = 0;
  // BATCH_TAMPER (tests only) changes batch B's zerocheck messages before
  // they are absorbed; MESSAGES holds the domain field's alternative.
  // BATCH_WORDS (tests only) changes the table words batch B's reduction
  // reads, and not the committed words. SWAP_ROUND >= 0 (tests only) masks
  // every bit phase's round SWAP_ROUND with its pads swapped
  // (BatchKernel::Tamper).
  using BatchTamper =
      std::function<void(size_t b, typename S::Value &messages)>;
  // The proof after the commitment, in two halves. REDUCE: the reductions
  // (the batches' zerochecks and GKR) on the branches of the nested fork of
  // T (transcript_fork.h), on POOL when given, and their join into T. OPEN:
  // the domain's rows, the packing stages and the opening, on T. A system
  // without a link runs both on the domain's branch (prove); a system with
  // one runs every domain's REDUCE, joins the domains' branches, and runs
  // each OPEN on a branch of a second fork (system.h).
  virtual bool reduce(const ValueStore<S> &v, Transcript &t,
                      bool require_satisfied, const BatchTamper &batch_tamper,
                      const BatchTamper &batch_words, int swap_round,
                      internal::TaskPool *pool = nullptr) = 0;
  virtual bool open(const ValueStore<S> &v, Transcript &t) = 0;
  bool prove(const ValueStore<S> &v, Transcript &t, bool require_satisfied,
             const BatchTamper &batch_tamper, const BatchTamper &batch_words,
             int swap_round, internal::TaskPool *pool = nullptr) {
    return reduce(v, t, require_satisfied, batch_tamper, batch_words,
                  swap_round, pool) &&
           open(v, t);
  }
  // Appends the domain's section of the proof to OUT; PARTS, when set,
  // receives its bytes by component (proof_bytes.h), but for the name.
  virtual void write(std::vector<uint8_t> &out,
                     DomainProofBytes *parts) const = 0;
  // The proof's link (LinkRun), given before the reductions to the domains
  // of a system with one.
  virtual void link(LinkRun<S> *) {}
};

template <class S>
class DomainVerifierBase {
 public:
  using Transcript = BasicTranscript<typename S::Hash>;
  virtual ~DomainVerifierBase() = default;
  // Reads the domain's section of the proof, the opened columns' runs as
  // CODING takes them (zk/zk_proof.h).
  virtual bool read(ReadBuffer &rb, ColumnCoding coding) = 0;
  virtual void recv(Transcript &t) = 0;
  // As DomainProverBase::ldt.
  virtual void ldt(Transcript &t) = 0;
  // The two halves of the verification, as DomainProverBase's: REDUCE
  // replays the reductions on the nested fork of T and joins them; OPEN
  // checks the opening on T and returns the domain's verdict.
  virtual void reduce(const ValueStore<S> &v, Transcript &t,
                      internal::TaskPool *pool = nullptr) = 0;
  virtual bool open(const ValueStore<S> &v, Transcript &t) = 0;
  bool verify(const ValueStore<S> &v, Transcript &t,
              internal::TaskPool *pool = nullptr) {
    reduce(v, t, pool);
    return open(v, t);
  }
  // As DomainProverBase::link.
  virtual void link(LinkRun<S> *) {}
  // The records the caller asks of this verification (verifier_trace.h),
  // or none: given before recv, filled until open returns.
  void trace(DomainTrace<typename S::Hash> *t) { trace_ = t; }
  // The verification's workspace (util/parallel.h; system.h): REDUCE and
  // OPEN take their large arrays from it, or each its own without one.
  void workspace(parallel::Workspace *w) { workspace_ = w; }

 protected:
  DomainTrace<typename S::Hash> *trace_ = nullptr;
  parallel::Workspace *workspace_ = nullptr;
};

// The realized program a domain is built from (compiler/realized_program.h)
// and the domain's index in it.
struct DomainSource {
  const ir::Program *program = nullptr;
  size_t domain = 0;
  // On a fresh compile, the domain's compiler that built the program (a
  // CompiledDomainBase of the system's field set): its batch kernels, built
  // from the same decisions and layout, are taken in place of building them
  // again when they match. A load has none.
  const void *donor = nullptr;
};

// A compiled domain as plain data, for the plan export (plan_export.h).
struct DomainPlan {
  // The Ligero tableau as LigeroParam laid it out: the rate, block_enc,
  // the code length N = block_ext and dimension k = block, the opened
  // columns t (nreq), the blinding width r, the rows, and the mode.
  size_t rate = 0, block_enc = 0, N = 0, k = 0, t = 0, r = 0, nrow = 0;
  // The stream bytes the verifier grants Ligero's constraint point
  // (ligero_transcript.h's constraint_grant) at the linear rows the plan
  // fixes (the stream point ligero.alphal's rows but beta's).
  size_t constraint_grant = 0;
  bool list_radius = false, split = false;
  // The low-degree test's repetitions (LigeroMode::ldt_reps).
  size_t ldt_reps = 1;
  // Under a Ligero target (DomainProfile::target): the bits s of the target
  // the tableau was planned at (the profile's, or, TARGET_FALLBACK, when
  // one of the domain's own rounds besides Ligero's exceeds it, the largest
  // of them, TARGET_NUM/|K|, 0 otherwise), the agreement threshold A, the
  // line certificate's exceptional count, and the -log2 of the commit, test
  // and column rounds (ligero_choice.h); 0 under explicit parameters.
  double target = 0;
  bool target_fallback = false;
  uint64_t target_num = 0;
  size_t agreement = 0;
  uint64_t exceptions = 0;
  double commit_bits = 0, test_bits = 0, column_bits = 0;
  // The polynomial opening test (DomainProfile::polynomial_test): N is then
  // block_enc - k, LDT_REPS the batching round's repetitions, AGREEMENT the
  // cutoff, and COMMIT_BITS, TEST_BITS and COLUMN_BITS the batching, the
  // constraint and the column round's; BATCH_DEGREE is the batching degree
  // s and SYSTEMS the bound on the systems of capacity at least the cutoff
  // (ligero_choice.h's choose_polynomial).
  bool polynomial = false;
  size_t batch_degree = 0;
  uint64_t systems = 0;
  // The evaluation test (LigeroMode::poly_evaluation): SYSTEMS is 0 (no
  // bound enters), COMMIT_BITS the batching round's (mu alone), AGREEMENT
  // is the cutoff k + 2s + 1, and the rounds between the
  // batching and the column round are gamma with alphal (2 / |K|), rho
  // (1 / |K|) and EVAL_ROUNDS sumcheck rounds over the k - t witness
  // positions (the first at 2 / (|K| - 1) when EVAL_FIRST_RESTRICTED, k - t
  // no power of two; the others 2 / |K| each); TEST_BITS is the first
  // round's.
  bool evaluation = false;
  size_t eval_rounds = 0;
  bool eval_first_restricted = false;
  // The evaluation test's column-round grind w (LigeroMode::grind_bits; 0:
  // none): COLUMN_BITS includes its w bits.
  unsigned column_grind_bits = 0;
  // The evaluation test's rounds between the batching and the column round
  // (compiled_domain.h's opening_rounds), each checked against the
  // tableau's target on its own as the domain's own rounds are: COUNT
  // rounds of error NUM / |K| + NONZERO / (|K| - 1) each. Empty under
  // another opening test.
  struct OpeningRound {
    std::string name;
    size_t count = 0;
    uint64_t num = 0, nonzero = 0;
    bool operator==(const OpeningRound &o) const {
      return name == o.name && count == o.count && num == o.num &&
             nonzero == o.nonzero;
    }
  };
  std::vector<OpeningRound> opening_rounds;
  // The strengthening policy (DomainProfile::min_skip_width), and, report
  // only, the highest per-round target the domain reaches under it and the
  // phases' grinds up to kMaxGrindBits: REACH_HALF in half
  // bits (0: none computed), the numerator REACH_NUM over |K| of the round
  // REACH_ROUND that binds it.
  unsigned min_skip_width = 1;
  size_t reach_half = 0;
  uint64_t reach_num = 0;
  std::string reach_round;
  // Whether the binding round's numerator is over |K| - 1.
  bool reach_restricted = false;
  // The committed witness length and the quadratic constraints the tableau
  // was laid out for (LigeroParam::nw, ::nq).
  size_t nw = 0, nq = 0;
  // The length of a leaf's salt (LigeroParam::salt_bytes).
  size_t leaf_salt_bytes = 0;
  // The domain's field: its characteristic and degree from kProtocolFieldId
  // (0 for a field without one) and its serialized element size.
  uint64_t characteristic = 0, protocol_degree = 0;
  size_t field_bytes = 0;
  // The packing tree: K's degree over the prime field, the degree of S0
  // (the prefix-row test's subfield), and the non-root nodes bottom-up,
  // each with its edge to its parent: its mode, the revealed measurements,
  // the mask cells (a squaring-chain-masks stage's d masks; a
  // subfield-masks stage's prefix coordinates) and the chain cells; and
  // the rows reaching its stage (TreePlan::routed: 0 at the root's
  // children, whose stages the root runs), which open a stream point when
  // two or more.
  struct TreeNode {
    size_t degree = 0, parent_degree = 0;
    bool declared = false, squaring_chain = false;
    size_t revealed = 0, masks = 0, chain_cells = 0, routed = 0;
    // The stage's basis of the parent over the node and its trace-dual
    // basis (stage.h's PackingStage beta and dual), each element as the
    // field's bytes (to_bytes_field); empty at the root.
    std::vector<std::vector<uint8_t>> basis, dual;
  };
  size_t field_degree = 0, s0 = 0;
  std::vector<TreeNode> tree;
  // The circuit and its id, the affine rows by constraint name, and the
  // quadratic triples.
  size_t ninputs = 0, npub = 0, layers = 0, wires = 0, quad_terms = 0;
  std::vector<uint8_t> circuit_id;
  // Whether the domain runs GKR: false when it has no circuit constraint
  // (its circuit then has no layers and describes the inputs only).
  bool gkr = true;
  // GKR's sumcheck: whether it is the single-hand one
  // (DomainProfile::single_hand), its rounds, sent elements and committed
  // pads, and the elements its layers' first points draw besides alpha (the
  // output weights and the assertion weights; 0 otherwise).
  bool single_hand = false;
  size_t gkr_rounds = 0, gkr_messages = 0, gkr_pads = 0, gkr_weights = 0;
  // Whether the commitment avoids product constraints
  // (DomainProfile::product_free), whether its squaring chains are checked
  // by the Frobenius response, and the elements the stages below the root
  // send (their measurements and that response).
  bool product_free = false, frobenius = false;
  size_t stage_messages = 0;
  // The domain's own rounds besides the opening test's (compiled_domain.h's
  // OwnRounds::rounds), each checked against the tableau's target on its
  // own: COUNT rounds of error (NUM / |K| + NONZERO / (|K| - 1)) 2^-GRIND
  // each (NUM saturated; GRIND, a phase's grind bits, CompilePlan::
  // phase_grind, 0 for every other round).
  struct OwnRound {
    std::string name;
    size_t count = 0;
    uint64_t num = 0, nonzero = 0;
    unsigned grind = 0;
    bool operator==(const OwnRound &o) const {
      return name == o.name && count == o.count && num == o.num &&
             nonzero == o.nonzero && grind == o.grind;
    }
  };
  std::vector<OwnRound> own_rounds;
  // The round target's record (compiler/round_target.h): the numerator B
  // of the per-round target B / |K| the compiler strengthened the domain's
  // rounds to (0: none, a domain without a target or under its fallback);
  // each bounded challenge of the domain's field with its phase and its
  // numerator NUM over |K| - EXCLUDED (EXCLUDED the size of the set it
  // avoids); and each
  // MAC whose key is drawn in the domain, with its chunks and whether its
  // chunk keys are independent. The batches' skip widths and point forms
  // are in BATCHES.
  uint64_t round_target_num = 0;
  // The round target as an exact number, when ROUND_TARGET_NUM is set: the
  // half-bit rung 2^-(ROUND_TARGET_HALF / 2) when ROUND_TARGET_SET_NUM is
  // 0, else ROUND_TARGET_SET_NUM / ROUND_TARGET_DEN (the last rung; the
  // denominator, one less than the smallest field of the system's domains,
  // in decimal), ROUND_TARGET_HALF then being the largest half-bit rung
  // that is no smaller. ROUND_TARGET_NONZERO is the numerator a round over
  // |K| - 1 may have, as ROUND_TARGET_NUM is over |K|.
  size_t round_target_half = 0;
  uint64_t round_target_set_num = 0, round_target_nonzero = 0;
  std::string round_target_den;
  // The link in the exponent (compiler/mac.h's link; link.h) the domain is a
  // side of: ODD, its odd domain, which leaves SHARED bits out of its
  // commitment; BINARY, its binary domain, which runs the link's circuit, a
  // second GKR instance (its inputs, public inputs, layers, wires, sumcheck
  // rounds, pads, messages and quad terms). TREES product trees of SHARED +
  // MASK_BITS data leaves and QBITS quotient leaves; EXACT: no rescaling.
  struct Link {
    bool odd = false, binary = false, exact = false;
    size_t shared = 0, trees = 0, qbits = 0, mask_bits = 0;
    size_t circuit_inputs = 0, circuit_public = 0, layers = 0, wires = 0,
           rounds = 0, pads = 0, messages = 0, terms = 0;
    // The circuit's pads: the domain's circuit inputs from PAD_INPUT on.
    size_t pad_input = 0;
  };
  Link link;
  struct Challenge {
    std::string label;
    size_t phase = 0;
    uint64_t num = 0, excluded = 0;
  };
  std::vector<Challenge> challenges;
  struct MacKey {
    std::string name;
    size_t nch = 0;
    bool independent = false;
  };
  std::vector<MacKey> mac_keys;
  std::vector<std::pair<std::string, size_t>> affine_rows;
  size_t quad_triples = 0;
  // The circuit inputs of each node, in input order: a public value, a
  // late value's message, a committed cell (a pad's included) or a bit
  // view a circuit reads.
  struct Input {
    // kLinked: a link's input the domain does not commit (its odd side).
    enum Storage { kPublic, kMessage, kCell, kView, kLinked };
    size_t id = 0, at = 0, n = 0;
    Storage storage = kCell;
  };
  std::vector<Input> inputs;
  // The batched relations: name, shape and pads, and the packing-tree
  // node of their table words (its degree).
  struct Batch {
    std::string name;
    size_t table_degree = 0, pads = 0;
    bool bit_operands = false;
    size_t arity = 0, degree = 0, instances = 0, width = 0, rounds = 0;
    // The bit phase's rounds after the zerocheck (compiler/bit_phase.h;
    // DomainProfile::bit_phase), 0 without it. Its pads are the last
    // 2 bit_phase of PADS, full-field and without products. Exported as the
    // program's bitSumcheck (plan_program.h).
    size_t bit_phase = 0;
    // Whether its zerocheck point is drawn one coordinate per challenge
    // point (compiler/field_skip.h; the round target's choice), and
    // whether it ends in the linear terminal; and whether its verifier
    // keeps the selector-free claim (a multilinear round then has DEGREE
    // bad challenges, else DEGREE + 1).
    bool coordinate_points = false, linear_terminal = false;
    bool selector_free = false;
    std::vector<std::string> parts;
    // Its relations merged as sum_i gamma^i Q_i, one per part (batch.h's
    // relations() > 1). Exported as the program's gamma.
    bool merged = false;
    // The first of its pad inputs (PADS of them).
    size_t pad_input = 0;
    // Several calls sharing the relation: each call's table node and
    // instances.
    std::vector<std::pair<size_t, size_t>> calls;
    // The placement rule's count of its work in one proof (op_counts.h;
    // zero for a declared batch). Not exported.
    compiler::OpCounts work;
  };
  std::vector<Batch> batches;
  // The Fiat-Shamir points whose stream the domain's proof extends
  // (BasicTranscript::extend_point_budget_for), in transcript order: each
  // packing stage (stage:<node>), the root combination (root) and Ligero's
  // linear test (ligero.alphal), with the row slots n it is extended by and
  // its stream length N = k + kFSStreamExtraBytes + 4 n kBytes
  // (TreePlan::stream_rows).
  struct StreamPoint {
    std::string name;
    size_t rows = 0, bytes = 0;
  };
  std::vector<StreamPoint> stream_points;
  // A domain without relative packing: the Boolean checks of its Bit
  // cells, per node in node order, as quadratic triples b * b = b or as
  // circuit constraints b b - b = 0, whichever the placement rule chose
  // (placement.h). A relatively packed domain lists none: its checks are
  // circuit constraints or the batch <domain>.boolean.
  struct BitCheck {
    size_t id = 0, cells = 0;
    bool in_circuit = false;
  };
  std::vector<BitCheck> bit_checks;
  // Each predicate's placement target (assert_zero, assert_true, and
  // assert_equal within a field), in declaration order: predicates the
  // placement rule merged into one group appear once, under their first
  // predicate's name, with their count and instances; BATCH names the
  // batch of a predicate placed in one. The proved side of the boundary
  // the formalization draws: affine rows, triples and the circuit are
  // GKR and Ligero's, a batch is the masked skip's.
  struct Placed {
    std::string name;
    size_t predicates = 1, instances = 0;
    Placement where = Placement::kCircuit;
    std::string batch;
    // A batched predicate's operands per instance, the count the placement
    // rule's batch cost reads (not exported).
    size_t operands = 0;
  };
  std::vector<Placed> placements;
  // Each predicate's own target, in declaration order (the plan export's
  // program): where it is placed, its batch's name when batched, and for
  // a quadratic triple its operands a b = c.
  struct PredTarget {
    Placement where = Placement::kCircuit;
    std::string batch;
    size_t a = 0, b = 0, c = 0;
  };
  std::vector<PredTarget> pred_targets;
  // The Boolean checks x x = x the domain proves, per value: its Bit cells,
  // its late Bit values and its checked derived Bit values, with the
  // target each check is placed on (kBatch: the batch <domain>.boolean).
  struct TypeCheck {
    size_t id = 0;
    Placement where = Placement::kCircuit;
  };
  std::vector<TypeCheck> type_checks;
  // The circuit's constraints in emission order (the plan export's GKR
  // circuit record): a Boolean check of a value (ID), the zero checks of
  // the alignment inputs, a predicate (ID, its index), or a lowering's own
  // circuit (NAME).
  struct CircuitEntry {
    enum Kind { kTypeCheck, kAlignment, kPredicate, kRealization };
    Kind kind = kPredicate;
    size_t id = 0;
    std::string name;
  };
  std::vector<CircuitEntry> circuit_entries;
  // The alignment inputs (each asserted zero or packed as zero bits), in
  // input order.
  std::vector<size_t> filler;
  // The packed runs of bit inputs, each [begin, end): the inputs the
  // packing commits as bits (bit views, bit-packed Bit cells, the zero bits
  // up to a word).
  std::vector<std::pair<size_t, size_t>> packed_runs;
  // A viewed word: the DEGREE view inputs from AT are the bits of the word
  // committed at input WORD (packing.h: an alias when DEGREE is the bit
  // node's parent's, a composed view above it).
  struct ViewWord {
    size_t at = 0, word = 0, degree = 0;
  };
  // The viewed words, in input order.
  std::vector<ViewWord> view_words;
};

// DomainPlan's fields for a runtime file (compiler/state_io.h).
template <class A>
void state_fields(A &a, DomainPlan::OpeningRound &x) {
  a(x.name, x.count, x.num, x.nonzero);
}
template <class A>
void state_fields(A &a, DomainPlan::TreeNode &x) {
  a(x.degree, x.parent_degree, x.declared, x.squaring_chain, x.revealed,
    x.masks, x.chain_cells, x.routed, x.basis, x.dual);
}
template <class A>
void state_fields(A &a, DomainPlan::OwnRound &x) {
  a(x.name, x.count, x.num, x.nonzero, x.grind);
}
template <class A>
void state_fields(A &a, DomainPlan::Link &x) {
  a(x.odd, x.binary, x.exact, x.shared, x.trees, x.qbits, x.mask_bits,
    x.circuit_inputs, x.circuit_public, x.layers, x.wires, x.rounds, x.pads,
    x.messages, x.terms, x.pad_input);
}
template <class A>
void state_fields(A &a, DomainPlan::Challenge &x) {
  a(x.label, x.phase, x.num, x.excluded);
}
template <class A>
void state_fields(A &a, DomainPlan::MacKey &x) {
  a(x.name, x.nch, x.independent);
}
template <class A>
void state_fields(A &a, DomainPlan::Input &x) {
  a(x.id, x.at, x.n, x.storage);
}
template <class A>
void state_fields(A &a, DomainPlan::Batch &x) {
  a(x.name, x.table_degree, x.pads, x.bit_operands, x.arity, x.degree,
    x.instances, x.width, x.rounds, x.bit_phase, x.coordinate_points,
    x.linear_terminal, x.selector_free, x.parts, x.merged, x.pad_input,
    x.calls, x.work);
}
template <class A>
void state_fields(A &a, DomainPlan::StreamPoint &x) {
  a(x.name, x.rows, x.bytes);
}
template <class A>
void state_fields(A &a, DomainPlan::BitCheck &x) {
  a(x.id, x.cells, x.in_circuit);
}
template <class A>
void state_fields(A &a, DomainPlan::Placed &x) {
  a(x.name, x.predicates, x.instances, x.where, x.batch, x.operands);
}
template <class A>
void state_fields(A &a, DomainPlan::PredTarget &x) {
  a(x.where, x.batch, x.a, x.b, x.c);
}
template <class A>
void state_fields(A &a, DomainPlan::TypeCheck &x) {
  a(x.id, x.where);
}
template <class A>
void state_fields(A &a, DomainPlan::CircuitEntry &x) {
  a(x.kind, x.id, x.name);
}
template <class A>
void state_fields(A &a, DomainPlan::ViewWord &x) {
  a(x.at, x.word, x.degree);
}
template <class A>
void state_fields(A &a, DomainPlan &x) {
  a(x.rate, x.block_enc, x.N, x.k, x.t, x.r, x.nrow, x.constraint_grant,
    x.list_radius, x.split, x.ldt_reps, x.target, x.target_fallback,
    x.target_num, x.agreement, x.exceptions, x.commit_bits, x.test_bits,
    x.column_bits, x.polynomial, x.batch_degree, x.systems, x.evaluation,
    x.eval_rounds, x.eval_first_restricted, x.opening_rounds,
    x.column_grind_bits, x.min_skip_width, x.reach_half, x.reach_num,
    x.reach_round, x.reach_restricted, x.nw, x.nq, x.leaf_salt_bytes,
    x.characteristic, x.protocol_degree, x.field_bytes, x.field_degree, x.s0,
    x.tree, x.ninputs, x.npub, x.layers, x.wires, x.quad_terms, x.circuit_id,
    x.gkr, x.single_hand, x.gkr_rounds, x.gkr_messages, x.gkr_pads,
    x.gkr_weights, x.product_free, x.frobenius, x.stage_messages,
    x.own_rounds, x.round_target_num, x.round_target_half,
    x.round_target_set_num, x.round_target_nonzero, x.round_target_den,
    x.link, x.challenges, x.mac_keys, x.affine_rows, x.quad_triples,
    x.inputs, x.batches, x.stream_points, x.bit_checks, x.placements,
    x.pred_targets, x.type_checks, x.circuit_entries, x.filler,
    x.packed_runs, x.view_words);
}

template <class S>
class CompiledDomainBase {
 public:
  virtual ~CompiledDomainBase() = default;
  virtual const uint8_t *circuit_id() const = 0;
  virtual DomainPlan plan() const = 0;
  // The domain's V2 proof format as plain data, for the plan export
  // (v2_record.h); empty for a domain that builds none.
  virtual V2DomainRecord v2_record() const { return {}; }
  // Serialized bytes of each batched relation's messages, in proof order.
  virtual std::vector<size_t> batch_message_bytes() const = 0;
  // The domain's section of a serialized proof (proof_layout.h), but for
  // the name.
  virtual DomainProofLayout proof_layout() const = 0;
  // The bit views whose bits the domain's prover reads (circuit inputs).
  virtual std::vector<size_t> views_read() const = 0;
  // The values the domain's prover reads from its run's values at its
  // commitment (COMMIT) and after the last phase (AFTER), appended, from
  // public structure only (system.h frees each value after its last read).
  virtual void prover_reads(std::vector<size_t> &commit,
                            std::vector<size_t> &after) const = 0;
  virtual void describe(std::vector<uint8_t> &out) const = 0;
  virtual std::string report() const = 0;
  virtual std::unique_ptr<DomainProverBase<S>> prover() const = 0;
  virtual std::unique_ptr<DomainVerifierBase<S>> verifier() const = 0;
  // The domain's verification's arrays in its workspace (util/parallel.h's
  // Workspace; system.h), from its stored plan (VerifyWorkspace).
  virtual VerifyWorkspace verify_workspace() const { return {}; }
  // Builds, once, what only the domain's prover reads (a prover's load); a
  // first proof builds it otherwise, and a verifier never does.
  virtual void prepare_prover() const {}
  // The branches of the nested fork: one per batch, and one for GKR.
  virtual size_t branches() const = 0;
  // The test seams of the domain's row reductions (compiler/tree_zk.h's
  // TreeTestHooks), which a test sets between proofs.
  virtual compiler::TreeTestHooks &tree_test_hooks() const = 0;
  // The entries of each table a runtime file holds of the domain or its
  // load makes, by name; a batch's program in bytes (the growth test).
  virtual std::vector<std::pair<std::string, size_t>> table_entries()
      const = 0;
  // The branch with the largest estimated cost, which the domain's prover
  // and verifier run on the calling thread (compiler/compiled_domain.h).
  virtual size_t heaviest_branch() const = 0;
  // The size of the domain's Ligero tableau (rows times encoded columns),
  // which orders the commitments' placement (system.h).
  virtual size_t tableau_size() const = 0;
  // The prover's check before proving: the name of the first range request
  // whose value in V leaves the bound its realization establishes, or ""
  // when every request holds.
  virtual std::string unmet_range(const ValueStore<S> &v) const = 0;
  // What the realized program holds for the domain beyond its elements
  // (ir::DomainRealization: its choices' reasons and costs, packing chains
  // and Ligero parameters, and its scheduled circuit): none when its
  // circuit does not fit the record.
  virtual std::optional<ir::DomainRealization> realization() const = 0;
  // Whether the domain was built from a realized program (DomainSource).
  virtual bool loaded() const = 0;
  // Adds the domain's stored state to the runtime file F, each section's
  // name starting with PREFIX (system.h's runtime_file); a load reads them
  // back (DomainBase::load).
  virtual void runtime_sections(compiler::RuntimeFile &f,
                                const std::string &prefix) const = 0;
  // Why the realized program given to the domain did not build it ("" when
  // it did, or none was given).
  virtual std::string misfit() const = 0;
  // The translation-validation certificate of the domain's GKR circuit
  // (circuits/compiler/gkr_certificate.h's text): "" when the domain runs no
  // GKR or its circuit was not compiled here (a loaded system, a
  // realized program's circuit). Throws when the certificate does not
  // describe the circuit.
  virtual std::string gkr_certificate() const { return ""; }
  // The same of the domain's link circuit: "" when it has none.
  virtual std::string link_gkr_certificate() const { return ""; }
  // The walk of the GKR circuit's expression emission (expr.h's
  // EmitWalk<F> of the domain's field F), its translation-validation
  // certificate (GkrCertificate<F>) and its number of inputs, for the
  // expression export (compiler/emit_export.h): null and 0 when the domain
  // runs no GKR or its circuit was not emitted here.
  virtual const void *gkr_emit_walk() const { return nullptr; }
  virtual const void *gkr_cert_data() const { return nullptr; }
  virtual size_t gkr_inputs() const { return 0; }
  // The link circuit's certificate (GkrCertificate<F>) and per tree what
  // link::link_tree built (std::vector<link::TreeLog>), for the link
  // circuit's GKR export: null when the domain has no link circuit.
  virtual const void *link_gkr_cert() const { return nullptr; }
  virtual const void *link_tree_logs() const { return nullptr; }
};

// The face of a domain that the system's compiler sees, typed by the
// system's field set S: its compiler and its range lowering. The rest is
// DomainCore (system_core.h).
template <class S>
class DomainBase : public virtual DomainCore {
 public:
  // The domain compiled under PLAN. With SOURCE, the domain built from the
  // realized program (DomainSource): its predicates' placements, its
  // batches and Boolean checks from the program's elements, the rest of its
  // decisions and its scheduled circuit from the program's realization of
  // the domain, in place of the placement rule, the counting kernels, the
  // chain choice, the tableau search, emission and scheduling. Without it,
  // the domain's compiler: it decides and emits, and the realized program
  // is built from it (compiler/program_builder.h).
  virtual std::unique_ptr<CompiledDomainBase<S>> compile(
      const CompilePlan &plan, const DomainSource *source) const = 0;
  // The domain compiled under PLAN as runtime file RT stores it (its
  // sections under PREFIX, CompiledDomainBase::runtime_sections): its
  // circuit, tableau, rows, batches, kernels and GKR indexes, read back
  // with no compile. ROLE is the party the load is for: kVerifier
  // (load_verifier) reads no prover-only section, kBoth (load) every
  // section. A RuntimeFileError when a section does not read.
  virtual std::unique_ptr<CompiledDomainBase<S>> load(
      const CompilePlan &plan, const compiler::RuntimeFile &rt,
      const std::string &prefix, compiler::RuntimeRole role) const = 0;
  // The domain's name, index, field and profile (its Ligero, placement and
  // batch parameters and its placement rates): the part of a runtime file's
  // identity the domain gives (system.h's profile_identity), which a load
  // checks against the loading system's.
  virtual void describe_profile(std::vector<uint8_t> &out) const = 0;
  // Runs the range lowering over this domain's requests.
  virtual void lower_ranges(compiler::ConstraintSystemBuilder<S> &b) = 0;
};

// The profile of a domain: its field, Reed-Solomon factory and Ligero
// parameters, where its subfields live, and the protocol hash (commitments,
// circuit ids, the Fiat-Shamir transcript): SHA-256 at the ROM parameters,
// SHA-384 at the QROM parameters. Every domain of a system has the same
// hash. A domain supports one source subfield: the field's own subfield
// (Field::kSubFieldBits), committed in Ligero's subfield rows.
template <class F, class RSF, class Hash>
struct DomainProfile {
  const F *f = nullptr;
  const RSF *rsf = nullptr;
  std::string field_name;
  size_t rate = 4, nreq = 128;
  // Ligero at list-decoding radius (LigeroMode): the low-degree round right
  // after the commitments, T opened columns and blinding width r = T in
  // place of NREQ, and the masking of the responses (untested, or split
  // masks, which need 2T <= k).  Off: the original protocol at NREQ.
  bool list_radius = false;
  size_t t = 0;
  LigeroMasking masking = LigeroMasking::kUntested;
  // The opened columns and the Ligero options of the profile; MASKING
  // applies with LIST_RADIUS only.
  size_t opened() const { return list_radius ? t : nreq; }
  LigeroMode ligero_mode() const {
    LigeroMode m{list_radius, list_radius ? masking : LigeroMasking::kUntested};
    m.salt_bytes = leaf_salt_bytes;
    return m;
  }
  // The length of a leaf's salt in the domain's commitment
  // (LigeroMode::salt_bytes): 0 is two digests.
  size_t leaf_salt_bytes = 0;
  // block_enc from (circuit, committed size, quadratic count); null
  // selects 0, the power-of-two search inside LigeroParam.
  std::function<size_t(const Circuit<F> &, size_t, size_t)> block_enc;
  // The per-round target of the domain's Ligero (compiler/ligero_choice.h).
  // Set, the compiler chooses list-radius Ligero for the tableau it builds:
  // block_enc over BLOCK_GRID (at most MAX_BLOCK_ENC when nonzero) at RATE,
  // and for each candidate the opened columns, the masking and the
  // agreement threshold that meet the target; NREQ, LIST_RADIUS, T,
  // MASKING and BLOCK_ENC are then unread. Unset, those explicit
  // parameters.
  std::optional<compiler::LigeroTarget> target;
  // Under a target: the tableau runs the polynomial opening test
  // (LigeroMasking::kPolynomial, ligero/ligero_param.h) with the parameters
  // of compiler::choose_polynomial (the batching degree, the cutoff, the
  // opened columns and the repetitions) on the same block grid and rate, in
  // place of the low-degree, linear and quadratic tests. Unread without a
  // target.
  bool polynomial_test = false;
  // The strengthening policy: which strengthenings the compiler may take to
  // bring the domain's rounds to its target (round_budget; unread without a
  // target or under its fallback). There is no search for a target: the
  // target is the profile's number, and a target the policy does not reach
  // fails the compile, naming the round, its numerator and the smallest
  // per-round error the policy reaches.
  //   MIN_SKIP_WIDTH  the narrowest skip width a batch may take, a power of
  //                   two (a batch never takes a wider one than its own);
  //                   below kNoNarrowSkip a zerocheck point may also be
  //                   drawn by coordinates.
  // The strengthenings that cost the prover nothing measurable are always
  // taken as the target asks: a phase's grind (compiler/round_target.h),
  // independent MAC keys, the batches' round-by-round charges. The default
  // allows everything. In the domain's key when it departs from it.
  static constexpr unsigned kNoNarrowSkip = 16;
  unsigned min_skip_width = 1;
  // Under the polynomial opening test: the domain runs the evaluation test (LigeroMode::poly_evaluation; the V2
  // parameters' opening test). CompileOptions::evaluation_test forces
  // either test for every domain of a system (a measurement).
  bool evaluation_test = false;
  // Under the evaluation test: the column round's grind w (LigeroMode::
  // grind_bits, 0 to kMaxGrindBits; 0: none), and what the tableau search
  // spends it on (compiler::GrindGain). Unread without the evaluation test.
  // In the domain's key when nonzero.
  unsigned column_grind_bits = 0;
  compiler::GrindGain column_grind_gain = compiler::GrindGain::kSmallerProof;
  // The polynomial opening test's tableau search (params/param_sets.h's
  // TableauSearch; compiler/compiled_domain.h's choose_tableau_polynomial):
  // the inverse rates from RATE to RATE_MAX (RATE alone when RATE_MAX is no
  // larger), a candidate being admitted when its encoded cells are at most
  // WORK_PERCENT / 100 times those of the choice at RATE, or its predicted
  // bytes at most 1 - SAVING_PERCENT / 100 times that choice's; and, when
  // it has more cells than that choice, only if the fraction of bytes it
  // saves is at least SAVING_PER_WORK_PERCENT / 100 times the fraction of
  // cells it adds.
  size_t rate_max = 0;
  unsigned work_percent = 100, saving_percent = 100;
  unsigned saving_per_work_percent = 0;
  // The domain's GKR is the single-hand sumcheck with a linear terminal
  // (sumcheck/single_hand.h): one round per bit of a layer's wire index,
  // 2 logw + 3 messages and 2 logw + 4 pads per layer, and no product
  // constraint on the pads.
  bool single_hand = false;
  // The domain's commitment has no product constraint it can avoid: a
  // batch of degree 2 or more ends in the linear terminal
  // (compiler/field_skip.h), the squaring chains of its packing stages are
  // checked by one Frobenius response (compiler/tree_zk.h), and the
  // placement rule sends no check to quadratic triples. A declared triple
  // (quad) keeps its product constraint.
  bool product_free = false;
  // The batches' zerochecks keep the selector-free claim in their
  // multilinear rounds (compiler/field_skip.h's MaskedFieldSkip::
  // selector_free): a round of a batch of degree D has D bad challenges,
  // where the prefixed claim of the published formats has D + 1. The
  // prover's messages are the same under either; the verifier's row is
  // not, so the flag is in the domain's key and digest.
  bool selector_free = false;
  // TARGET in half bits (compiler::target_half), 0 when unset.
  size_t target_half() const {
    return target ? compiler::target_half(*target) : 0;
  }
  compiler::BlockGrid block_grid = compiler::BlockGrid::kGeometric8;
  size_t max_block_enc = 0;
  // Under a target: the only block_enc the size search considers (0: the
  // block grid's). A system whose tableau is fixed elsewhere (the SHA-256
  // comparison's table) still takes t, the masking and the repetitions from
  // the planner.
  size_t block_enc_fixed = 0;
  // Execution policy of the domain's GKR kernel (same proofs either way).
  OptimizationOptions optimizations = OptimizationOptions::optimized();
  bool has_subfield = true;
  // Where the prime field lives. kPrime: GF(2), in characteristic 2 (the
  // default there). kSubfield: the subfield is the prime field (Goldilocks
  // in its quartic extension; the default in odd characteristic). kField:
  // the field is prime. compile() checks the choice against F.
  Space prime = F::kCharacteristicTwo ? Space::kPrime : Space::kSubfield;
  // The packing tree's largest edge degree (tree.h) in its default chains:
  // longer edges get intermediate fields; with measured RATES, the
  // compiler weighs other chains by their stage rates (compiled_domain.h's
  // choose_chains).
  size_t d_max = 16;
  // The measured cost rates of the field's domains (placement.h), which
  // place the Boolean checks of Bit cells and every predicate the compiler
  // is free to place. Unset (unmeasured): unit rates
  // (PlacementRates::unit).
  compiler::PlacementRates rates;
  // Test-only ablation:
  // commit the designated subfield's values (GF(2^16) words, bit-packed or not)
  // one per cell in Ligero's subfield rows, as Longfellow does, in place of
  // packing them [K : S0] to an ambient cell under the root stage S0 < K. Bits
  // still pack sixteen to a word. Membership in S0 comes from the subfield
  // rows' prefix test (PrefixSubfieldTest), which then covers those rows too.
  bool unpacked_s0 = false;
  // Test-only ablation: every batch the placement rule places runs its
  // zerocheck at skip width 1, so its first round is no univariate skip but one
  // more multilinear round per skipped variable. The placement, the operands,
  // the masking and the terminal opening are unchanged. A declared batch
  // (Domain::batch), whose operands fix their width at declaration, is a
  // compile error under it.
  bool no_skip = false;
  // The bit-index sumcheck (the Lean's Batch.bitSumcheck): every bit batch the
  // placement rule places on 16-bit table words reduces its opening claim by a
  // masked sumcheck over the words' bit-index variables (compiler/bit_phase.h)
  // before the bit node's stage opens it. The program records it
  // (DomainPlan::Batch::bit_phase, bitSumcheck). Declared batches
  // (Domain::batch) and bit batches on other word sizes keep the opening row of
  // the operand map's Frobenius forms. On by default; false is the ablation
  // that opens every bit batch at that opening row.
  bool bit_phase = true;
  // Test-only ablation: no
  // bit packing. In characteristic 2 a Bit cell is one coordinate of the
  // designated subfield S0 (GF(2^16)), relatively packed with S0's other
  // values, instead of one of sixteen bits of a GF(2^16) word under the bit
  // stage GF(2) < GF(2^16); no Bit value is stored as words and no bit view
  // exists. A Bit cell's Boolean check (b * b = b) is placed as in odd
  // characteristic (a circuit constraint or a field batch), and batches read
  // the cells as GF(2^16) values (the field-batch evaluator, not the bit-sliced
  // one). Relative packing, ring switching, the prefix rows and the subfield
  // test are unchanged. No effect in odd characteristic, whose bits are not bit
  // packed.
  bool no_bit_packing = false;
};
// A range request (Domain::assert_range): every coordinate of V lies below the
// selected bound N, n <= N <= m (m = n for an exact request).
template <class F>
struct RangeRequest {
  Lin<F> v;
  Bound n = 0, m = 0;
  bool interval = false;
  std::string name;
  // Established by interval propagation only (assert_range_implied): never
  // looked up.
  bool implied_only = false;
  // A Slack request: its maximum m is the compiler's, unset (pending)
  // until the integer equality that reads V derives it (mod.h); a pending
  // request bounds nothing in interval propagation.
  bool slack = false;
  bool pending() const { return slack && !interval; }
  // Realized by one direct lookup only (assert_range_direct): the planner
  // offers no other realization, and fails the compile when none fits.
  bool direct_only = false;
  bool lowered = false;
  RangeRealization realization;
  // The table cap of this request (RangeHandle::max_table), 0 when unset.
  std::shared_ptr<Bound> max_table = std::make_shared<Bound>(0);
};
// One lookup table [0, T) of a domain after the range lowering: its needle
// coordinates by phase and the size of its dynamic histogram.
struct RangeTableStats {
  Bound table = 0;
  size_t static_needles = 0, dynamic_needles = 0;
  Bound s_dyn = 0;
  size_t alpha = SIZE_MAX, m0 = SIZE_MAX, m1 = SIZE_MAX;
  // The range group of the table (0 unless the table is split).
  size_t group = 0;
  // The group's label, its needle capacity, and whether one late
  // histogram of T counts every needle.
  std::string name;
  size_t capacity = 0;
  bool merged = false;
  // The plan export's records: the group's LogUp circuit, and its needles
  // in the order the sum reads them, each a coordinate range [b, e) of the
  // needle node NODE of range request REQ (an index into the domain's
  // requests).
  std::string circuit;
  struct Member {
    size_t req = 0, node = 0, b = 0, e = 0;
  };
  std::vector<Member> members;
};

// A member of a Statement or Witness struct (relation.h).
template <class M>
class In;


// A domain over the field F: its values and predicates, typed by F alone.
// The profile's Reed-Solomon factory and Ligero parameters, and the
// system's field set, belong to the system's implementation of it
// (DomainImpl), so a library function that declares values or predicates
// takes a Domain<F>& and is templated on F only. Lowerings work on a
// Domain<F>, which they reach from a handle's field type alone.
// A host function for D.priv(nm, e, step) (predicates.h): E's value
// computed as FN of the value of BASE, an expression E is a function of,
// both as packed bits (bit i % 64 of word i / 64). FN reads BASE's words
// and writes E's (zeroed); it must compute E's value with no branch on the
// bits (keccak_f's rounds on lanes, keccak.h). The relation is E's: the
// value's node, its predicate and the plan are priv(nm, e)'s.
// A Bit value's bits as a priv closure may return them, 64 to a word: bit
// i of the value is bit i % 64 of word i / 64, the bits past the value's
// zero. A value stored as words (Domain::word_stored) packs its words from
// them directly.
struct PackedBits {
  std::vector<uint64_t> w;
};

template <class F>
struct HostStep {
  ExprPtr<F> base;
  std::function<void(const uint64_t *in, uint64_t *out)> fn;
};

// One proof's (or verification's) link in the exponent across its two
// domains (link.h), which the system hands to both (system.h). TREE is the
// binary domain's step, set by its prover or verifier
// (DomainProverBase::link) and called by the odd domain's link step: on the
// transcript TS, the odd domain's GKR branch after the link's messages, and
// the link circuit's public values PUBLICS (a std::vector of the binary
// field's elements, link::Shape::publics, which the odd domain's step
// computes from that transcript), it runs the link circuit's sumcheck on TS
// (the prover proves, the verifier replays the proof's messages) and keeps
// its rows for the binary domain's opening; false when the prover's circuit
// is unsatisfied and satisfaction is required. It reads the binary
// domain's committed values and pads and writes its own buffers only, so it
// may run while the binary domain's reductions run. TAMPER (tests only)
// changes the prover's messages before they are absorbed: mu's bytes and
// the masked quotient bits.
template <class S>
struct LinkRun {
  using Transcript = BasicTranscript<typename S::Hash>;
  std::function<bool(Transcript &ts, const void *publics)> tree;
  std::function<void(std::vector<uint8_t> &mu, std::vector<uint8_t> &advice)>
      tamper;
  // Whether the prover checks that the link's circuit is satisfied (a
  // test's cheating prover clears it).
  bool require_satisfied = true;
};

// A link in the exponent as its odd domain holds it (mac.h's link;
// link.h): the shape, the uncommitted Bit values in leaf order (INPUTS,
// whole nodes of the domain), the mask R (a key pad, one cell), the
// characteristic, and the two closures over the binary field: PAD_BITS
// reads the one-time-pad bits of the binary domain (the prover's), and
// PUBLISH computes the link circuit's public values (link::encode) from the
// rescalings ALPHA (null in the exact case), the weights WT (eta w_i), the
// message MU and the masked quotient bits ADVICE, and runs the binary
// domain's step on them (RUN, a LinkRun of the system's field set; TS, its
// transcript).
template <class F>
struct LinkSpec {
  using Elt = typename F::Elt;
  std::string name;
  link::Shape shape;
  std::vector<size_t> inputs;
  size_t mask = 0;
  Bound p = 0;
  std::function<std::vector<uint64_t>(const ValueReader &)> pad_bits;
  std::function<bool(void *run, void *ts, const Elt *alpha,
                     const std::vector<Elt> &wt, const Elt &mu,
                     const std::vector<uint8_t> &advice)>
      publish;
  // The recipe that built it (LinkRecipeBase), which a runtime file holds.
  std::shared_ptr<const RecipeBase> recipe;
  bool is_input(size_t id) const {
    for (size_t x : inputs)
      if (x == id) return true;
    return false;
  }
};
// A recipe (compiler/recipes.h) of a LinkSpec: its parameters, from which
// the compile and a runtime file's load build the spec alike (the MAC
// lowering's kind, compiler/mac.h). It declares no node's generator.
template <class F>
struct LinkRecipeBase : compiler::GenRecipe<F> {
  NodeGen<F> gen(const compiler::RecipeEnv &) const override { return {}; }
  virtual std::shared_ptr<const LinkSpec<F>> spec(
      const compiler::RecipeEnv &env) const = 0;
};

// A link in the exponent as its binary domain holds it: the link's circuit
// (link::link_tree), a second GKR instance of the domain. X: the domain's
// Bit values holding the shared bits, in leaf order (cells, bit views or
// wirings of them); MASK and OTP: the mask's bits (a pad copy) and the
// one-time-pad bits (a key pad), which no constraint of the domain reads;
// QC: the quotient leaves' coefficients, constants of the circuit.
template <class F>
struct LinkTree {
  using Elt = typename F::Elt;
  std::string name;
  link::Shape shape;
  std::vector<size_t> x;
  size_t mask = 0, otp = 0;
  std::vector<Elt> qc;
};

// The words of a Bit value of N bits stored as words (Domain::word_bits),
// from GEN_BITS, its bits as elements, as bytes (0 or 1) or packed 64 to a
// uint64_t: the N bits packed (bit i % 64 of word i / 64), the words
// node's sole value (NodeGen::bits). Word k is bits 16 k .. 16 k + 15, bit
// c the coefficient of beta_c (word_packer); bits past N are zero.
template <class F, class Gen>
std::function<std::vector<uint64_t>(const ValueReader &)> word_bits_eval(
    const F *pf, Gen gen_bits, size_t n) {
  using Elt = typename F::Elt;
  return [pf, gen_bits, n](const ValueReader &v) {
    const auto &b = gen_bits(v);
    using B = std::decay_t<decltype(b[0])>;
    const size_t ng = (n + 63) / 64;
    std::vector<uint64_t> out(ng, 0);
    if constexpr (std::is_same_v<B, uint64_t>) {
      // GEN_BITS' packed bits (BitProgram::run_packed, a HostStep).
      if (b.size() < ng)
        throw std::runtime_error("word storage: fewer packed words than bits");
      std::copy(b.begin(), b.begin() + long(ng), out.begin());
      if (n % 64 != 0) out[ng - 1] &= (uint64_t(1) << (n % 64)) - 1;
      return out;
    } else {
      // Groups G0 .. G1 - 1 of 64 bits in chunks of at least kMinGrain
      // under a runner (util/parallel.h), 64 bits at a time in a register
      // (a byte store could alias); the boundaries depend on N only.
      constexpr size_t kMinGrain = 512;
      const size_t grain =
          std::max(parallel::grain_for(ng, parallel::kChunks), kMinGrain);
      const auto *src = b.data();
      uint64_t *const o = out.data();
      parallel::for_chunks(ng, grain, [&](size_t g0, size_t g1) {
        for (size_t i0 = 64 * g0; i0 < n && i0 < 64 * g1; i0 += 64) {
          uint64_t word = 0;
          const size_t e = std::min(n, i0 + 64);
          if constexpr (std::is_same_v<B, Elt>) {
            // Element i is 1 when its units equal one's (ct::bit_of).
            using U = ct::unit_of<Elt>;
            constexpr size_t kUnits = ct::units_of<Elt>();
            const Elt one = pf->one();
            std::array<U, kUnits> u1;
            std::memcpy(u1.data(), &one, sizeof(Elt));
            for (size_t i = i0; i < e; ++i) {
              std::array<U, kUnits> u;
              std::memcpy(u.data(), &src[i], sizeof(Elt));
              uint64_t d = 0;
              for (size_t k = 0; k < kUnits; ++k) d |= uint64_t(u[k] ^ u1[k]);
              word |= (ct::nonzero(d) ^ 1) << (i - i0);
            }
          } else {
            for (size_t i = i0; i < e; ++i)
              word |= (uint64_t(src[i]) & 1) << (i - i0);
          }
          o[i0 / 64] = word;
        }
      });
      return out;
    }
  };
}

namespace compiler {

// The generic declarations' recipes (compiler/recipes.h): each holds what
// its declaration's closures are built from.

// A constant's values (Domain::constant).
template <class F>
struct ConstantRecipe final : RecipeKind<F, ConstantRecipe<F>> {
  std::vector<typename F::Elt> v;
  template <class A>
  void io(A &a) {
    a(v);
  }
  NodeGen<F> gen(const RecipeEnv &) const override {
    NodeGen<F> g;
    g.eval = [r = recipe_self(*this)](const ValueReader &) { return r->v; };
    return g;
  }
};

// A uniform challenge of N elements of F, or of its designated subfield
// (Domain::challenge).
template <class F>
struct ChallengeRecipe final : RecipeKind<F, ChallengeRecipe<F>> {
  size_t n = 1;
  bool sub = false;
  template <class A>
  void io(A &a) {
    a(n, sub);
  }
  NodeGen<F> gen(const RecipeEnv &) const override {
    NodeGen<F> g;
    const F *pf = this->f;
    const size_t n = this->n;
    const bool sub = this->sub;
    g.sample = [pf, n, sub](RandomEngine &rng, const ValueReader &) {
      std::vector<typename F::Elt> v(n);
      for (auto &x : v) x = sub ? subfield_sample(*pf, rng) : rng.elt(*pf);
      return v;
    };
    return g;
  }
};

// An affine view (Domain::derive): E's values.
template <class F>
struct LinRecipe final : RecipeKind<F, LinRecipe<F>> {
  Lin<F> e;
  template <class A>
  void io(A &a) {
    a(e);
  }
  NodeGen<F> gen(const RecipeEnv &) const override {
    NodeGen<F> g;
    g.eval = [r = recipe_self(*this)](const ValueReader &v) {
      return eval_lin(r->e, v);
    };
    return g;
  }
};

// A wiring view (Domain::wiring): coordinate i is the coordinate SRC[i] of a
// node, or zero.
template <class F>
struct WiringRecipe final : RecipeKind<F, WiringRecipe<F>> {
  SourceMap src;
  template <class A>
  void io(A &a) {
    a(src);
  }
  NodeGen<F> gen(const RecipeEnv &env) const override {
    const NodeList &N =
        env.nodes != nullptr ? *env.nodes : env.graph->nodes;
    if (!src.all_runs([&](Source s, uint32_t last) {
          return s.value < N.size() && last < N[s.value].n;
        }))
      throw RuntimeFileError("runtime file: a view reads past its sources");
    NodeGen<F> g;
    const F *pf = this->f;
    // Each source node is looked up once per run of coordinates it fills;
    // a bit view's coordinate is its packed bit, and words stored as bits
    // are read as elements (NodeElements).
    g.eval = [r = recipe_self(*this), pf](const ValueReader &v) {
      std::vector<typename F::Elt> out;
      parallel::reserve_large(out, r->src.size());
      uint32_t id = kNoIndex;
      const std::vector<typename F::Elt> *x = nullptr;
      std::unique_ptr<NodeElements<F>> words;
      const std::vector<uint64_t> *b = nullptr;
      size_t nb = 0;
      r->src.each([&](size_t, Source s, size_t n, int32_t step) {
        if (s.zero()) {
          out.insert(out.end(), n, pf->zero());
          return;
        }
        if (s.value != id) {
          id = s.value;
          const size_t per = v.packed_bits.sole_per(id);
          b = per == 1 ? v.sole_bits(id) : nullptr;
          nb = v.packed_bits.sole_size(id);
          x = nullptr;
          if (per == 16) {
            words = std::make_unique<NodeElements<F>>(v, *pf, id);
            x = &**words;
          } else if (per == 0) {
            x = &v.template get<F>(id);
          }
        }
        if (b != nullptr) {
          for (size_t k = 0; k < n; ++k) {
            const size_t c = size_t(ptrdiff_t(s.at) + ptrdiff_t(k) * step);
            if (c >= nb) throw std::out_of_range("wiring: a bit past its view");
            out.push_back(ct::bit_elt(*pf, (*b)[c / 64] >> (c % 64)));
          }
          return;
        }
        const auto *from = x->data() + s.at;
        if (step == 1) {
          out.insert(out.end(), from, from + n);
          return;
        }
        for (size_t k = 0; k < n; ++k)
          out.push_back(from[ptrdiff_t(k) * step]);
      });
      return out;
    };
    return g;
  }
};

// The words a bit view selects of its source: the first ALL words in
// order (an identity view, held as its count), or else the indices LIST.
struct WordSelect {
  size_t all = 0;
  std::vector<size_t> list;
  size_t size() const { return all != 0 ? all : list.size(); }
  size_t operator[](size_t k) const { return all != 0 ? k : list[k]; }
  size_t at(size_t k) const {
    if (k >= size()) fail("bit view: a word past its selection");
    return (*this)[k];
  }
  // The indices, for a compile that reads them as a list.
  std::vector<size_t> indices() const {
    if (all == 0) return list;
    std::vector<size_t> v(all);
    for (size_t k = 0; k < all; ++k) v[k] = k;
    return v;
  }
};

// A bit view (Domain::bits): the D bits of each selected word of node WID,
// packed (NodeGen::bits): bit D k + j is bit j of selected word k. Words
// stored as their bits (word_bits_eval, of D = 16) are read from them.
template <class F>
struct BitsRecipe final : RecipeKind<F, BitsRecipe<F>> {
  size_t wid = 0, d = 0;
  WordSelect select;
  template <class A>
  void io(A &a) {
    a(wid, d, select.all, select.list);
  }
  NodeGen<F> gen(const RecipeEnv &) const override {
    NodeGen<F> g;
    const F *pf = this->f;
    g.bits = [r = recipe_self(*this), pf](const ValueReader &v) {
      const auto &select = r->select;
      const size_t d = r->d, ns = select.size(), n = d * ns;
      std::vector<uint64_t> out((n + 63) / 64, 0);
      if constexpr (F::kCharacteristicTwo) {
        // The words' bits: word K's D bits, from its stored bits or its
        // element.
        const std::vector<uint64_t> *wb = v.sole_bits(r->wid);
        const std::vector<typename F::Elt> *w =
            wb != nullptr ? nullptr : &v.template get<F>(r->wid);
        const size_t nwb = v.packed_bits.sole_size(r->wid);
        if (wb != nullptr && (d != 16 || v.packed_bits.sole_per(r->wid) != 16))
          throw std::logic_error("bit view: words stored as bits read as "
                                 "words of another degree");
        const auto &sub = SubfieldInfo<F>::get(*pf, d);
        auto word = [&](size_t k) -> uint64_t {
          const size_t y = select[k];
          if (wb == nullptr) return sub.bits(*pf, w->at(y));
          if (16 * y >= nwb) throw std::out_of_range("bit view: word index");
          return ((*wb)[y / 4] >> (16 * (y % 4))) & 0xffff;
        };
        // The output words in chunks of at least kMinGrain under a runner
        // (util/parallel.h), each chunk writing its own words from the
        // selected words whose bits they hold; the boundaries depend on
        // the view's size only.
        constexpr size_t kMinGrain = 256;
        const size_t nw = out.size();
        const size_t grain =
            std::max(parallel::grain_for(nw, parallel::kChunks), kMinGrain);
        uint64_t *const o = out.data();
        parallel::for_chunks(nw, grain, [&](size_t q0, size_t q1) {
          const size_t b0 = 64 * q0, b1 = std::min(n, 64 * q1);
          for (size_t k = b0 / d; k * d < b1; ++k) {
            const uint64_t u = word(k);
            // Bits LO .. HI - 1 of the view, this chunk's part of word K's.
            const size_t lo = std::max(k * d, b0), hi = std::min(k * d + d, b1);
            const size_t len = hi - lo, s = lo % 64;
            uint64_t x = u >> (lo - k * d);
            if (len < 64) x &= (uint64_t(1) << len) - 1;
            o[lo / 64] |= x << s;
            if (s + len > 64) o[lo / 64 + 1] |= x >> (64 - s);
          }
        });
      }
      return out;
    };
    return g;
  }
};

// An expression's values (Domain::public_expr, expr_value, expr_advice):
// by the host emitter, or, for a PROGRAM in characteristic 2, by its
// word-level program (bit_eval.h), which keeps its packed bits under the
// node KEY_OFFSET past its own (the bit view of a value stored as words).
template <class F>
struct ExprRecipe final : RecipeKind<F, ExprRecipe<F>> {
  ExprPtr<F> e;
  bool program = false;
  size_t key_offset = 0;
  template <class A>
  void io(A &a) {
    a(e, program, key_offset);
  }
  // The program (null without one), compiled once.
  std::shared_ptr<const BitProgram<F>> compiled(const RecipeEnv &env) const {
    if constexpr (F::kCharacteristicTwo) {
      if (program && !tried_) {
        prog_ = BitProgram<F>::compile(*this->f, e, *env.graph);
        tried_ = true;
      }
      return prog_;
    } else {
      (void)env;
      return nullptr;
    }
  }
  NodeGen<F> gen(const RecipeEnv &env) const override {
    NodeGen<F> g;
    g.eval = [r = recipe_self(*this)](const ValueReader &v) {
      return eval_expr(r->e, v);
    };
    if constexpr (F::kCharacteristicTwo) {
      if (auto prog = compiled(env)) {
        const size_t key = env.id + key_offset;
        g.eval = [prog, key](const ValueReader &v) {
          return prog->run(v, key);
        };
        return g;
      }
    }
    keep_views(e);
    return g;
  }
  WordSource<F> word_source(const RecipeEnv &env) const override {
    if constexpr (F::kCharacteristicTwo) {
      if (auto prog = compiled(env)) {
        const size_t key = env.id + key_offset;
        return std::function<const std::vector<uint64_t> &(
            const ValueReader &)>(
            [prog, key](const ValueReader &v) -> const std::vector<uint64_t> & {
              prog->run_packed(v, key);
              return *v.packed_bits.find(key);
            });
      }
    }
    return gen(env).eval;
  }

 private:
  mutable std::shared_ptr<const BitProgram<F>> prog_;
  mutable bool tried_ = false;
};

// The words of a Bit value of N bits stored as words (Domain::word_bits),
// from the bits INNER computes.
template <class F>
struct WordBitsRecipe final : RecipeKind<F, WordBitsRecipe<F>> {
  size_t n = 0;
  std::shared_ptr<const GenRecipe<F>> inner;
  template <class A>
  void io(A &a) {
    a(n);
    a.recipe(inner);
  }
  NodeGen<F> gen(const RecipeEnv &env) const override {
    NodeGen<F> g;
    const F *pf = this->f;
    const size_t n = this->n;
    g.bits = std::visit(
        [&](auto fn) { return word_bits_eval<F>(pf, std::move(fn), n); },
        inner->word_source(env));
    return g;
  }
};

// A pad copy (Domain::pad_copy): the map NAME with PARAMS and TYPE
// (PadMap::rebuild) of the pad PID, of field FS.
template <class F, class FS>
struct PadCopyRecipe final : RecipeKind<F, PadCopyRecipe<F, FS>> {
  std::string name;
  std::vector<uint8_t> params;
  Type type;
  size_t pid = 0;
  template <class A>
  void io(A &a) {
    a(name, params, type.base, type.degree, pid);
  }
  NodeGen<F> gen(const RecipeEnv &env) const override {
    const PadMap<FS, F> map = PadMap<FS, F>::rebuild(
        name, params, type, env.field<FS>(pid), *this->f);
    const size_t pid = this->pid;
    NodeGen<F> g;
    g.eval = [map, pid](const ValueReader &v) {
      // A map that draws reads the prover's random engine.
      if (map.randomized()) {
        if (v.rng == nullptr)
          throw std::logic_error("a pad copy that draws, without an engine");
        return map.draw(v.template get<FS>(pid), *v.rng);
      }
      return map(v.template get<FS>(pid));
    };
    return g;
  }
};

}  // namespace compiler

// The recipes of the declarations that take a lowering's closure as data
// (compiler::RecipeFn), defined after Domain.
template <class F, class T, class K, class... R>
struct AdviceRecipe;
template <class F, class K>
struct ListAdviceRecipe;
template <class F, class K, class... R>
struct PubRecipe;
template <class F, class K>
struct OutsideRecipe;
template <class F, class K, bool kBytes>
struct CodecRecipe;

namespace internal {
// assertion (system_core.h) in D's system.
template <class F, class Body, class... In>
std::invoke_result_t<Body, const In &...> assertion(const Domain<F> &D,
                                                     Body body,
                                                     const In &...in);
template <class F, class Fn, class... In>
Ref<F, Bit, Committed> step_priv(Domain<F> &D, const std::string &nm,
                                 const Shape &shape, const HostStep<F> &step,
                                 Fn expr, const In &...in);
}  // namespace internal

template <class F>
class Domain : public virtual DomainCore {
  template <class, class, class, class...>
  friend struct AdviceRecipe;
  template <class, class>
  friend struct ListAdviceRecipe;
  template <class, class, class...>
  friend struct PubRecipe;
  template <class, class>
  friend struct OutsideRecipe;

 public:
  using Elt = typename F::Elt;
  using Backend = CompilerBackend<F>;
  using CLogic = Logic<F, Backend>;
  using Wires = std::vector<size_t>;
  // The type of a bit-packed word (bit views, batch tables): the domain's
  // source subfield, GF(2^16) where bits are packed. This and type_of's
  // Subfield are where the one-subfield-per-domain assumption lives on the
  // API side.
  using PackedWord = Subfield<>;
  static_assert(is_subfield_v<PackedWord>, "a packed word is a Subfield value");

  // A predicate (assert_zero, assert_true) has an entry in both lists, at
  // its declaration's place (PRED, its index); compile keeps the entry of
  // its placement.
  struct CircuitDecl {
    std::string name;
    std::vector<size_t> reads;
    std::function<void(const CLogic &, const std::vector<Wires> &)> emit;
    long pred = -1;
    // A realization closure's recording entry point (the GKR export):
    // EMIT's calls in EMIT's order, reporting what it built (FamilyLog).
    std::function<void(const CLogic &, const std::vector<Wires> &, FamilyLog *)> record =
        nullptr;
  };
  struct AffineDecl {
    std::string name;
    Lin<F> e;
    long pred = -1;
  };
  struct PredDecl {
    std::string name;
    ExprPtr<F> e;
    bool truth = false;  // assert_true: e = 1
    std::shared_ptr<Placement> pin;
  };
  struct QuadDecl {
    size_t a, b, c;
  };
  // A merged batch (merge_batch): its name and its predicates' pins.
  struct MergeDecl {
    std::string name;
    std::vector<const Placement *> preds;
  };
  // A batched relation: its operands and skip width, which the domain's
  // compiler makes a kernel of (BatchKernel, under the protocol hash).
  struct BatchDecl {
    std::string name;
    std::vector<size_t> tables;
    std::shared_ptr<const compiler::BatchOperands<F>> ops;  // null: none
    unsigned width = 0;
    std::string missing;  // why there is no realization (compile error)
  };

  // The domain NM of index IDX of system SYS over the nodes G, its field F
  // of index FIELD_ID in the system's field set.
  Domain(Graph *g, SystemCore *sys, const F *f, std::string nm, int idx,
         size_t field_index, bool sub, Space pr)
      : g_(g), sys_(sys), f_(f) {
    index = idx;
    name = std::move(nm);
    field_id = field_index;
    fobj = f;
    ftag = field_tag<F>();
    has_subfield = sub;
    prime = pr;
  }

  const F &field() const { return *f_; }
  // The measured cost rates of the domain's profile (placement.h); none
  // (unmeasured) for a domain without a profile.
  virtual const compiler::PlacementRates &rates() const {
    static const compiler::PlacementRates kNone;
    return kNone;
  }

  // The domain's lookup-table cap (RangePolicy::max_table): its range
  // requests and public tables may use tables of up to T rows. 0 (the
  // default) keeps the policy's.
  Domain &max_table(Bound T) {
    max_table_ = T;
    return *this;
  }
  Bound max_table() const { return max_table_; }

  // A slot of a record generator (System::advice_record): a value of this
  // domain, of type T and shape SHAPE, that the record's closure fills; NAT
  // slots receive canonical integers.
  template <class T, bool kNatSlot>
  struct Slot {
    Domain *d;
    std::string name;
    Shape shape;
    using field_type = F;
    using type_tag = T;
    static constexpr bool kNat = kNatSlot;
    // What the record's closure fills for this slot.
    using Out = std::conditional_t<kNatSlot, std::vector<NatInt>,
                                   std::vector<Elt>>;
    using Handle = Ref<F, T, Committed>;
  };
  template <class T>
  Slot<T, false> slot(T, std::string nm, Shape shape) {
    static_assert(is_value_type_v<T>,
                  "slot: the type is Bit, Subfield or Field");
    return Slot<T, false>{this, std::move(nm), std::move(shape)};
  }
  template <class T>
  Slot<T, true> nat_slot(T, std::string nm, Shape shape) {
    static_assert(is_value_type_v<T>,
                  "nat_slot: the type is Bit, Subfield or Field");
    static_assert(!F::kCharacteristicTwo,
                  "nat_slot: canonical integers exist in odd characteristic "
                  "only");
    return Slot<T, true>{this, std::move(nm), std::move(shape)};
  }
  // Declares slot S of a record whose closure runs once per proof (EVAL
  // returns this slot's value from the record's outputs).
  template <class T, bool kNatSlot>
  Ref<F, T, Committed> add_record_slot(
      const Slot<T, kNatSlot> &s, std::vector<size_t> deps,
      std::function<std::vector<Elt>(const ValueReader &)> eval) {
    if constexpr (is_bit_v<T> && F::kCharacteristicTwo) {
      if (word_stored(s.shape.size(), deps, MaskedBy{}))
        return word_bits(s.name, s.shape, std::move(deps), std::move(eval));
    }
    Node nd = base(Kind::kAdvice, s.name, type_in<F, T>(), s.shape);
    nd.deps = std::move(deps);
    NodeGen<F> gen;
    gen.eval = std::move(eval);
    return ref<T, Committed>(add_node(std::move(nd), std::move(gen)), s.shape);
  }

  // The canonical integers of X, each converted to I, or a run-time error
  // naming LABEL and dependency K, raised after the whole conversion (ct.h:
  // no branch on a coordinate, and the error does not name one).
  template <class I, class G>
  static std::vector<I> integers(const G &g,
                                 const std::vector<typename G::Elt> &x,
                                 const std::string &label, size_t k) {
    std::vector<I> out(x.size());
    uint64_t ok = 1;
    for (size_t i = 0; i < x.size(); ++i)
      out[i] = static_cast<I>(nat_of_ct(g, x[i], ok));
    if (!ok)
      throw std::runtime_error("advice '" + label + "': dependency " +
                               std::to_string(k) +
                               " has a coordinate outside the prime field");
    return out;
  }
  // The element of F of each integer of OUT, each below p; the check runs
  // once, after the conversion. A p beyond 128 bits (F_p256) exceeds every
  // NatInt, so only a narrower p is compared (a public choice).
  template <class I>
  static std::vector<Elt> elements(const F &f, const Bound &p,
                                   const std::vector<I> &out,
                                   const std::string &label) {
    std::vector<Elt> y(out.size());
    uint64_t ok = 1;
    const bool wide = !p.fits128();
    const NatInt pn = wide ? NatInt(0) : static_cast<NatInt>(p);
    for (size_t i = 0; i < out.size(); ++i) {
      const uint64_t below = wide ? 1 : ct::lt128(NatInt(out[i]), pn);
      ok &= below;
      // An integer at or above p converts as 0 (of_scalar may refuse it).
      y[i] = elt_of_nat(f, NatInt(out[i]) & ct::mask128(below));
    }
    if (!ok)
      throw std::runtime_error("advice '" + label +
                               "': an output is not below p");
    return y;
  }

  // ------------------------------------------------------------ values
  // The value forms, named at the root scope (sc[D].priv(...) names them in
  // the scope sc):
  //   priv(T{}, nm, shape)                       chosen by the prover;
  //   priv(T{}, nm, shape, depends_on(y...), fn) computed by the prover as
  //                                              fn(y...) (Scope::priv_in);
  //   pub(T{}, nm, shape[, codec])               a statement value;
  //   pub(T{}, nm, shape, depends_on(y...), fn_id, fn)
  //                                              computed by both parties
  //                                              from public values;
  //   pub_bytes(nm, n[, codec])                  a byte-string statement,
  //                                              which only a computed pub
  //                                              (or a priv) reads;
  //   constant(nm, values)                       fixed by the system;
  //   challenge([label[, Subfield{}][, n][, depends_on(...)]])
  //                                              verifier randomness of the
  //                                              field or its designated
  //                                              subfield.
  // T is Bit{}, Subfield{}, Subfield<GF<d>>{} or Field{}.
  template <class T, class... A>
  Ref<F, T, Committed> priv(T t, const std::string &nm, A &&...a) {
    return ScopedDomain<F>(*this, root()).priv(t, nm, std::forward<A>(a)...);
  }
  // The value forms without a name: each is named after its node (priv<k> or
  // pub<k> for node k), and a public computation without a function id is
  // identified as "pub".
  template <class T>
  Ref<F, T, Committed> priv(T t, Shape shape) {
    return priv(t, auto_name("priv"), std::move(shape));
  }
  template <class T, class... R, class Fn>
  Ref<F, T, Committed> priv(T t, Shape shape, Deps<R...> deps, Fn fn) {
    return priv(t, auto_name("priv"), std::move(shape), std::move(deps),
                std::move(fn));
  }
  template <class T>
  Ref<F, T, Public> pub(T t, Shape shape) {
    return pub(t, auto_name("pub"), std::move(shape));
  }
  template <class T, class... R, class Fn>
  Ref<F, T, Public> pub(T t, Shape shape, Deps<R...> deps, Fn fn) {
    return pub(t, auto_name("pub"), std::move(shape), std::move(deps),
               computes("pub"), std::move(fn));
  }
  // A member of a Witness struct (relation.h), committed under its name,
  // its shape from its type: priv(m) commits bytes and bools as Bit and
  // field elements as Field; priv(T{}, m) as type T (relation.h lists the
  // conversions).
  template <class M>
  auto priv(const In<M> &m);
  template <class T, class M>
  Ref<F, T, Committed> priv(T t, const In<M> &m);
  // Whether X is an expression argument of priv(e): an expression or an
  // affine expression of this domain's field, not a handle.
  template <class X, class = void>
  struct ExprArg : std::false_type {};
  template <class X>
  struct ExprArg<X, std::enable_if_t<kIsPoly<X>>>
      : std::bool_constant<!IsRef<std::decay_t<X>>::value &&
                           std::is_same_v<PolyField<X>, F>> {};
  template <class X>
  static constexpr bool kIsExprArg = ExprArg<X>::value;
  // priv(e), priv(nm, e) for an expression E of this domain's field: a
  // private value y of E's shape and type whose honest witness is E's
  // value (the compiler evaluates E), constrained by assert_equal(y, e),
  // placed as any other predicate. Unlike priv(m) for a Witness member,
  // which leaves the prover free, it adds the equality. Its phase is the
  // largest among E's leaves. PLACEMENT, unless kAuto, pins the equality
  // (Predicate::pin). Defined in predicates.h.
  template <class X, class = std::enable_if_t<kIsExprArg<X>>>
  Ref<F, PolyType<X>, Committed> priv(const X &e);
  template <class X, class = std::enable_if_t<kIsExprArg<X>>>
  Ref<F, PolyType<X>, Committed> priv(const std::string &nm, const X &e,
                                      Placement placement = Placement::kAuto);
  // priv(nm, e) whose honest witness STEP computes (HostStep), in
  // characteristic 2 where E and STEP's base have word-level programs;
  // E's program otherwise. The same value, node and predicate.
  Ref<F, Bit, Committed> priv(const std::string &nm, const Expr<F, Bit> &e,
                              const HostStep<F> &step,
                              Placement placement = Placement::kAuto);
  // copy_of(x), copy_of(nm, x) for a Bit value X of another field: this
  // domain's private Bit copy y of X's shape, filled by copying the bits,
  // and the cross-field assert_equal(y, x), this domain's side first (the
  // MAC names its members in that order); returns y. x.to(D) is the same
  // copy with the equality x's side first. NM names the copy (unnamed:
  // priv<k>). Defined in predicates.h.
  template <class G, class T, class P>
  Ref<F, Bit, Committed> copy_of(const Ref<G, T, P> &x);
  template <class G, class T, class P>
  Ref<F, Bit, Committed> copy_of(const std::string &nm, const Ref<G, T, P> &x);
  // A handle is a value already: priv(x) would only copy it under an
  // equality. Within a domain read x itself; across domains, x.to(D) or
  // D.copy_of(x).
  template <class G, class T, class P>
  void priv(const Ref<G, T, P> &x) = delete;
  template <class G, class T, class P>
  void priv(const std::string &nm, const Ref<G, T, P> &x) = delete;
  template <class T, class... A>
  Ref<F, T, Public> pub(T t, const std::string &nm, A &&...a) {
    return ScopedDomain<F>(*this, root()).pub(t, nm, std::forward<A>(a)...);
  }
  template <class... A>
  Ref<F, Bytes, Public> pub_bytes(const std::string &nm, A &&...a) {
    return ScopedDomain<F>(*this, root()).pub_bytes(nm, std::forward<A>(a)...);
  }
  Ref<F, Field, Public> constant(const std::string &nm, std::vector<Elt> v) {
    return ScopedDomain<F>(*this, root()).constant(nm, std::move(v));
  }
  template <class... A>
  Ref<F, Field, Public> challenge(A &&...a) {
    return ScopedDomain<F>(*this, root()).challenge(std::forward<A>(a)...);
  }
  // challenge_outside(label, reads, in_u): a challenge uniform in F minus
  // the set U whose membership test IN_U builds from the public values
  // READS (challenge_outside_in).
  template <class In>
  Ref<F, Field, Public> challenge_outside(std::string label,
                                          std::vector<size_t> reads,
                                          In in_u) {
    return ScopedDomain<F>(*this, root())
        .challenge_outside(std::move(label), std::move(reads),
                           std::move(in_u));
  }

  // An affine view: no storage, no message; its relation is part of the
  // system. Its phase is the largest among what it reads.
  //
  // derive(Bit{}, ...) is a derived Bit: the core adds the circuit check
  // x (x - 1) = 0 on each coordinate (so the view must be circuit-readable),
  // and the value is a Bit wherever a Bit is read (the MAC equality, the
  // selection's stream). Without a tag the view is Field.
  Ref<F, Field, Committed> derive(std::string nm, const Lin<F> &e) {
    return derive(Field{}, std::move(nm), e);
  }
  template <class T>
  Ref<F, T, Committed> derive(T, std::string nm, const Lin<F> &e) {
    static_assert(is_field_v<T> || is_bit_v<T>,
                  "derive: a derived value is Field, or Bit with a Boolean "
                  "check");
    return derived<T>(std::move(nm), e, is_bit_v<T> ? kCheckedBit : kPlain);
  }
  // An uncommitted Bit whose 0/1-ness is the caller's responsibility (an
  // argument outside this system shows it, as MemoryShuffle.sound does for
  // ML-DSA's decoded c): no check is added, and the compile report lists it.
  Ref<F, Bit, Committed> bit_from_unchecked(std::string nm, const Lin<F> &e) {
    return derived<Bit>(std::move(nm), e, kUncheckedBit);
  }
  // A handle is read as its affine expression (a handle is also an
  // Expr, which the overload below takes).
  template <class T, class P>
  Ref<F, Bit, Committed> bit_from_unchecked(std::string nm,
                                            const Ref<F, T, P> &e) {
    return bit_from_unchecked(std::move(nm), Lin<F>(e));
  }
  // The same over any expression (expr.h), such as ML-DSA's c_enc^2 +
  // c_enc. It has no committed coordinate: a circuit reads it, emitting the
  // expression in place, and an affine row cannot (CircuitOnly). Generators
  // read its value, which the host computes with the same emitter.
  template <class T>
  Ref<F, Bit, CircuitOnly> bit_from_unchecked(std::string nm,
                                              const Expr<F, T> &x) {
    const ExprPtr<F> e = x.node;
    if (e->f != f_) fail("bit_from_unchecked '" + nm + "': another field");
    if (e->structured)
      fail("bit_from_unchecked '" + nm + "': the expression applies the "
           "operator '" + e->structured_op + "', which a circuit cannot "
           "expand");
    const Shape shape(e->dims());
    Node nd = base(Kind::kDerived, std::move(nm), Bit{}, shape);
    nd.deps = expr_deps(e);
    if (!in_witness_pass()) {
      describe_expr<F>(
          e, [this](const Lin<F> &l) { return describe_lin(l); },
          nd.set_extras().descr);
      put_u64(nd.set_extras().descr, kUncheckedBit);
    }
    NodeGen<F> gen;
    keep_views(e);
    gen.eval = [e](const ValueReader &v) {
      return eval_expr(e, v);
    };
    const size_t id = add_node(std::move(nd), std::move(gen));
    set_def(id, ExprDef<F>{e});
    unchecked_bits_.push_back(id);
    return ref<Bit, CircuitOnly>(id, shape);
  }
  // Whether node ID is defined by a non-affine expression (no affine row
  // reads it).
  bool circuit_only(size_t id) const { return exprs_.count(id) != 0; }

  // Value ID's definition, null when it has none.
  const ValueDef<F> *def(size_t id) const {
    auto it = defs_.find(id);
    return it == defs_.end() ? nullptr : &it->second;
  }
  // The affine form of a definition: an affine combination itself, a
  // wiring the sum over its sources of Gather(source)(source); none for an
  // expression.
  std::optional<Lin<F>> as_lin(const ValueDef<F> &d) const {
    return std::visit(
        [&](const auto &x) -> std::optional<Lin<F>> {
          using T = std::decay_t<decltype(x)>;
          if constexpr (std::is_same_v<T, Affine<F>>) {
            return x.lin;
          } else if constexpr (std::is_same_v<T, Wiring>) {
            return wiring_lin(x.srcs);
          } else {
            return std::nullopt;
          }
        },
        d);
  }

  // A range request: every coordinate of V is below N.
  // assert_range(v, n) establishes N = n; assert_range(v, n, MaxBound{m}) some N with
  // n <= N <= m, which the range lowering selects. The honest value is
  // below n in both forms.
  RangeHandle<F> assert_range(const Lin<F> &v, Bound n, std::string nm = "") {
    return add_request(v, n, n, false, std::move(nm));
  }
  RangeHandle<F> assert_range(const Lin<F> &v, Bound n, MaxBound m,
                         std::string nm = "") {
    return add_request(v, n, m.m, true, std::move(nm));
  }
  // assert_range(v, n, Slack{}): m is derived at compile (RangeRequest::
  // slack).
  RangeHandle<F> assert_range(const Lin<F> &v, Bound n, Slack,
                              std::string nm = "") {
    RangeHandle<F> h = add_request(v, n, n, false, std::move(nm));
    if (!witness_pass()) requests_.back().slack = true;
    return h;
  }
  // A request realized by one direct lookup (RangeRequest::direct_only):
  // V lies below the rows N of a table, n <= N <= m. A lowering whose
  // certificates read the request as a lookup of V itself asks for it
  // (assert_mod's one-digit quotient, mod.h).
  RangeHandle<F> assert_range_direct(const Lin<F> &v, Bound n, MaxBound m,
                                     std::string nm) {
    RangeHandle<F> h = add_request(v, n, m.m, true, std::move(nm));
    if (!witness_pass()) requests_.back().direct_only = true;
    return h;
  }
  // A request that interval propagation must establish (kImplied): the
  // integer interval of V, from its terms' proven bounds and constants,
  // lies in [0, N) for some n <= N <= m. The planner searches the terms'
  // realizations for it, and compile fails when none admits it (the MAC's
  // no-wrap condition).
  RangeHandle<F> assert_range_implied(const Lin<F> &v, Bound n, MaxBound m,
                                 std::string nm) {
    RangeHandle<F> h = add_request(v, n, m.m, true, std::move(nm));
    if (!witness_pass()) requests_.back().implied_only = true;
    return h;
  }

  // The affine constraint e = 0, one row per coordinate.
  void affine(std::string nm, const Lin<F> &e) {
    if (witness_pass()) return;
    affine_.push_back(AffineDecl{std::move(nm), e});
  }

  // A constant of this domain's field that stands alone, with no other
  // operand to take a field from (an operand of +, -, *, the gates, the
  // comparisons or mux lifts its plain C++ constants itself): VALUES
  // (integers below the characteristic in absolute value, or field
  // elements) in SHAPE (rank 1 by default). An expression, never committed;
  // its values enter each predicate's description, as every constant's do.
  // constant(Bit{}, values) is a Bit constant, its values 0 or 1. VALUES
  // is a std::vector of integers or elements, or a std::array or C array of
  // integers of any rank (its shape, unless SHAPE is given). In
  // characteristic 2 an integer constant is 0 or 1, a Bit.
  template <class K>
  auto constant(const K &values, Shape shape = Shape()) const {
    if constexpr (is_bit_v<expr_internal::LiftType<F, K>>) {
      return constant(Bit{}, values, std::move(shape));
    } else {
      return Expr<F, Field>(
          expr_internal::lift_array(*f_, values, shape.dims));
    }
  }
  template <class K>
  Expr<F, Bit> constant(Bit, const K &values, Shape shape = Shape()) const {
    return Expr<F, Bit>(
        expr_internal::lift_bits(*f_, values, shape.dims, "constant"));
  }

  // E = 0 at every coordinate, for any expression (expr.h). The domain
  // places it when it compiles (Placement): affine rows when E is affine
  // (a constraint that reads a structured operator must be), otherwise the
  // cheapest admissible target by the profile's rates (placement.h):
  // quadratic triples for a b - c on committed phase-0 Field cells, a field
  // batch for a degree-2 polynomial in relatively packed subfield cells, or
  // the circuit. pin() on the returned predicate fixes the placement.
  template <class T>
  Predicate assert_zero(std::string nm, const Expr<F, T> &e) {
    return add_predicate(std::move(nm), e.node, false);
  }
  // B = 1 at every coordinate of the Bit expression B (Logic::assert1 in a
  // circuit, the row 1 - b = 0 when B is affine).
  Predicate assert_true(std::string nm, const Expr<F, Bit> &b) {
    return add_predicate(std::move(nm), b.node, true);
  }
  const std::vector<PredDecl> &predicates() const { return preds_; }
  // Fixes where the Boolean checks of this domain's phase-0 Bit cells go,
  // in place of the placement rule: kQuadratic (b b = b, without relative
  // packing), kCircuit, or kBatch (one field batch, under relative packing
  // in odd characteristic). kAuto restores the rule.
  void pin_bit_checks(Placement where) {
    if (where == Placement::kAffine)
      fail("domain " + name + ": a Boolean check is not affine");
    bit_pin_ = where;
  }

  // Elementwise a * b = c on committed phase-0 variables. Quadratic rows
  // read ambient coordinates, which only Field cells have: relative packing
  // gives a Subfield or Bit cell none of its own, so their products are
  // circuit constraints.
  template <class A, class B, class C>
  void quadratic(A, B, C) {
    static_assert(kTypeError<A, B, C>,
                  "quadratic: a triple reads Field cells (Ref<F, Field, "
                  "Committed>); write a product of Bit or Subfield values as "
                  "a circuit constraint");
  }
  void quadratic(Ref<F, Field, Committed> a, Ref<F, Field, Committed> b,
                 Ref<F, Field, Committed> c) {
    check(a.n == b.n && b.n == c.n, "quadratic: length mismatch");
    quads_.push_back(QuadDecl{a.id, b.id, c.id});
  }

  // The words that the computed Bit value V is committed as when it is
  // stored as words (V is their bit view), or none: a bit view of some of
  // the words (bits(nm, words, select)) is then read without the others.
  std::optional<Ref<F, Subfield<>, Committed>> words_of(
      const Ref<F, Bit, Committed> &v) const {
    const Node &n = g_->nodes.at(v.id);
    if (n.kind != Kind::kBitView || n.deps.size() != 1) return std::nullopt;
    const Node &w = g_->nodes.at(n.deps[0]);
    if (w.type.base != Base::kSubfield || w.type.degree != 0 ||
        16 * w.n != v.n)
      return std::nullopt;
    return ref<Subfield<>, Committed>(n.deps[0], Shape(w.n));
  }

  // A bit view: the canonical bits of the phase-0 Subfield words SELECT of
  // WORDS (every word by default), d per word for words of GF(2^d), bit j
  // of a word as the coefficient of the subfield's basis element j
  // (SubfieldInfo; beta_j for the designated subfield). It allocates no
  // second witness: each viewed word's d wires alias the committed word,
  // whose bits the packing tree's bit stage decodes. Circuits and affine
  // rows read it (its bits are packed coordinates of the bit node). The
  // words may lie in any node on the path from the bit node up, below K: a
  // word above the bit node's parent is decoded through the nodes between
  // (ComposedBits, tree_zk.h), and its view still holds its canonical bits.
  template <class W, class... Rest>
  Ref<F, Bit, Committed> bits(std::string, W, Rest...) {
    static_assert(kTypeError<W>,
                  "bits: a bit view reads committed Subfield words "
                  "(Ref<F, Subfield<S>, Committed>)");
    return {};
  }
  template <class Sb>
  Ref<F, Bit, Committed> bits(std::string nm,
                              Ref<F, Subfield<Sb>, Committed> words) {
    return bits_of(std::move(nm), words, compiler::WordSelect{words.n, {}});
  }
  template <class Sb>
  Ref<F, Bit, Committed> bits(std::string nm,
                              Ref<F, Subfield<Sb>, Committed> words,
                              std::vector<size_t> select) {
    for (size_t y : select) check(y < words.n, "bit view: word index");
    return bits_of(std::move(nm), words,
                   compiler::WordSelect{0, std::move(select)});
  }
  // The bit view of the words SELECT of WORDS.
  template <class Sb>
  Ref<F, Bit, Committed> bits_of(std::string nm,
                                 Ref<F, Subfield<Sb>, Committed> words,
                                 compiler::WordSelect select) {
    static_assert(F::kCharacteristicTwo || kTypeError<Sb>,
                  "bits: a bit view reads words of a binary field; bits of "
                  "words exist in characteristic 2");
    const size_t d =
        subfield_degree<F>(g_->nodes.at(words.id).type.degree);
    if (d > 64) fail("bit view '" + nm + "': words above 64 bits");
    Node nd = base(Kind::kBitView, std::move(nm), Bit{}, d * select.size());
    nd.deps = {words.id};
    if (!in_witness_pass()) {
      put_u64(nd.set_extras().descr, select.size());
      for (size_t k = 0; k < select.size(); ++k)
        put_u64(nd.set_extras().descr, select[k]);
    }
    auto r = std::make_shared<compiler::BitsRecipe<F>>();
    r->f = f_;
    r->wid = words.id;
    r->d = d;
    r->select = select;
    const size_t id = add_recipe(std::move(nd), std::move(r));
    views_[id] = std::move(select);
    return ref<Bit, Committed>(id, d * views_[id].size());
  }

  // A batched relation (batch.h): for every instance, the relation's
  // polynomial of the operands MAP reads from TABLES (phase-0 Subfield
  // tables of this domain, words concatenated in order) is zero, proved by
  // the masked skip with skip WIDTH. The operand map picks the realization:
  //   - a BitOperandMap<F, R, W> reads the bits of GF(2^W) words
  //     (characteristic 2), and the relation is a tag R (SkipChi{}) with
  //     coefficients in GF(2); the first round is bit-sliced;
  //   - a FieldOperandMap reads field elements (any characteristic), and
  //     the relation is a FieldRelation; the first round is evaluated in F.
  template <class Rel, class Map>
  void batch(std::string nm,
             std::vector<Ref<F, Subfield<>, Committed>> tables, Rel rel,
             std::shared_ptr<const Map> map,
             unsigned width = default_batch_width<Map>()) {
    batch<Designated, Rel, Map>(std::move(nm), std::move(tables),
                                std::move(rel), std::move(map), width);
  }
  template <class Sb, class Rel, class Map>
  void batch(std::string nm,
             std::vector<Ref<F, Subfield<Sb>, Committed>> tables, Rel rel,
             std::shared_ptr<const Map> map,
             unsigned width = default_batch_width<Map>()) {
    if constexpr (std::is_base_of_v<compiler::FieldOperandMap<F>, Map>) {
      static_assert(std::is_same_v<Rel, compiler::FieldRelation<F>>,
                    "a batch over a FieldOperandMap takes a FieldRelation");
      batch(std::move(nm), std::move(tables),
            std::vector<compiler::FieldBatchPart<F>>{
                compiler::FieldBatchPart<F>{std::move(rel), std::move(map)}},
            width);
    } else {
      if (witness_pass()) return;
      batches_.push_back(
          batch_decl(rel, std::move(nm), std::move(tables), map, width));
    }
  }
  // Several relations on field-element operands with the same instances
  // and skip width, merged into one zerocheck of Q_1 + gamma Q_2 + ...;
  // MAP i reads its part of TABLES (the parts' words concatenated in order).
  void batch(std::string nm, std::vector<Ref<F, Subfield<>, Committed>> tables,
             std::vector<compiler::FieldBatchPart<F>> parts,
             unsigned width = 4) {
    batch<Designated>(std::move(nm), std::move(tables), std::move(parts),
                      width);
  }
  template <class Sb>
  void batch(std::string nm,
             std::vector<Ref<F, Subfield<Sb>, Committed>> tables,
             std::vector<compiler::FieldBatchPart<F>> parts,
             unsigned width = 4) {
    if (witness_pass()) return;
    BatchDecl b{std::move(nm), {}, nullptr, width, ""};
    for (const auto &t : tables) b.tables.push_back(t.id);
    const size_t d = subfield_degree<F>(type_in<F, Subfield<Sb>>().degree);
    b.missing = compiler::field_batch_error(*f_, parts, width);
    if (b.missing.empty())
      b.ops = compiler::field_batch_operands(*f_, std::move(parts), d);
    batches_.push_back(std::move(b));
  }
  // Several relations on bit operands (characteristic 2) with the same
  // instances, merged into one zerocheck of Q_1 + gamma Q_2 + ... (batch.h,
  // MergedOperands); part i (compiler::bit_batch_part) reads its part of
  // TABLES (the parts' words concatenated in order; a table may recur).
  void batch(std::string nm, std::vector<Ref<F, Subfield<>, Committed>> tables,
             std::vector<compiler::BitBatchPart<F>> parts,
             unsigned width = 16) {
    batch<Designated>(std::move(nm), std::move(tables), std::move(parts),
                      width);
  }
  template <class Sb>
  void batch(std::string nm,
             std::vector<Ref<F, Subfield<Sb>, Committed>> tables,
             std::vector<compiler::BitBatchPart<F>> parts,
             unsigned width = 16) {
    if (witness_pass()) return;
    BatchDecl b{std::move(nm), {}, nullptr, width, ""};
    for (const auto &t : tables) b.tables.push_back(t.id);
    if constexpr (F::kCharacteristicTwo)
      b.ops = compiler::merged_bit_batch_operands(*f_, parts, width,
                                                  b.missing);
    else
      b.missing = "bit operands exist in characteristic 2";
    batches_.push_back(std::move(b));
  }
  // The predicates PREDS of this domain, each of a batched form, with the
  // same coordinates and the same operand class, merged into one batch NM:
  // one zerocheck of Q_1 + gamma Q_2 + ... over their operands side by side
  // (batch.h, MergedOperands), in declaration order. Each is pinned to a
  // batch.
  // TODO: profile merging, and decide whether the compiler should ever
  // merge. On three bit relations of 4096 lanes the merged batch proved
  // about 28% slower and verified about 45% slower than three separate
  // batches, for a 2% smaller proof; no program merges today.
  void merge_batch(std::string nm, const std::vector<Predicate> &preds) {
    if (witness_pass()) return;
    MergeDecl m{std::move(nm), {}};
    for (const auto &p : preds) {
      if (p.key() == nullptr)
        fail("merge_batch '" + m.name + "': a predicate without a placement");
      p.pin(Placement::kBatch);
      m.preds.push_back(p.key());
    }
    merges_.push_back(std::move(m));
  }
  // The default skip width: 16 for bit operands, 4 for field operands.
  template <class Map>
  static constexpr unsigned default_batch_width() {
    return std::is_base_of_v<compiler::FieldOperandMap<F>, Map> ? 4 : 16;
  }
  // A bit-operand batch's declaration.
  template <class R, class Map, class Sb>
  BatchDecl batch_decl(R, std::string nm,
                       std::vector<Ref<F, Subfield<Sb>, Committed>> tables,
                       std::shared_ptr<const Map> map, unsigned width) {
    BatchDecl b{std::move(nm), {}, nullptr, width, ""};
    for (const auto &t : tables) b.tables.push_back(t.id);
    if constexpr (F::kCharacteristicTwo) {
      constexpr size_t W = Map::kWordBits;
      static_assert(std::is_base_of_v<compiler::BitOperandMap<F, R, W>, Map>,
                    "a bit-operand batch takes a BitOperandMap<F, R, W>");
      b.missing = compiler::relation_error<R>(width);
      if (b.missing.empty())
        b.ops = compiler::bit_batch_operands(
            *f_,
            std::static_pointer_cast<const compiler::BitOperandMap<F, R, W>>(
                map),
            width);
    } else {
      static_assert(kTypeError<R, Map>,
                    "batch: a relation tag reads bit operands, which exist in "
                    "characteristic 2; in an odd-characteristic domain, "
                    "declare the relation as a FieldRelation over a "
                    "FieldOperandMap");
    }
    return b;
  }

  size_t wire(const ViewSource &src) override {
    const size_t id =
        wiring("view" + std::to_string(g_->nodes.size()), src).id;
    g_->nodes.at(id).auto_view = true;
    return id;
  }

  // Each predicate's name and its degree in each challenge it reads
  // (challenge_degrees), which compile() sums into degree bounds.
  std::vector<std::pair<std::string, std::vector<std::pair<size_t, size_t>>>>
  predicate_degrees() const override {
    std::vector<std::pair<std::string, std::vector<std::pair<size_t, size_t>>>>
        out;
    for (const auto &p : preds_)
      out.push_back({p.name, challenge_degrees(p.e, g_->nodes)});
    return out;
  }

  std::vector<std::pair<std::string, std::vector<size_t>>> constraint_reads()
      const override {
    std::vector<std::pair<std::string, std::vector<size_t>>> out;
    for (const auto &c : circuits_) out.push_back({c.name, c.reads});
    for (const auto &a : affine_)
      if (a.pred < 0) out.push_back({a.name, a.e.deps()});
    for (const auto &q : quads_) out.push_back({"quadratic", {q.a, q.b, q.c}});
    for (const auto &b : batches_) out.push_back({b.name, b.tables});
    return out;
  }
  // Why the link in the exponent (compiler/mac.h's link) cannot take the
  // value ID out of the domain's commitment, or "": a constraint that needs
  // a cell reads it, directly or through the derived and bound views over
  // it: a declared affine constraint, a quadratic triple, a batched
  // relation's table, a range request that is looked up, or a bit view. A
  // predicate (assert_zero) and a circuit can read an uncommitted input: the
  // placement rule sends a predicate that reads one to the circuit.
  std::string link_obstacle(size_t id) const {
    std::map<size_t, bool> memo;
    std::function<bool(size_t)> reads = [&](size_t x) -> bool {
      if (x == id) return true;
      auto m = memo.find(x);
      if (m != memo.end()) return m->second;
      memo[x] = false;
      bool r = false;
      const auto b = bound_.find(x);
      const auto l = lins_.find(x);
      const Lin<F> *e = b != bound_.end() ? &b->second
                        : l != lins_.end() ? &l->second
                                           : nullptr;
      if (e != nullptr)
        for (const auto &t : e->terms) r = r || reads(t.node);
      memo[x] = r;
      return r;
    };
    auto any = [&](const std::vector<size_t> &xs) {
      for (size_t x : xs)
        if (reads(x)) return true;
      return false;
    };
    if (bound_.count(id) != 0) return "it is bound to a view of digits";
    // A bit view reads its words node (deps.at(0)), as in bindable_shape.
    for (const auto &[view, sel] : views_)
      if (view == id || reads(g_->nodes.at(view).deps.at(0)))
        return "a bit view reads it";
    for (const auto &a : affine_)
      if (a.pred < 0 && any(a.e.deps()))
        return "the affine constraint '" + a.name + "' reads it";
    for (const auto &q : quads_)
      if (any({q.a, q.b, q.c})) return "a quadratic triple reads it";
    for (const auto &b : batches_)
      if (any(b.tables)) return "the batched relation '" + b.name + "' reads it";
    for (const auto &r : requests_)
      if (!r.implied_only && any(r.v.deps()))
        return "the range request '" + r.name + "' stands on it";
    // A predicate that applies a structured operator (one a circuit cannot
    // expand) is an affine row; a convolution is lowered to rows over its
    // operands' cells.
    std::set<const ExprNode<F> *> seen;
    std::function<bool(const ExprNode<F> &)> has_conv =
        [&](const ExprNode<F> &e) -> bool {
      if (!seen.insert(&e).second) return false;
      if (e.op == ExprOp::kConv) return true;
      for (const auto &k : e.kids)
        if (has_conv(*k)) return true;
      return false;
    };
    for (const auto &p : preds_) {
      if (!p.e || !any(expr_deps(p.e))) continue;
      if (p.e->structured)
        return "the predicate '" + p.name + "' reads it through the "
               "structured operator '" + p.e->structured_op +
               "' (an affine row)";
      seen.clear();
      if (has_conv(*p.e))
        return "the predicate '" + p.name + "' reads it in a convolution";
    }
    // An assert_mod or integer equality not yet lowered: its rows read its
    // operands' cells.
    if (sys_ != nullptr)
      for (const auto &m : sys_->mods_) {
        if (m.domain != index || m.lowered) continue;
        const auto &d = *std::static_pointer_cast<const ModDecl<F>>(m.decl);
        if ((d.lhs.f != nullptr && any(d.lhs.deps())) ||
            (d.rhs.f != nullptr && any(d.rhs.deps())) ||
            (d.l && any(expr_deps(d.l))) || (d.r && any(expr_deps(d.r))))
          return "the modular relation '" + d.name + "' reads it";
      }
    return "";
  }
  // Why the system does not constrain the Bit value ID of this domain to
  // 0 or 1, or "". Constrained: a private value, an advice value or a pad
  // copy of type Bit (a cell with the core's Boolean check, or a late Bit
  // with the check on its view; in characteristic 2 a bit by its packing);
  // a derive(Bit{}) value (the circuit check); a bit view; a public value
  // (both parties check it); a wiring of such values and zeros. Not
  // constrained: a bit_from_unchecked value, an input of the link in the
  // exponent (the domain does not commit it), and a wiring that reads
  // one. The MAC equality asks this of its odd side (compiler/mac.h).
  std::string boolean_obstacle(size_t id) const {
    const Node &n = g_->nodes.at(id);
    if (n.type.base != Base::kBit) return "'" + n.name + "' is no Bit value";
    if (is_public(n.kind)) return "";
    if (const auto w = wiring_.find(id); w != wiring_.end()) {
      const std::vector<size_t> parts = w->second.nodes();
      for (size_t part : std::set<size_t>(parts.begin(), parts.end()))
        if (const std::string why = boolean_obstacle(part); !why.empty())
          return why;
      return "";
    }
    const auto in = [id](const std::vector<size_t> &xs) {
      return std::find(xs.begin(), xs.end(), id) != xs.end();
    };
    switch (n.kind) {
      case Kind::kPrivateInput:
      case Kind::kAdvice:
      case Kind::kPadCopy:
        if (link_ && link_->is_input(id))
          return "'" + n.name + "' is an input of the link in the exponent, "
                 "which domain " + name + " does not commit";
        return "";
      case Kind::kBitView:
        return "";
      case Kind::kDerived:
        if (in(checked_derived_)) return "";
        if (in(unchecked_bits_))
          return "'" + n.name + "' is an unchecked Bit (bit_from_unchecked)";
        return "'" + n.name + "' is a derived value without a Boolean check";
      default:
        return "'" + n.name + "' is no committed Bit value";
    }
  }
  std::vector<size_t> bound_ids() const override {
    std::vector<size_t> out;
    for (const auto &[id, v] : bound_) out.push_back(id);
    return out;
  }
  const RangeRealization *find_request(const std::string &nm,
                                       bool &lowered) const override {
    for (const auto &r : requests_)
      if (r.name == nm) {
        lowered = r.lowered;
        return &r.realization;
      }
    return nullptr;
  }
  size_t pending_requests() const override {
    size_t k = 0;
    for (const auto &r : requests_) k += r.lowered ? 0 : 1;
    return k;
  }
  // A range request as a quotient prices tables against it (mod.h): its
  // bounds, whether it is an interval or pending, and its table cap.
  struct RequestBound {
    Bound n = 0, m = 0;
    bool interval = false, pending = false;
    Bound max_table = 0;
  };
  void snapshot_quotient_tables() override {
    std::vector<RequestBound> t;
    for (const auto &r : requests_)
      if (!r.implied_only)
        t.push_back({r.n, r.m, r.interval, r.pending(), *r.max_table});
    quotient_tables_ = std::move(t);
  }
  // The requests snapshot_quotient_tables recorded, none before the first.
  const std::optional<std::vector<RequestBound>> &quotient_tables() const {
    return quotient_tables_;
  }

  // The requests and their realizations (after lowering).
  const std::vector<RangeRequest<F>> &requests() const { return requests_; }
  // The view a bound node is read through, and its report line.
  const std::map<size_t, Lin<F>> &bindings() const { return bound_; }
  // The affine expression of a derived node.
  const Lin<F> &lin(size_t id) const { return lins_.at(id); }
  // The coordinates a view node of this domain reads ((node, index), or
  // kZeroCoordinate), or null when ID is no view.
  const ViewSource *view_sources(size_t id) const {
    auto it = wiring_.find(id);
    return it == wiring_.end() ? nullptr : &it->second;
  }
  // A record that a public-table selection or lookup (lib/table.h) proves
  // equal to the image M(row) of some row of the table under its row map:
  // the handle NODE holds the record's coordinates [AT, AT + node's length)
  // of a record of WIDTH coordinates, records repeating every WIDTH
  // coordinates of NODE (a lookup's m records); LEAVES are the map's leaves
  // and BLOCKS the rows' column blocks (a public node and its width), in
  // column order; PRED is the predicate that proves it (the selection's
  // digest equation, the lookup's in). Interval propagation reads it
  // (compiler/range.h, table_hull): a recorded
  // coordinate lies in the hull of its column's public entries, which PRED
  // establishes (the derivations' interval source, IvlWhy::kTable).
  struct TableLeaf {
    size_t offset = 0, n = 0;
    bool ntt = false, natural = false;
    Elt psi{};
  };
  struct TableRecord {
    size_t node = SIZE_MAX, at = 0, width = 0;
    std::vector<TableLeaf> leaves;
    std::vector<std::pair<size_t, size_t>> blocks;
    std::string pred;
  };
  void note_table_record(TableRecord r) { table_records_.push_back(std::move(r)); }
  const std::vector<TableRecord> &table_records() const {
    return table_records_;
  }
  // B2 of a binding: X is no batch table, bit-view source or quadratic
  // operand, and is not bound yet.
  bool bindable_shape(size_t x) const {
    if (bound_.count(x)) return false;
    for (const auto &b : batches_)
      for (size_t t : b.tables)
        if (t == x) return false;
    for (const auto &[v, sel] : views_)
      if (g_->nodes.at(v).deps.at(0) == x) return false;
    for (const auto &q : quads_)
      if (q.a == x || q.b == x || q.c == x) return false;
    return true;
  }
  // The range lowering's tables, after lowering.
  const std::vector<RangeTableStats> &range_tables() const {
    return range_tables_;
  }
 protected:
  template <class, class, class>
  friend class compiler::CompiledDomain;
  friend class compiler::Lowering;
  friend class Scope;
  template <class G, class Body, class... In>
  friend std::invoke_result_t<Body, const In &...> internal::assertion(
      const Domain<G> &, Body, const In &...);
  template <class G, class Fn, class... In>
  friend Ref<G, Bit, Committed> internal::step_priv(
      Domain<G> &, const std::string &, const Shape &, const HostStep<G> &, Fn,
      const In &...);
  template <class>
  friend class ScopedDomain;
  template <class, class...>
  friend class BasicConstraintSystem;

  // A GKR circuit constraint. FN(lc, wires_1, ..., wires_k) builds gates
  // with the Logic object over this domain's QuadCircuit, reading the
  // declared values as wire vectors, and asserts with lc.assert0 /
  // lc.assert_eq. Compiler tier: lowerings reach it through Lowering::gkr;
  // applications state predicates pinned to the circuit instead.
  template <class... R, class Fn>
  void gkr(std::string nm, Deps<R...> r, Fn fn) {
    static_assert((IsRef<R>::value && ...),
              "gkr: a circuit reads value handles (depends_on of a "
              "host input is for generators)");
    static_assert((!is_bytes_v<typename R::type_tag> && ...),
              "gkr: a constraint reads no Bytes statement; read it "
              "through a public computation");
    static_assert((std::is_same_v<typename R::field_type, F> && ...),
              "gkr: every value a circuit reads lies in its domain's "
              "field");
    // A closure may take a trailing FamilyLog * (a realization family's
    // closure): null when it builds, the log when the export records.
    constexpr bool logged = std::is_invocable_v<
        const Fn &, const CLogic &,
        const std::conditional_t<true, Tensor<size_t>, R> &..., FamilyLog *>;
    static_assert(logged ||
                      std::is_invocable_v<
                          const Fn &, const CLogic &,
                          const std::conditional_t<true, Tensor<size_t>, R> &...>,
              "gkr: the closure must take the Logic object and one "
              "wire tensor (Tensor<size_t>, or const "
              "std::vector<size_t>&) per depends_on entry, in order");
    std::vector<std::vector<size_t>> dims;
    std::apply([&](const auto &...x) { (dims.push_back(x.dims()), ...); },
           r.refs);
    if constexpr (logged) {
      circuits_.push_back(CircuitDecl{
          std::move(nm), r.ids(),
          [fn, dims](const CLogic &lc, const std::vector<Wires> &w) {
            call([&fn](const CLogic &l, const auto &...x) { fn(l, x..., nullptr); }, lc,
                 w, dims, std::index_sequence_for<R...>{});
          },
          -1,
          [fn, dims](const CLogic &lc, const std::vector<Wires> &w, FamilyLog *log) {
            call([&fn, log](const CLogic &l, const auto &...x) { fn(l, x..., log); }, lc,
                 w, dims, std::index_sequence_for<R...>{});
          }});
    } else {
      circuits_.push_back(CircuitDecl{
          std::move(nm), r.ids(),
          [fn, dims](const CLogic &lc, const std::vector<Wires> &w) {
            call(fn, lc, w, dims, std::index_sequence_for<R...>{});
          },
          -1});
    }
  }
  // A circuit over a data-dependent list of reads of this field: FN(lc, w)
  // receives one wire vector per read.
  template <class Fn>
  void gkr(std::string nm, const std::vector<Ref<F>> &r, Fn fn) {
    constexpr bool logged = std::is_invocable_v<const Fn &, const CLogic &,
                                                const std::vector<Wires> &, FamilyLog *>;
    static_assert(logged || std::is_invocable_v<const Fn &, const CLogic &,
                                                const std::vector<Wires> &>,
              "gkr over a list of reads: the closure must take the "
              "Logic object and a const std::vector<std::vector<size_t>>&, "
              "one wire vector per read");
    std::vector<size_t> ids;
    for (const auto &x : r) ids.push_back(x.id);
    if constexpr (logged) {
      circuits_.push_back(CircuitDecl{
          std::move(nm), ids,
          [fn](const CLogic &lc, const std::vector<Wires> &w) { fn(lc, w, nullptr); },
          -1,
          [fn](const CLogic &lc, const std::vector<Wires> &w, FamilyLog *log) {
            fn(lc, w, log);
          }});
    } else {
      circuits_.push_back(CircuitDecl{
          std::move(nm), ids,
          [fn](const CLogic &lc, const std::vector<Wires> &w) { fn(lc, w); },
          -1});
    }
  }

  // Adds node ND with the generator GEN to the system's graph; the system's
  // implementation wraps GEN for its field set.
  virtual size_t add_node(Node nd, NodeGen<F> gen) const = 0;
  // Adds ND with the generator its recipe R builds (compiler/recipes.h). A
  // witness pass writes no runtime file, so it drops R, and with it the
  // expressions that the generator does not read.
  size_t add_recipe(Node nd,
                    std::shared_ptr<const compiler::GenRecipe<F>> r) const {
    const compiler::RecipeEnv env{g_, g_->nodes.size()};
    NodeGen<F> gen = r->gen(env);
    if (!in_witness_pass()) gen.recipe = std::move(r);
    return add_node(std::move(nd), std::move(gen));
  }

  // The system's root scope, which names the value forms.
  // The name of an unnamed value form, KIND<k> for the node k it adds.
  std::string auto_name(const char *kind) const {
    return std::string(kind) + std::to_string(g_->nodes.size());
  }
  const Scope &root() const {
    if (sys_ == nullptr) fail("domain " + name + " belongs to no system");
    return sys_->root();
  }
  // The system the domain belongs to (null: none).
  const SystemCore *core_system() const { return sys_; }
  // Whether the domain's system is built in a witness pass, which records
  // no constraint (SystemCore::witness).
  bool witness_pass() const { return sys_ != nullptr && sys_->witness(); }

  // ------------------------------------------------- value forms (impl)
  // The value forms' implementations, each named NM in the scope SC
  // (D.priv(...) at the root scope, sc[D].priv(...) in sc).

  // A public node of this domain's field (domain -1) named NM in SC.
  Node pub_node(const Scope &sc, Kind k, std::string nm,
                const Shape &n) const {
    Node nd;
    nd.kind = k;
    nd.name = sc.scoped(nm);
    nd.field = field_id;
    nd.fobj = fobj;
    nd.n = n.size();
    nd.shape = n.dims;
    return nd;
  }

  // pub(T{}, nm, shape): a statement value of type T (Bit{}, Subfield{},
  // Field{} or Bytes{}), supplied per proof and absorbed before any
  // commitment; phase 0. A value outside its type (a coordinate that is not
  // 0 or 1, or outside the subfield) is a malformed statement: verify()
  // returns false and prove() throws.
  template <class T, class = std::enable_if_t<is_statement_type_v<T>>>
  Ref<F, T, Public> pub_in(const Scope &sc, T, std::string nm,
                           Shape n) const {
    Node nd = pub_node(sc, Kind::kPublicInput, std::move(nm), n);
    nd.type = type_in<F, T>();
    const size_t id = add_node(std::move(nd), {});
    if constexpr (is_bytes_v<T>) bytes_record(id, n, 0, nullptr);
    return ref<T, Public>(id, n);
  }

  // The same with a codec: ACCEPTS(v) decides whether v is well formed
  // (canonical coordinates, a valid key). A statement it refuses makes
  // verify() return false and prove() throw; nothing reads the value first,
  // so a public computation may assume it. CHECK_ID names the codec and its
  // parameters for the system digest. A Bytes statement's codec takes its
  // bytes.
  template <class T, class Pred,
            class = std::enable_if_t<is_statement_type_v<T>>>
  Ref<F, T, Public> pub_in(const Scope &sc, T, std::string nm, Shape n,
                           const Computes &check_id, Pred accepts) const {
    using Arg = std::conditional_t<is_bytes_v<T>, std::vector<uint8_t>,
                                   std::vector<Elt>>;
    static_assert(std::is_invocable_r_v<bool, const Pred &, const Arg &>,
                  "pub: the codec must take a const std::vector<Elt>& of the "
                  "value's field (bytes for a Bytes statement) and return "
                  "bool");
    Node nd = pub_node(sc, Kind::kPublicInput, std::move(nm), n);
    nd.type = type_in<F, T>();
    nd.describe(check_id.name, check_id.params);
    NodeGen<F> gen;
    if constexpr (is_bytes_v<T>) {
      gen.accepts_bytes = [accepts](const std::vector<uint8_t> &v) {
        return accepts(v) ? kAccepted : kRejected;
      };
    } else {
      gen.accepts = [accepts](const std::vector<Elt> &v) {
        return accepts(v) ? kAccepted : kRejected;
      };
    }
    const size_t id = add_node(std::move(nd), std::move(gen));
    if constexpr (is_bytes_v<T>) bytes_record(id, n, 1, &check_id);
    return ref<T, Public>(id, n);
  }
  // The same with the codec as a recipe kind K (compiler/recipes.h's
  // recipe_fn): K::make(params, field, env) returns the predicate, so a
  // runtime file holds the codec and a verifier that declares no relation
  // runs it (load_verifier).
  template <class T, class K, class = std::enable_if_t<is_statement_type_v<T>>>
  Ref<F, T, Public> pub_in(const Scope &sc, T, std::string nm, Shape n,
                           const Computes &check_id,
                           compiler::RecipeFn<K> codec) const {
    Node nd = pub_node(sc, Kind::kPublicInput, std::move(nm), n);
    nd.type = type_in<F, T>();
    nd.describe(check_id.name, check_id.params);
    auto r = std::make_shared<CodecRecipe<F, K, is_bytes_v<T>>>();
    r->f = f_;
    r->p = std::move(codec.p);
    const size_t id = add_recipe(std::move(nd), std::move(r));
    if constexpr (is_bytes_v<T>) bytes_record(id, n, 1, &check_id);
    return ref<T, Public>(id, n);
  }
  // A shaped statement with a per-row codec (per_row(id, pred)): PRED
  // checks each row of the leading axis, a Tensor of elements (the row's
  // bytes for a Bytes statement); one malformed row rejects the statement,
  // and Prepared::rejected_row() names it.
  template <class T, class Pred,
            class = std::enable_if_t<is_statement_type_v<T>>>
  Ref<F, T, Public> pub_in(const Scope &sc, T, std::string nm, Shape n,
                           PerRow<Pred> codec) const {
    using Arg = std::conditional_t<is_bytes_v<T>, std::vector<uint8_t>,
                                   Tensor<Elt>>;
    static_assert(std::is_invocable_r_v<bool, const Pred &, const Arg &>,
                  "pub: a per-row codec takes a row (a Tensor of elements, "
                  "or a std::vector<uint8_t> of a Bytes statement's row) and "
                  "returns bool");
    Node nd = pub_node(sc, Kind::kPublicInput, std::move(nm), n);
    nd.type = type_in<F, T>();
    put_str(nd.set_extras().descr, "per_row");
    nd.describe(codec.id.name, codec.id.params);
    const std::vector<size_t> dims = n.dims;
    const size_t rows = dims.at(0), per = n.size() / dims.at(0);
    auto pred = codec.pred;
    NodeGen<F> gen;
    if constexpr (is_bytes_v<T>) {
      gen.accepts_bytes = [pred, rows, per](const std::vector<uint8_t> &v) {
        for (size_t i = 0; i < rows; ++i)
          if (!pred(std::vector<uint8_t>(v.begin() + long(i * per),
                                         v.begin() + long((i + 1) * per))))
            return long(i);
        return kAccepted;
      };
    } else {
      gen.accepts = [pred, rows, dims](const std::vector<Elt> &v) {
        const Tensor<Elt> t(v, dims);
        for (size_t i = 0; i < rows; ++i)
          if (!pred(t.row(i))) return long(i);
        return kAccepted;
      };
    }
    const size_t id = add_node(std::move(nd), std::move(gen));
    if constexpr (is_bytes_v<T>) bytes_record(id, n, 2, &codec.id);
    return ref<T, Public>(id, n);
  }

  // pub(T{}, nm, shape, depends_on(y...), fn_id, fn): a public value both
  // parties compute from public values (statement, challenges, constants);
  // its phase is the largest among the ys. FN_ID names the function FN
  // computes and its parameters (a basis, a count), so the system digest
  // identifies it. Every y is a public value: a committed handle is a C++
  // compile error. FN takes one const std::vector<Elt>& per dependency and
  // returns std::vector<Elt>; or, in odd characteristic, the same over
  // canonical integers (NatInt or uint64_t), as priv's closures read them.
  template <class T, class... R, class Fn>
  Ref<F, T, Public> pub_in(const Scope &sc, T, std::string nm, Shape n,
                           Deps<R...> deps, const Computes &fn_id,
                           Fn fn) const {
    static_assert(is_value_type_v<T>,
                  "pub: the type is Bit, Subfield or Field");
    static_assert(!(IsHost<R>::value || ...),
                  "pub: a host input is private; only generators "
                  "read it");
    static_assert(((std::is_same_v<typename R::place_tag, Public> ||
                    std::is_same_v<typename R::place_tag, AnyPlace>) &&
                   ...),
                  "pub: every dependency is a public value");
    constexpr bool kSignature = std::is_invocable_r_v<
        std::vector<Elt>, Fn, const typename DepArg<R>::type &...>;
    // A closure over canonical integers (NatInt or uint64_t), read as such
    // from its parameters, as advice reads it.
    using I0 = nat_internal::Integer<Fn, R...>;
    using I = std::conditional_t<std::is_void_v<I0>, NatInt, I0>;
    constexpr bool kNat = !kSignature && !std::is_void_v<I0> &&
                          nat_internal::kVector<I, Fn, R...>;
    static_assert(kSignature || kNat || compiler::IsRecipeFn<Fn>::value,
                  "pub: the closure must take one const "
                  "std::vector<Elt>& per depends_on entry, in order, each in "
                  "that entry's field, and return std::vector<Elt> of the "
                  "computation's field; or the same over canonical integers "
                  "(const std::vector<NatInt>& or const "
                  "std::vector<uint64_t>&, returning a std::vector of them)");
    static_assert(!kNat || (!F::kCharacteristicTwo &&
                            ((IsBytesArg<R>::value ||
                              !R::field_type::kCharacteristicTwo) &&
                             ...)),
                  "pub over integers: canonical integers exist in "
                  "odd characteristic only");
    // An expression's leaves are checked here: its type does not track
    // them.
    std::apply(
        [&](const auto &...r) {
          (
              [&](const auto &x) {
                if constexpr (IsExprDep<std::decay_t<decltype(x)>>::value)
                  for (size_t id : x.ids())
                    if (!is_public(g_->nodes.at(id).kind))
                      fail("pub '" + sc.scoped(nm) + "': a dependency reads '" +
                           g_->nodes.at(id).name +
                           "', which is not a public value");
              }(r),
              ...);
        },
        deps.refs);
    Node nd = pub_node(sc, Kind::kPublicCompute, nm, n);
    nd.type = type_in<F, T>();
    nd.deps = deps.ids();
    // A closure the application or a library function declares, or one a
    // lowering declares inside a core realization ((Pub-chal) in compile()).
    nd.set_extras().origin =
        sys_->lowering().empty() ? "application" : sys_->lowering();
    nd.describe(fn_id.name, fn_id.params);
    if constexpr (compiler::IsRecipeFn<Fn>::value) {
      auto r = std::make_shared<PubRecipe<F, typename Fn::Kind, R...>>();
      r->f = f_;
      r->label = sc.scoped(nm);
      r->refs = deps.refs;
      r->p = std::move(fn.p);
      return ref<T, Public>(add_recipe(std::move(nd), std::move(r)), n);
    } else {
      if constexpr (kNat && std::is_same_v<I, uint64_t>) {
        if (field_characteristic(*f_) > (Bound(1) << 64))
          fail("pub '" + sc.scoped(nm) + "': uint64_t integers hold "
               "no canonical integer of a field of characteristic above 2^64; "
               "take NatInt");
      }
      NodeGen<F> gen;
      gen.eval = pub_eval(f_, sc.scoped(nm), deps.refs, std::move(fn));
      return ref<T, Public>(add_node(std::move(nd), std::move(gen)), n);
    }
  }
  // The closure of a public computation FN over REFS (pub): over elements,
  // or in odd characteristic over canonical integers.
  template <class... R, class Fn>
  static std::function<std::vector<Elt>(const ValueReader &)> pub_eval(
      const F *pf, const std::string &label, std::tuple<R...> refs, Fn fn) {
    constexpr bool kSignature = std::is_invocable_r_v<
        std::vector<Elt>, Fn, const typename DepArg<R>::type &...>;
    using I0 = nat_internal::Integer<Fn, R...>;
    using I = std::conditional_t<std::is_void_v<I0>, NatInt, I0>;
    if constexpr (kSignature) {
      (void)pf;
      (void)label;
      return [refs, fn](const ValueReader &v) {
        std::vector<Elt> out = std::apply(
            [&](const auto &...r) { return fn(record_arg(v, r)...); }, refs);
        return out;
      };
    } else {
      return [refs, fn, pf, label](const ValueReader &v) {
        size_t k = 0;
        auto in = std::apply(
            [&](const auto &...r) {
              return std::make_tuple(nat_record_arg<I>(v, r, label, k++)...);
            },
            refs);
        const std::vector<I> out = std::apply(
            [&](const auto &...x) { return fn(nat_tensor(x)...); }, in);
        return elements(*pf, field_characteristic(*pf), out, label);
      };
    }
  }

  // priv(T{}, nm, shape): a value of this domain of type T (Bit{},
  // Subfield{}, Subfield<GF<d>>{} or Field{}) chosen by the prover and
  // supplied in the assignment by its handle; phase 0.
  template <class T>
  Ref<F, T, Committed> priv_in(const Scope &sc, T, const std::string &nm,
                               Shape shape) {
    return declare_input(T{}, sc.scoped(nm), std::move(shape));
  }
  // priv(T{}, nm, shape, depends_on(y...), fn): a value the prover chooses
  // as FN(y...), the ys values of any domain, public values or host inputs.
  // Its phase is the largest among the ys; a value of phase 1 or more
  // (late) is sent masked by a pad, which the core allocates. The value is
  // unconstrained: a relation between it and the ys holds only where a
  // predicate states it. FN is one of:
  //   vector, field     FN(Tensor<Elt_1>, ...) -> std::vector<Elt> of the
  //                     shape's size (a Tensor converts to const
  //                     std::vector<Elt>&; a host input arrives as const
  //                     std::vector<uint8_t>&);
  //   elementwise, field  FN(Elt_1, ...) -> Elt per coordinate, each
  //                     dependency broadcast to SHAPE (NumPy's rules);
  //   integers          the same two forms over canonical integers of
  //                     prime-field values (NatInt or uint64_t), in odd
  //                     characteristic: a dependency element outside the
  //                     prime field and an output of at least p are run-time
  //                     errors naming the value. FN is read this way when
  //                     its parameters are integers, and nat(FN) states it.
  // The elementwise form is chosen when FN accepts it; Bound when FN reads
  // Bound, uint64_t otherwise.
  template <class T, class... R, class Fn>
  Ref<F, T, Committed> priv_in(const Scope &sc, T, const std::string &nm,
                               Shape shape, Deps<R...> deps, Fn fn) {
    return declare_advice(T{}, sc.scoped(nm), std::move(shape),
                          std::move(deps), std::move(fn));
  }
  // The same over a data-dependent list of dependencies of this field: FN
  // receives a std::vector<const std::vector<Elt> *>, one per dependency.
  template <class T, class Fn>
  Ref<F, T, Committed> priv_in(const Scope &sc, T, const std::string &nm,
                               Shape shape, const std::vector<Ref<F>> &deps,
                               Fn fn) {
    return declare_advice(T{}, sc.scoped(nm), std::move(shape), deps,
                          std::move(fn));
  }

  // constant(nm, values): a public value fixed by the system (part of the
  // system digest).
  Ref<F, Field, Public> constant_in(const Scope &sc, std::string nm,
                                    std::vector<Elt> v) const {
    const size_t n = v.size();
    Node nd = pub_node(sc, Kind::kConstant, std::move(nm), Shape(n));
    nd.set_extras().descr = FieldValues<F>::bytes(*f_, v);
    auto r = std::make_shared<compiler::ConstantRecipe<F>>();
    r->f = f_;
    r->v = std::move(v);
    return ref<Field, Public>(add_recipe(std::move(nd), std::move(r)),
                              Shape(n));
  }

  // challenge([label][, Subfield{}][, n][, depends_on(...)]): a random input
  // of F, N elements of F or of its designated subfield (TAG Subfield{}).
  // Its phase is one more than the largest phase among the tested values:
  // the declared ones (depends_on(...), an ordering hint) and those
  // compile() infers. Without depends_on, compile() infers what it tests
  // from the constraints that read it (internal::infer_phases). LABEL names
  // it (its decoding stream's label, which is distinct per challenge);
  // empty, it is challenge.<k>.
  Ref<F, Field, Public> challenge_in(const Scope &sc,
                                     std::string label = "") const {
    return challenge_at(sc, std::move(label), false, 1, Deps<>{});
  }
  template <class... T>
  Ref<F, Field, Public> challenge_in(const Scope &sc, std::string label,
                                     Deps<T...> t) const {
    return challenge_at(sc, std::move(label), false, 1, t);
  }
  template <class Tag, class = std::enable_if_t<is_value_type_v<Tag>>>
  Ref<F, Field, Public> challenge_in(const Scope &sc, std::string label, Tag,
                                     size_t n = 1) const {
    return challenge_at(sc, std::move(label), sampled_in<Tag>(), n, Deps<>{});
  }
  template <class Tag, class... T,
            class = std::enable_if_t<is_value_type_v<Tag>>>
  Ref<F, Field, Public> challenge_in(const Scope &sc, std::string label, Tag,
                                     Deps<T...> t) const {
    return challenge_at(sc, std::move(label), sampled_in<Tag>(), 1, t);
  }
  template <class Tag, class... T,
            class = std::enable_if_t<is_value_type_v<Tag>>>
  Ref<F, Field, Public> challenge_in(const Scope &sc, std::string label, Tag,
                                     size_t n, Deps<T...> t) const {
    return challenge_at(sc, std::move(label), sampled_in<Tag>(), n, t);
  }
  // Whether TAG asks for a subfield sample: Field{} the whole field,
  // Subfield{} its designated subfield.
  template <class Tag>
  static constexpr bool sampled_in() {
    static_assert(is_field_v<Tag> || std::is_same_v<Tag, Subfield<>>,
                  "challenge: a sample of the field (Field{}) or of its "
                  "designated subfield (Subfield{})");
    return !is_field_v<Tag>;
  }
  template <class... T>
  Ref<F, Field, Public> challenge_at(const Scope &sc, std::string label,
                                     bool sub, size_t n,
                                     Deps<T...> t) const {
    static_assert((kIsValueDep<T> && ...),
                  "challenge: depends_on lists the value handles and "
                  "expressions it tests");
    if (label.empty())
      label = "challenge." + std::to_string(g_->nodes.size());
    Node nd = pub_node(sc, Kind::kChallenge, std::move(label), Shape(n));
    nd.set_extras().tests = t.ids();
    nd.set_extras().sampler = sub ? "subfield" : "field";
    nd.set_extras().origin =
        sys_->lowering().empty() ? "application" : sys_->lowering();
    auto r = std::make_shared<compiler::ChallengeRecipe<F>>();
    r->f = f_;
    r->n = n;
    r->sub = sub;
    return ref<Field, Public>(add_recipe(std::move(nd), std::move(r)),
                              Shape(n));
  }
  // challenge_outside(label, reads, in_u): one element uniform in F minus a
  // set U of public values (LogUp's alpha, outside the points of its
  // tables). IN_U builds U's membership test from the values READS, which
  // compile() requires to be public and drawn or computed before the
  // challenge. The challenge tests what challenge(label) would; its
  // sampler is "field-minus-tables".
  template <class In>
  Ref<F, Field, Public> challenge_outside_in(const Scope &sc,
                                             std::string label,
                                             std::vector<size_t> reads,
                                             In in_u) const {
    Node nd = pub_node(sc, Kind::kChallenge, std::move(label), Shape(1));
    nd.set_extras().sampler = "field-minus-tables";
    nd.set_extras().excludes = std::move(reads);
    nd.set_extras().origin =
        sys_->lowering().empty() ? "application" : sys_->lowering();
    if constexpr (compiler::IsRecipeFn<In>::value) {
      auto r = std::make_shared<OutsideRecipe<F, typename In::Kind>>();
      r->f = f_;
      r->p = std::move(in_u.p);
      return ref<Field, Public>(add_recipe(std::move(nd), std::move(r)),
                                Shape(1));
    } else {
      NodeGen<F> gen;
      gen.sample = outside_sample(f_, ExcludedSet<F>(std::move(in_u)));
      return ref<Field, Public>(add_node(std::move(nd), std::move(gen)),
                                Shape(1));
    }
  }
  // The sampler of a challenge uniform in F minus the set IN_U builds
  // (challenge_outside).
  static std::function<std::vector<Elt>(RandomEngine &, const ValueReader &)>
  outside_sample(const F *pf, ExcludedSet<F> in_u) {
    return [pf, in_u](RandomEngine &rng, const ValueReader &v) {
      const std::function<bool(const Elt &)> in = in_u(v);
      // Rejection sampling: draw as challenge() does (rng.elt, itself
      // rejection sampling into F) and redraw while the element lies in U.
      // Every element of F minus U has as many accepting streams as under
      // rng.elt alone, so the result is uniform in F minus U, and prover and
      // verifier, running this on the same stream, agree on it.
      //
      // The stream budget. The challenge reads its own stream (a
      // sub-transcript of system.h's challenges()) of fs_stream_budget
      // bytes, k + kFSStreamExtraBytes, and this draw is the stream's only
      // one. fs_budget.py sets the budget for stream reads that each
      // succeed with probability at least 1/2 (the coordinate samplers of
      // rng.elt); the rejection of U adds whole redraws of rng.elt, each
      // with probability |U|/|F|. U lies in the rows of the domain's tables
      // (the lowerings keep it below 2^32 points) and |F| is at least 2^122
      // for every domain field of the instantiations (Fp14^9 is the
      // smallest), so |U|/|F| <=
      // 2^-90 and four redraws occur with probability at most 2^-360. Five
      // draws of rng.elt are at most 5 * 32 coordinates of at most 32 bytes,
      // whose Geometric(1/2) attempts exceed kFSStreamExtraBytes = 206848
      // bytes with probability far below 2^-256. The redraws therefore add
      // a negligible overrun probability, and no extend_point_budget grant
      // (which serves points with one draw per row) is needed.
      //
      // The attempts are whole field draws on consecutive bytes of the one
      // stream, and their bound is the stream's: when a read passes the
      // budget the transcript is exhausted, the sampler stops redrawing,
      // and system.h's challenges() reports the challenge, on which the
      // prover refuses and the verifier rejects before any value computed
      // from the challenge is read. There is no fallback element: the
      // element returned then (a point of U) decides nothing.
      Elt x = rng.elt(*pf);
      while (in(x) && !stream_bound_exhausted(rng)) x = rng.elt(*pf);
      return std::vector<Elt>{x};
    };
  }

  // The plan export's record of the Bytes statement ID of shape N: its
  // bytes, rows and bytes per row, its codec (0 none, 1 the whole value,
  // 2 per row, 3 member checks, which relation.h sets) and the codec's
  // integer parameters (computes()).
  void bytes_record(size_t id, const Shape &n, int codec,
                    const Computes *c) const {
    PlanRecords::Gadget rec;
    rec.name = g_->nodes.at(id).name;
    rec.kind = "bytes-codec";
    const size_t rows = n.dims.size() >= 2 ? n.dims[0] : 1;
    rec.params = {{"bytes", SignedInt(n.size())},
                  {"rows", SignedInt(rows)},
                  {"rowBytes", SignedInt(n.size() / rows)},
                  {"codec", codec}};
    if (c != nullptr && c->params.size() % 8 == 0)
      for (size_t i = 0; i < c->params.size() / 8; ++i) {
        uint64_t v = 0;
        for (size_t b = 0; b < 8; ++b)
          v |= uint64_t(c->params[8 * i + b]) << (8 * b);
        rec.params.push_back({"arg" + std::to_string(i), SignedInt(v)});
      }
    g_->records.gadgets.push_back(std::move(rec));
  }

  // A public computation's dependency argument: a Tensor of a value's
  // elements, or a host input's (Bytes statement's) bytes.
  template <class R>
  static decltype(auto) record_arg(const ValueReader &v, const R &r) {
    if constexpr (IsBytesArg<R>::value) {
      return dep_bytes(v, r);
    } else {
      return Tensor<typename R::field_type::Elt>(dep_values(v, r), r.dims());
    }
  }
  // A dependency of a public computation over integers I: (its canonical
  // integers, dims), or a pointer to its bytes.
  template <class I, class R>
  static auto nat_record_arg(const ValueReader &v, const R &r,
                             const std::string &label, size_t k) {
    if constexpr (IsBytesArg<R>::value) {
      return std::make_pair(std::vector<uint8_t>(dep_bytes(v, r)),
                            std::vector<size_t>{});
    } else {
      using G = typename R::field_type;
      return std::make_pair(
          Domain<G>::template integers<I>(*r.f, dep_values(v, r), label, k),
          r.dims());
    }
  }
  template <class I>
  static Tensor<I> nat_tensor(
      const std::pair<std::vector<I>, std::vector<size_t>> &x) {
    return Tensor<I>(x.first, x.second);
  }
  static const std::vector<uint8_t> &nat_tensor(
      const std::pair<std::vector<uint8_t>, std::vector<size_t>> &x) {
    return x.first;
  }

  // Scope::priv's declarations (and Lowering::priv's, with a pad).
  // An input, supplied by the prover, of type T (the tag Bit{}, Subfield{},
  // Subfield<GF<d>>{} or Field{}); phase 0.
  template <class T>
  Ref<F, T, Committed> declare_input(T, std::string nm, Shape shape) {
    static_assert(is_value_type_v<T>,
                  "priv: the type is Bit, Subfield or Field");
    Node nd = base(Kind::kPrivateInput, std::move(nm), type_in<F, T>(), shape);
    return ref<T, Committed>(add_node(std::move(nd), {}), shape);
  }

  // A value the prover computes as FN of DEPS (Scope::priv), masked
  // by the pad MB when it is late (Lowering::masked_by). A lowering's
  // closure as data (compiler::RecipeFn) makes it through its recipe
  // (AdviceRecipe).
  template <class T, class... R, class Fn>
  Ref<F, T, Committed> declare_advice(T, std::string nm, Shape shape,
                                      Deps<R...> deps, Fn fn,
                                      MaskedBy mb = {}) {
    static_assert(is_value_type_v<T>,
                  "priv: the type is Bit, Subfield or Field");
    if constexpr (compiler::IsRecipeFn<Fn>::value) {
      auto r = std::make_shared<AdviceRecipe<F, T, typename Fn::Kind, R...>>();
      r->f = f_;
      r->label = nm;
      r->dims = shape.dims;
      r->refs = deps.refs;
      r->p = std::move(fn.p);
      return declare_recipe(T{}, std::move(nm), std::move(shape), deps.ids(),
                            std::move(r), mb);
    } else {
      compiler::WordSource<F> src =
          advice_source<T>(f_, nm, shape, deps, std::move(fn));
      if constexpr (is_bit_v<T> && F::kCharacteristicTwo) {
        if (word_stored(shape.size(), deps.ids(), mb))
          return std::visit(
              [&](auto g) {
                return word_bits(nm, shape, deps.ids(), std::move(g));
              },
              std::move(src));
      }
      Node nd = base(Kind::kAdvice, nm, type_in<F, T>(), shape);
      nd.deps = deps.ids();
      nd.masked_by = mb.pad();
      NodeGen<F> gen;
      gen.eval = advice_eval(f_, std::move(src), shape.size());
      return ref<T, Committed>(add_node(std::move(nd), std::move(gen)),
                               shape);
    }
  }
  // An advice value NM of SHAPE over the nodes IDS, made by its recipe R,
  // masked by MB when late; a Bit value of whole words is stored as words
  // (word_stored).
  template <class T>
  Ref<F, T, Committed> declare_recipe(
      T, std::string nm, Shape shape, std::vector<size_t> ids,
      std::shared_ptr<const compiler::GenRecipe<F>> r, MaskedBy mb = {}) {
    if constexpr (is_bit_v<T> && F::kCharacteristicTwo) {
      if (word_stored(shape.size(), ids, mb))
        return word_bits_recipe(nm, shape, std::move(ids), std::move(r));
    }
    Node nd = base(Kind::kAdvice, std::move(nm), type_in<F, T>(), shape);
    nd.deps = std::move(ids);
    nd.masked_by = mb.pad();
    return ref<T, Committed>(add_recipe(std::move(nd), std::move(r)), shape);
  }
  // The bits or elements a declaration's closure FN computes from DEPS: a
  // Bit value's closure may return its bits packed (PackedBits) or as
  // bytes (0 or 1); otherwise elements (make_generator).
  template <class T, class... R, class Fn>
  static compiler::WordSource<F> advice_source(const F *pf,
                                               const std::string &nm,
                                               const Shape &shape,
                                               const Deps<R...> &deps, Fn fn) {
    constexpr bool kPacked =
        is_bit_v<T> && std::is_invocable_r_v<PackedBits, const Fn &,
                                             const VecArg<R> &...>;
    constexpr bool kBytes =
        is_bit_v<T> &&
        std::is_invocable_r_v<std::vector<uint8_t>, const Fn &,
                              const VecArg<R> &...> &&
        !std::is_invocable_r_v<std::vector<Elt>, const Fn &,
                               const VecArg<R> &...>;
    const size_t n = shape.size();
    auto refs = deps.refs;
    const std::string label = nm;
    if constexpr (kPacked) {
      return std::function<std::vector<uint64_t>(const ValueReader &)>(
          [fn, refs, n, label](const ValueReader &v) {
            PackedBits out = std::apply(
                [&](const auto &...r) { return fn(field_arg(v, r)...); },
                refs);
            if (out.w.size() != (n + 63) / 64)
              throw std::runtime_error("advice '" + label + "': " +
                                       std::to_string(out.w.size()) +
                                       " packed words for " +
                                       std::to_string(n) + " bits");
            return std::move(out.w);
          });
    } else if constexpr (kBytes) {
      return std::function<std::vector<uint8_t>(const ValueReader &)>(
          [fn, refs, n, label](const ValueReader &v) {
            std::vector<uint8_t> out = std::apply(
                [&](const auto &...r) { return fn(field_arg(v, r)...); },
                refs);
            if (out.size() != n)
              throw std::runtime_error("advice '" + label + "': " +
                                       std::to_string(out.size()) +
                                       " outputs, the shape has " +
                                       std::to_string(n));
            return out;
          });
    } else {
      return make_generator(pf, nm, shape, deps, std::move(fn));
    }
  }
  // The elements of N coordinates from what SRC computes.
  static std::function<std::vector<Elt>(const ValueReader &)> advice_eval(
      const F *pf, compiler::WordSource<F> src, size_t n) {
    using PackedFn = std::function<std::vector<uint64_t>(const ValueReader &)>;
    using PackedRefFn =
        std::function<const std::vector<uint64_t> &(const ValueReader &)>;
    using BytesFn = std::function<std::vector<uint8_t>(const ValueReader &)>;
    using EltsFn = std::function<std::vector<Elt>(const ValueReader &)>;
    // Packed bits as elements, in chunks under a runner (util/parallel.h).
    auto unpack = [pf, n](const std::vector<uint64_t> &b) {
      std::vector<Elt> out(n);
      const Elt zero = pf->zero(), one = pf->one();
      parallel::for_chunks(
          n, parallel::grain_for(n, parallel::kChunks),
          [&](size_t lo, size_t hi) {
            for (size_t i = lo; i < hi; ++i)
              out[i] = ct::select(ct::mask(b[i / 64] >> (i % 64)), one, zero);
          });
      return out;
    };
    if (auto *e = std::get_if<EltsFn>(&src)) return std::move(*e);
    if (auto *p = std::get_if<PackedFn>(&src))
      return [packed = std::move(*p), unpack](const ValueReader &v) {
        return unpack(packed(v));
      };
    if (auto *p = std::get_if<PackedRefFn>(&src))
      return [packed = std::move(*p), unpack](const ValueReader &v) {
        return unpack(packed(v));
      };
    BytesFn bytes = std::move(std::get<BytesFn>(src));
    return [pf, bytes = std::move(bytes)](const ValueReader &v) {
      const std::vector<uint8_t> b = bytes(v);
      std::vector<Elt> out(b.size());
      for (size_t i = 0; i < b.size(); ++i) out[i] = ct::bit_elt(*pf, b[i]);
      return out;
    };
  }
  // Whether a computed Bit value of N coordinates over the nodes DEPS is
  // stored as the designated subfield's words: in characteristic 2 with
  // bit packing and a 16-bit subfield, for whole words of a value no
  // challenge precedes (phase 0, so a bit view may read it) and no
  // declared pad masks. A Bit cell of the packed run is a circuit input
  // per bit, which the circuit's input layer and the bit stage pay for
  // whether or not a circuit constraint reads it; a word is one input, and
  // a bit view gives wires only to the words a circuit or an affine row
  // reads (aliased onto them). Batches read either form's bits.
  bool word_stored(size_t n, const std::vector<size_t> &deps,
                   const MaskedBy &mb) const {
    if constexpr (!F::kCharacteristicTwo || F::kSubFieldBits != 16) {
      return false;
    } else {
      if (!has_subfield || !compiler::relative_packing<F>() ||
          no_bit_packing || n == 0 || n % 16 != 0 || mb.pad() >= 0)
        return false;
      for (size_t d : deps)
        if (after_challenge(d)) return false;
      return true;
    }
  }
  // Whether node ID is a challenge or computed from one (memoized over the
  // graph, whose nodes only read earlier ones).
  bool after_challenge(size_t id) const {
    const auto &N = g_->nodes;
    for (size_t x = chal_memo_.size(); x < N.size(); ++x) {
      bool c = N[x].kind == Kind::kChallenge;
      for (size_t d : N[x].deps) c = c || (d < x && chal_memo_[d]);
      chal_memo_.push_back(c ? 1 : 0);
    }
    return chal_memo_.at(id) != 0;
  }
  // A computed Bit value NM of SHAPE stored as words (word_stored): the
  // words NM.words, each 16 bits of GEN's output (bit c the coefficient of
  // beta_c), and NM, their bit view, which the returned handle names.
  // GEN_BITS returns the bits as field elements, as bytes (0 or 1) or
  // packed, 64 to a uint64_t (BitProgram::run_packed).
  template <class Gen>
  Ref<F, Bit, Committed> word_bits(const std::string &nm, const Shape &shape,
                                   std::vector<size_t> deps, Gen gen_bits) {
    const size_t n = shape.size();
    Node wd = base(Kind::kAdvice, nm + ".words", type_in<F, Subfield<>>(),
                   Shape(n / 16));
    wd.deps = std::move(deps);
    NodeGen<F> wg;
    wg.bits = word_bits_eval<F>(f_, gen_bits, n);
    const auto words = ref<Subfield<>, Committed>(
        add_node(std::move(wd), std::move(wg)), Shape(n / 16));
    const auto view = bits(nm, words);
    g_->nodes.at(view.id).shape = shape.dims;
    return ref<Bit, Committed>(view.id, shape);
  }
  // The same with the bits INNER's recipe computes (WordBitsRecipe).
  Ref<F, Bit, Committed> word_bits_recipe(
      const std::string &nm, const Shape &shape, std::vector<size_t> deps,
      std::shared_ptr<const compiler::GenRecipe<F>> inner) {
    const size_t n = shape.size();
    Node wd = base(Kind::kAdvice, nm + ".words", type_in<F, Subfield<>>(),
                   Shape(n / 16));
    wd.deps = std::move(deps);
    auto r = std::make_shared<compiler::WordBitsRecipe<F>>();
    r->f = f_;
    r->n = n;
    r->inner = std::move(inner);
    const auto words = ref<Subfield<>, Committed>(
        add_recipe(std::move(wd), std::move(r)), Shape(n / 16));
    const auto view = bits(nm, words);
    g_->nodes.at(view.id).shape = shape.dims;
    return ref<Bit, Committed>(view.id, shape);
  }
  // Over a data-dependent list of dependencies of this field: FN receives a
  // std::vector<const std::vector<Elt> *>, one per dependency.
  template <class T, class Fn>
  Ref<F, T, Committed> declare_advice(T, std::string nm, Shape shape,
                                      const std::vector<Ref<F>> &deps, Fn fn,
                                      MaskedBy mb = {}) {
    static_assert(is_value_type_v<T>,
                  "priv: the type is Bit, Subfield or Field");
    if constexpr (compiler::IsRecipeFn<Fn>::value) {
      auto r = std::make_shared<ListAdviceRecipe<F, typename Fn::Kind>>();
      r->f = f_;
      for (const auto &d : deps) r->ids.push_back(d.id);
      r->p = std::move(fn.p);
      // Never stored as words: the closure form below.
      Node nd = base(Kind::kAdvice, std::move(nm), type_in<F, T>(), shape);
      nd.deps = r->ids;
      nd.masked_by = mb.pad();
      return ref<T, Committed>(add_recipe(std::move(nd), std::move(r)), shape);
    }
    constexpr bool kSignature =
        std::is_invocable_r_v<std::vector<Elt>, Fn,
                              const std::vector<const std::vector<Elt> *> &>;
    static_assert(kSignature || compiler::IsRecipeFn<Fn>::value,
                  "priv over a list of dependencies: the closure must "
                  "take a const std::vector<const std::vector<Elt> *>&, one "
                  "pointer per dependency, and return std::vector<Elt> of "
                  "the value's field");
    Node nd = base(Kind::kAdvice, std::move(nm), type_in<F, T>(), shape);
    std::vector<size_t> ids;
    for (const auto &r : deps) ids.push_back(r.id);
    nd.deps = ids;
    nd.masked_by = mb.pad();
    NodeGen<F> gen;
    if constexpr (kSignature)
      gen.eval = list_eval(f_, std::move(ids), std::move(fn));
    return ref<T, Committed>(add_node(std::move(nd), std::move(gen)), shape);
  }
  // FN over the values of the nodes IDS of this field (of object PF), a
  // bit view's unpacked for the call (NodeElements).
  template <class Fn>
  static std::function<std::vector<Elt>(const ValueReader &)> list_eval(
      const F *pf, std::vector<size_t> ids, Fn fn) {
    return [pf, ids = std::move(ids), fn](const ValueReader &v) {
      std::vector<std::unique_ptr<NodeElements<F>>> elts;
      std::vector<const std::vector<Elt> *> in;
      for (size_t id : ids) {
        elts.push_back(std::make_unique<NodeElements<F>>(v, *pf, id));
        in.push_back(&**elts.back());
      }
      return fn(in);
    };
  }

  // The public value NM equal to E, whose leaves are all public (statement
  // values, constants, public computations, challenges, public messages):
  // both parties evaluate it with the host emitter, outside the circuit
  // (compiler/public_expr.h). Its phase is the largest among its leaves.
  Ref<F, Field, Public> public_expr(std::string nm, const ExprPtr<F> &e) {
    const Shape shape(e->dims());
    Node nd;
    nd.kind = Kind::kPublicCompute;
    nd.name = std::move(nm);
    nd.field = field_id;
    nd.fobj = fobj;
    nd.n = shape.size();
    nd.shape = shape.dims;
    nd.deps = expr_deps(e);
    nd.expression = true;
    nd.set_extras().origin = "expression";
    nd.set_extras().challenge_degrees = challenge_coord_degrees(e, g_->nodes);
    if (!in_witness_pass()) {
      put_str(nd.set_extras().descr, "expression");
      describe_expr<F>(
          e, [this](const Lin<F> &l) { return describe_lin(l); },
          nd.set_extras().descr);
    }
    auto r = std::make_shared<compiler::ExprRecipe<F>>();
    r->f = f_;
    r->e = e;
    const size_t id = add_recipe(std::move(nd), std::move(r));
    set_def(id, ExprDef<F>{e});
    return ref<Field, Public>(id, shape);
  }

  // An advice value of type T equal to E, computed by the host emitter
  // (priv(e)'s value, without its predicate). It may be late.
  template <class T>
  Ref<F, T, Committed> expr_advice(T, std::string nm, const ExprPtr<F> &e) {
    static_assert(is_value_type_v<T>,
                  "priv(e): the type is Bit, Subfield or Field");
    if (e->f != f_) fail("priv '" + nm + "': an expression of another field");
    const Shape shape(e->dims());
    Node nd = base(Kind::kAdvice, std::move(nm), type_in<F, T>(), shape);
    nd.deps = expr_deps(e);
    // The value's recipe (compiler::ExprRecipe): the host emitter, or in
    // characteristic 2 the word-level program (bit_eval.h), which computes
    // the same values and keeps them packed for the programs that read this
    // node.
    auto r = std::make_shared<compiler::ExprRecipe<F>>();
    r->f = f_;
    r->e = e;
    r->program = F::kCharacteristicTwo;
    // A Bit value of whole words is stored as its words and read through
    // its bit view, as a closure's is (word_stored); the program keeps
    // its packed bits under the view, which the programs reading it read.
    if constexpr (F::kCharacteristicTwo && is_bit_v<T>) {
      if (word_stored(shape.size(), nd.deps, MaskedBy{})) {
        r->key_offset = 1;
        const bool prog =
            r->compiled(compiler::RecipeEnv{g_, g_->nodes.size()}) !=
            nullptr;
        // A leaf that is such a value's bit view the program reads from
        // its packed bits, which its words' program keeps: the value
        // depends on the words, and the view is computed only for its
        // other readers.
        std::vector<size_t> deps = nd.deps;
        if (prog) {
          deps.clear();
          for (size_t d : nd.deps)
            deps.push_back(packed_views_.count(d)
                               ? g_->nodes.at(d).deps.at(0)
                               : d);
          std::sort(deps.begin(), deps.end());
          deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
        }
        const auto view = word_bits_recipe(nd.name, shape, std::move(deps),
                                           std::move(r));
        if (prog) packed_views_.insert(view.id);
        return view;
      }
    }
    return ref<T, Committed>(add_recipe(std::move(nd), std::move(r)), shape);
  }
  // The Bit advice value NM of SHAPE that STEP computes from its base's
  // value (HostStep), BASE_BITS the base's word-level program. It depends on
  // READS, among them all that the base reads. Its packed bits are kept under
  // its node for the programs that read it, and the host step writes them in
  // place.
  Ref<F, Bit, Committed> step_advice(
      std::string nm, const Shape &shape, const HostStep<F> &step,
      std::shared_ptr<const BitProgram<F>> base_bits,
      std::vector<size_t> reads) {
    Node nd = base(Kind::kAdvice, std::move(nm), type_in<F, Bit>(), shape);
    nd.deps = std::move(reads);
    const bool words = word_stored(shape.size(), nd.deps, MaskedBy{});
    // The value's node: the next one, or the bit view after its words. The
    // closure holds the id, the step and the program's pointer in itself: a
    // hash runs tens of thousands of steps, and each block a step reads
    // elsewhere in the declaration's memory is a cache miss.
    const size_t self = g_->nodes.size() + (words ? 1 : 0);
    auto packed = [base_bits = std::move(base_bits), fn = step.fn,
                   nw = (shape.size() + 63) / 64,
                   self](const ValueReader &v) -> const std::vector<uint64_t> & {
      const uint64_t *in = base_bits->run_in_place(v);
      std::vector<uint64_t> &out = v.packed_bits[self];
      out.assign(nw, 0);
      fn(in, out.data());
      return out;
    };
    // A value of whole words is stored as its words and read through its
    // bit view, as a closure's is (word_stored); the packed bits stay under
    // the view. A leaf that is such a value's bit view is read from its
    // packed bits, which its words' step keeps: the value depends on the
    // words, and the view is computed only for its other readers.
    if (words) {
      std::vector<size_t> deps;
      for (size_t d : nd.deps)
        deps.push_back(packed_views_.count(d) ? g_->nodes.at(d).deps.at(0)
                                              : d);
      std::sort(deps.begin(), deps.end());
      deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
      const auto view =
          word_bits(nd.name, shape, std::move(deps), std::move(packed));
      if (view.id != self) fail("'" + nd.name + "' is not the node it writes");
      packed_views_.insert(view.id);
      return view;
    }
    NodeGen<F> gen;
    gen.eval = [packed = std::move(packed), pf = f_,
                n = shape.size()](const ValueReader &v) {
      const std::vector<uint64_t> &r = packed(v);
      const Elt zero = pf->zero(), one = pf->one();
      std::vector<Elt> out;
      out.reserve(n);
      for (size_t i = 0; i < n; ++i)
        out.push_back(ct::select(ct::mask(r[i / 64] >> (i % 64)), one, zero));
      return out;
    };
    const std::string name = nd.name;
    if (add_node(std::move(nd), std::move(gen)) != self)
      fail("'" + name + "' is not the node it writes");
    return ref<Bit, Committed>(self, shape);
  }

  // An advice value equal to E, computed by the host emitter (the value an
  // assert_range over a non-affine expression reads). It may be late.
  Ref<F, Subfield<>, Committed> expr_value(std::string nm,
                                           const ExprPtr<F> &e) {
    const Shape shape(e->dims());
    Node nd = base(Kind::kAdvice, std::move(nm), type_in<F, Subfield<>>(),
                   shape);
    nd.deps = expr_deps(e);
    auto r = std::make_shared<compiler::ExprRecipe<F>>();
    r->f = f_;
    r->e = e;
    return ref<Subfield<>, Committed>(add_recipe(std::move(nd), std::move(r)),
                                      shape);
  }

  // A batch whose tables grow as it is used (keccak_batch): a slot in the
  // declaration order, named NM, that is a CompileError with MISSING until
  // set_batch declares its relation. The domain compiles the relation the
  // slot holds when it compiles.
  size_t reserve_batch(std::string nm, std::string missing) {
    if (witness_pass()) return 0;
    batches_.push_back(
        BatchDecl{std::move(nm), {}, nullptr, 0, std::move(missing)});
    return batches_.size() - 1;
  }
  template <class R, class Map, class Sb>
  void set_batch(size_t slot, R r,
                 std::vector<Ref<F, Subfield<Sb>, Committed>> tables,
                 std::shared_ptr<const Map> map, unsigned width = 16) {
    if (witness_pass()) return;
    BatchDecl &b = batches_.at(slot);
    b = batch_decl(r, b.name, std::move(tables), map, width);
  }
  // A handle on node ID (Lowering::ref_of).
  Ref<F> ref_of(size_t id) const {
    const Node &n = g_->nodes.at(id);
    return ref(id, n.shape.empty() ? Shape(n.n) : Shape(n.shape));
  }

  Predicate add_predicate(std::string nm, ExprPtr<F> e, bool truth,
                          std::shared_ptr<Placement> pin = nullptr) {
    // The witness pass records no constraint (SystemCore::witness).
    if (witness_pass())
      return Predicate(pin != nullptr
                           ? pin
                           : std::make_shared<Placement>(Placement::kAuto));
    const char *kind = truth ? "assert_true" : "assert_zero";
    if (e->f != f_)
      fail(std::string(kind) + " '" + nm + "' of domain " + name +
           " lies in another field");
    if (truth && !e->bit)
      fail(std::string(kind) + " '" + nm + "': the expression is not a Bit");
    const std::vector<size_t> deps = expr_deps(e);
    for (size_t id : deps)
      if (g_->nodes.at(id).domain >= 0 && g_->nodes.at(id).domain != index)
        fail(std::string(kind) + " '" + nm + "' of domain " + name +
             " reads '" + g_->nodes.at(id).name + "' of another domain");
    if (pin == nullptr) pin = std::make_shared<Placement>(Placement::kAuto);
    const long k = static_cast<long>(preds_.size());
    preds_.push_back(PredDecl{nm, e, truth, pin});
    circuits_.push_back(CircuitDecl{nm, deps, nullptr, k});
    affine_.push_back(AffineDecl{nm, Lin<F>{}, k});
    return Predicate(pin);
  }

  RangeHandle<F> add_request(const Lin<F> &v, Bound n, Bound m, bool interval,
                             std::string nm) {
    if (witness_pass())
      return RangeHandle<F>{index, 0, RangeRequest<F>{}.max_table};
    if (v.f == nullptr || v.n == 0 || v.terms.empty())
      fail("assert_range: an empty expression");
    if (nm.empty()) nm = "r" + std::to_string(requests_.size());
    if (n < 1) fail("assert_range '" + nm + "': the bound n is 0");
    if (m < n)
      fail("assert_range '" + nm + "': the interval [" + bound_str(n) + ", " +
           bound_str(m) + "] is empty");
    for (const auto &t : v.terms)
      if (g_->nodes.at(t.node).domain >= 0 &&
          g_->nodes.at(t.node).domain != index)
        fail("assert_range '" + nm + "' of domain " + name + " reads '" +
             g_->nodes.at(t.node).name + "' of another domain");
    RangeRequest<F> r;
    r.v = v;
    r.n = n;
    r.m = m;
    r.interval = interval;
    r.name = std::move(nm);
    auto cap = r.max_table;
    requests_.push_back(std::move(r));
    return RangeHandle<F>{index, requests_.size() - 1, cap};
  }

  // Lowering::bind_view: X has no cell; constraints read VIEW in its place.
  void bind_view(Ref<F> x, const Lin<F> &view, std::string note) {
    if (bound_.count(x.id))
      fail("'" + g_->nodes.at(x.id).name + "' is bound twice");
    if (view.n != x.n) fail("bind_view: the view's length differs");
    bound_[x.id] = view;
    bound_note_[x.id] = std::move(note);
  }

  // A committed phase-0 copy of the pad P through the declared map MAP,
  // whose value the core computes (Lowering::pad_copy). P may belong to
  // another domain (the MAC blind B of H, copied into A as bits).
  template <class FS, class T, class P>
  Ref<F, AnyType, Committed> pad_copy(std::string nm, Ref<FS, T, P> p,
                                      const PadMap<FS, F> &map) {
    const size_t n = map.out_n(p.n);
    Node nd = base(Kind::kPadCopy, std::move(nm), map.type(), n);
    nd.deps = {p.id};
    nd.copy_keeps_space = map.keeps_space();
    nd.copy_same_field = map.same_field();
    nd.describe(map.name(), map.params());
    auto r = std::make_shared<compiler::PadCopyRecipe<F, FS>>();
    r->f = f_;
    r->name = map.name();
    r->params = map.params();
    r->type = map.type();
    r->pid = p.id;
    return ref<AnyType, Committed>(add_recipe(std::move(nd), std::move(r)), n);
  }

  template <class Fn, size_t... I>
  static void call(const Fn &fn, const CLogic &lc, const std::vector<Wires> &w,
                   const std::vector<std::vector<size_t>> &dims,
                   std::index_sequence<I...>) {
    fn(lc, Tensor<size_t>(w[I], dims[I])...);
  }

  Node base(Kind k, std::string nm, Type t, const Shape &shape) const {
    Node nd;
    nd.kind = k;
    nd.name = std::move(nm);
    nd.domain = index;
    nd.field = field_id;
    nd.fobj = fobj;
    nd.n = shape.size();
    nd.type = t;
    nd.shape = shape.dims;
    return nd;
  }
  template <class T = AnyType, class P = AnyPlace>
  Ref<F, T, P> ref(size_t id, const Shape &shape) const {
    return Ref<F, T, P>{id, shape.size(), f_, g_, shape.dims};
  }

  std::vector<uint8_t> describe_lin(const Lin<F> &e) const {
    std::vector<uint8_t> out;
    put_u64(out, e.n);
    put_u64(out, e.terms.size());
    for (const auto &t : e.terms) {
      uint8_t b[F::kBytes];
      f_->to_bytes_field(b, t.scale);
      out.insert(out.end(), b, b + F::kBytes);
      put_u64(out, t.node);
      put_u64(out, t.chain.size());
      for (const auto &op : t.chain) {
        put_str(out, op->name);
        put_u64(out, op->rows);
        put_u64(out, op->cols);
        put_u64(out, op->params.size());
        out.insert(out.end(), op->params.begin(), op->params.end());
        put_u64(out, op->deps.size());
        for (size_t d : op->deps) put_u64(out, d);
      }
    }
    return out;
  }

  // A dependency's argument: a Tensor of a value's elements (field form),
  // of its canonical integers (nat form), or a host input's bytes.
  // A host input or a Bytes statement: the closure receives its bytes.
  template <class R>
  static constexpr bool kHost = IsBytesArg<R>::value;
  template <class R, class = void>
  struct DepElt {
    using type = uint8_t;
  };
  template <class R>
  struct DepElt<R, std::enable_if_t<kIsValueDep<R>>> {
    using type = typename R::field_type::Elt;
  };
  template <class R>
  using VecArg = std::conditional_t<kHost<R>, std::vector<uint8_t>,
                                    Tensor<typename DepElt<R>::type>>;
  // Whether a depends_on entry lies in one of the system's fields, and in
  // odd characteristic: a host input has no field, so it passes both
  // without naming R::field_type.
  template <class R, class = void>
  struct DepField {
    static constexpr bool kInSystem = true, kOdd = true;
  };
  template <class R>
  struct DepField<R, std::enable_if_t<kIsValueDep<R>>> {
    using G = typename R::field_type;
    static constexpr bool kInSystem = true;
    static constexpr bool kOdd = !G::kCharacteristicTwo;
  };

  // Whether FN takes field elements: one per depends_on entry (elementwise)
  // or one Tensor per entry (vector).
  template <class Fn, class... R>
  static constexpr bool kFieldForm =
      (!(kHost<R> || ...) &&
       std::is_invocable_r_v<Elt, const Fn &,
                             const typename DepElt<R>::type &...>) ||
      std::is_invocable_r_v<std::vector<Elt>, const Fn &, const VecArg<R> &...>;

  // The generator of a closure over canonical integers (nat(...), or a
  // closure whose parameters are integers): NatInt when FN reads NatInt,
  // uint64_t otherwise.
  template <class... R, class Fn>
  static std::function<std::vector<Elt>(const ValueReader &)> nat_generator(
      const F *pf, const std::string &nm, const Shape &shape,
      const Deps<R...> &deps, Fn inner) {
    using I0 = nat_internal::Integer<Fn, R...>;
    using I = std::conditional_t<std::is_void_v<I0>, NatInt, I0>;
    static_assert(!F::kCharacteristicTwo && (DepField<R>::kOdd && ...),
                  "advice over integers: canonical integers exist in odd "
                  "characteristic only");
    static_assert(!std::is_void_v<I0>,
                  "advice over integers: the closure must take one integer "
                  "(NatInt or uint64_t) per depends_on entry and return one "
                  "(elementwise), or take one Tensor of them (or const "
                  "std::vector&; a host input as const std::vector<uint8_t>&) "
                  "per entry and return a std::vector of them");
    constexpr bool kElementwise = nat_internal::kElementwise<I, Fn, R...>;
    const size_t n = shape.size();
    std::vector<std::vector<size_t>> maps;
    auto refs = deps.refs;
    const std::string label = nm;
    // Outputs are checked below p.
    const Bound p = field_characteristic(*pf);
    if constexpr (std::is_same_v<I, uint64_t>) {
      if (p > (Bound(1) << 64))
        fail("advice '" + nm + "': uint64_t integers hold no canonical "
             "integer of a field of characteristic above 2^64; take NatInt");
    }
    if constexpr (kElementwise)
      std::apply(
          [&](const auto &...r) {
            (maps.push_back(broadcast_map(shape.dims, r.dims(),
                                          "advice '" + nm + "'")),
             ...);
          },
          refs);
    return [inner, refs, maps, pf, p, n, label](const ValueReader &v) {
      // Each dependency as integers (owned), or its bytes.
      size_t k = 0;
      auto in = std::apply(
          [&](const auto &...r) {
            return std::make_tuple(nat_input<I>(v, r, label, k++)...);
          },
          refs);
      std::vector<I> out;
      if constexpr (kElementwise) {
        out.resize(n);
        for (size_t i = 0; i < n; ++i)
          out[i] = nat_at(inner, in, maps, i, std::index_sequence_for<R...>{});
      } else {
        out = std::apply(
            [&](const auto &...x) { return inner(nat_arg(x)...); }, in);
      }
      if (out.size() != n)
        throw std::runtime_error("advice '" + label + "': " +
                                 std::to_string(out.size()) +
                                 " outputs, the shape has " +
                                 std::to_string(n));
      return elements(*pf, p, out, label);
    };
  }

  // The generator of a declaration (advice).
  template <class... R, class Fn>
  static std::function<std::vector<Elt>(const ValueReader &)> make_generator(
      const F *pf, const std::string &nm, const Shape &shape,
      const Deps<R...> &deps, Fn fn) {
    static_assert((DepField<R>::kInSystem && ...),
        "advice: a depends_on entry lies in a field that is not one of the "
        "system's fields");
    const size_t n = shape.size();
    std::vector<std::vector<size_t>> maps;
    auto refs = deps.refs;
    const std::string label = nm;
    (void)pf;
    if constexpr (IsNat<Fn>::value) {
      return nat_generator(pf, nm, shape, deps, fn.fn);
    } else if constexpr (!kFieldForm<Fn, R...> &&
                         !std::is_void_v<nat_internal::Integer<Fn, R...>>) {
      // Integer parameters: the nat form, without the wrapper.
      return nat_generator(pf, nm, shape, deps, std::move(fn));
    } else {
      constexpr bool kElementwise =
          !(kHost<R> || ...) &&
          std::is_invocable_r_v<Elt, const Fn &,
                                const typename DepElt<R>::type &...>;
      constexpr bool kVector = std::is_invocable_r_v<std::vector<Elt>,
                                                     const Fn &,
                                                     const VecArg<R> &...>;
      static_assert(kElementwise || kVector,
                    "advice: the closure must take one Tensor (or const "
                    "std::vector<Elt>&; a host input as const "
                    "std::vector<uint8_t>&) per depends_on entry, in order, "
                    "each in that entry's field, and return std::vector<Elt> "
                    "of the value's field; or one element per entry and "
                    "return an element (elementwise); or the same over "
                    "canonical integers (NatInt or uint64_t; Tensor<NatInt>, "
                    "Tensor<uint64_t> or const std::vector& of them)");
      if constexpr (kElementwise)
        std::apply(
            [&](const auto &...r) {
              (maps.push_back(broadcast_map(shape.dims, r.dims(),
                                            "advice '" + nm + "'")),
               ...);
            },
            refs);
      return [fn, refs, maps, n, label](const ValueReader &v) {
        std::vector<Elt> out;
        if constexpr (kElementwise) {
          out.resize(n);
          for (size_t i = 0; i < n; ++i)
            out[i] = field_at(fn, v, refs, maps, i,
                              std::index_sequence_for<R...>{});
        } else {
          out = std::apply(
              [&](const auto &...r) { return fn(field_arg(v, r)...); }, refs);
        }
        if (out.size() != n)
          throw std::runtime_error("advice '" + label + "': " +
                                   std::to_string(out.size()) +
                                   " outputs, the shape has " +
                                   std::to_string(n));
        return out;
      };
    }
  }
  static size_t at(const std::vector<size_t> &map, size_t i) {
    return map.empty() ? i : map[i];
  }
  template <class Fn, class Tup, size_t... I>
  static auto nat_at(const Fn &fn, const Tup &in,
                     const std::vector<std::vector<size_t>> &maps, size_t i,
                     std::index_sequence<I...>) {
    return fn(std::get<I>(in).first[at(maps[I], i)]...);
  }
  template <class Fn, class Tup, size_t... I>
  static Elt field_at(const Fn &fn, const ValueReader &v, const Tup &refs,
                      const std::vector<std::vector<size_t>> &maps, size_t i,
                      std::index_sequence<I...>) {
    return fn(dep_values(v, std::get<I>(refs))[at(maps[I], i)]...);
  }
  template <class R>
  static decltype(auto) field_arg(const ValueReader &v, const R &r) {
    if constexpr (kHost<R>) {
      return dep_bytes(v, r);
    } else {
      return Tensor<typename R::field_type::Elt>(dep_values(v, r), r.dims());
    }
  }
  // A nat-form dependency: (integers of type I, dims), or a pointer to host
  // bytes.
  template <class I, class R>
  static auto nat_input(const ValueReader &v, const R &r,
                        const std::string &label, size_t k) {
    if constexpr (kHost<R>) {
      return std::make_pair(std::vector<uint8_t>(dep_bytes(v, r)),
                            std::vector<size_t>{});
    } else {
      return std::make_pair(integers<I>(*r.f, dep_values(v, r), label, k),
                            r.dims());
    }
  }
  template <class I>
  static Tensor<I> nat_arg(
      const std::pair<std::vector<I>, std::vector<size_t>> &x) {
    return Tensor<I>(x.first, x.second);
  }
  static const std::vector<uint8_t> &nat_arg(
      const std::pair<std::vector<uint8_t>, std::vector<size_t>> &x) {
    return x.first;
  }

  enum DerivedBit : uint8_t { kPlain = 0, kCheckedBit = 1, kUncheckedBit = 2 };
  template <class T>
  Ref<F, T, Committed> derived(std::string nm, const Lin<F> &e,
                               DerivedBit bit) {
    Node nd = base(Kind::kDerived, std::move(nm), type_in<F, T>(), Shape(e.dims()));
    nd.deps = e.deps();
    if (!in_witness_pass()) {
      nd.set_extras().descr = describe_lin(e);
      // The Boolean check enters the description.
      if (bit != kPlain) put_u64(nd.set_extras().descr, bit);
    }
    auto r = std::make_shared<compiler::LinRecipe<F>>();
    r->f = f_;
    r->e = e;
    const size_t id = add_recipe(std::move(nd), std::move(r));
    set_def(id, Affine<F>{e});
    if (bit == kCheckedBit) checked_derived_.push_back(id);
    if (bit == kUncheckedBit) unchecked_bits_.push_back(id);
    return ref<T, Committed>(id, Shape(e.dims()));
  }

  // A derived view whose coordinate i is SRC[i] = (node, index), or zero
  // for kZeroCoordinate: the Lin sum over its source nodes of
  // Gather(node)(node), and a generator that copies. A source that is itself
  // a wiring view is read through to its own sources, so chained views
  // never nest. Its type is the parts' common type (Bit, Subfield), Field
  // otherwise.
  Ref<F> wiring(std::string nm, const ViewSource &view) {
    if (view.empty()) fail("view '" + nm + "' has no coordinates");
    // Runs of coordinates read one node, looked up once per run.
    ViewSource src;
    size_t last = kZeroCoordinate;
    const ViewSource *through = nullptr;
    view.each([&](size_t, size_t id, size_t at, size_t n, ptrdiff_t step) {
      if (id != last) {
        last = id;
        const auto d = defs_.find(id);
        const auto *w = d == defs_.end() ? nullptr : std::get_if<Wiring>(&d->second);
        through = w == nullptr ? nullptr : &w->srcs;
      }
      if (through != nullptr)
        src.push_through(*through, at, n, step);
      else
        src.push(id, at, n, step);
    });
    const std::vector<size_t> order = src.nodes();
    std::optional<Base> common;
    bool mixed = false;
    for (size_t id : order) {
      const Node &p = g_->nodes.at(id);
      if (p.domain != index || p.fobj != fobj)
        fail("view '" + nm + "' reads '" + p.name +
             "', which is not a value of domain " + name);
      if (common && *common != p.type.base) mixed = true;
      common = p.type.base;
    }
    if (order.empty()) fail("view '" + nm + "' reads no value");
    const Type type =
        !mixed && (*common == Base::kBit || *common == Base::kSubfield)
            ? Type{*common}
            : Type{Base::kField};
    Node nd = base(Kind::kDerived, std::move(nm), type, src.size());
    // Its sources in order of first appearance: the dependencies of its
    // affine form (wiring_lin), whose gathers read no other node.
    nd.deps = order;
    if (!in_witness_pass())
      nd.set_extras().descr = describe_lin(wiring_lin(src));
    auto r = std::make_shared<compiler::WiringRecipe<F>>();
    r->f = f_;
    r->src = src.map();
    const size_t n = src.size();
    const size_t id = add_recipe(std::move(nd), std::move(r));
    set_def(id, Wiring{std::move(src)});
    return ref(id, n);
  }

  // The affine form of the wiring SRC (its sources read through no other
  // wiring): per source, in order of first appearance, Gather(source) of
  // the coordinates it fills.
  Lin<F> wiring_lin(const ViewSource &src) const {
    const std::vector<size_t> order = src.nodes();
    std::map<size_t, std::vector<size_t>> idx;
    for (size_t id : order)
      idx.emplace(id, std::vector<size_t>(src.size(), kGatherNone));
    src.each([&](size_t i, size_t id, size_t at, size_t n, ptrdiff_t step) {
      if (id == kZeroCoordinate) return;
      std::vector<size_t> &x = idx.at(id);
      for (size_t k = 0; k < n; ++k) x[i + k] = at + k * size_t(step);
    });
    Lin<F> e;
    for (size_t id : order) {
      const Lin<F> t = Gather(*f_, idx.at(id), g_->nodes.at(id).n)(ref_of(id));
      e = e.terms.empty() ? t : e + t;
    }
    return e;
  }

  // Sets value ID's definition, once; the indexes below follow it. A
  // witness pass (core.h) keeps no affine or wiring index: only the compile
  // (lowering, placement, the MAC's and the link's checks) reads them.
  void set_def(size_t id, ValueDef<F> d) {
    if (defs_.count(id))
      fail("value '" + g_->nodes.at(id).name + "' is defined twice");
    const bool indexed = !in_witness_pass();
    std::visit(
        [&](const auto &x) {
          using T = std::decay_t<decltype(x)>;
          if constexpr (std::is_same_v<T, Affine<F>>) {
            if (indexed) lins_[id] = x.lin;
          } else if constexpr (std::is_same_v<T, Wiring>) {
            if (!indexed) return;
            lins_[id] = wiring_lin(x.srcs);
            wiring_[id] = x.srcs;
          } else if (g_->nodes.at(id).kind == Kind::kPublicCompute) {
            pub_exprs_[id] = x.e;
          } else {
            exprs_[id] = x.e;
          }
        },
        d);
    defs_.emplace(id, std::move(d));
  }

  Graph *g_;
  SystemCore *sys_;
  const F *f_;
  std::vector<CircuitDecl> circuits_;
  std::vector<AffineDecl> affine_;
  std::vector<PredDecl> preds_;
  std::vector<QuadDecl> quads_;
  std::vector<BatchDecl> batches_;
  std::vector<MergeDecl> merges_;
  // Each value's definition (set_def): the one source of truth.
  std::map<size_t, ValueDef<F>> defs_;
  // Indexes of the definitions by form, written by set_def only: the
  // affine form of every affine or wiring definition (as_lin); the
  // derived values defined by an expression (bit_from_unchecked over a
  // non-affine expression: circuits only); the public values defined by
  // an expression (public_expr).
  std::map<size_t, Lin<F>> lins_;
  std::map<size_t, ExprPtr<F>> exprs_;
  std::map<size_t, ExprPtr<F>> pub_exprs_;
  std::vector<size_t> checked_derived_;  // derive(Bit{}): x (x - 1) = 0
  // The link in the exponent whose odd side this domain is (mac.h's link),
  // and the one whose binary side it is (its circuit).
  std::shared_ptr<const LinkSpec<F>> link_;
  std::shared_ptr<const LinkTree<F>> link_tree_;
  Placement bit_pin_ = Placement::kAuto;  // pin_bit_checks
  std::vector<size_t> unchecked_bits_;   // bit_from_unchecked
  std::map<size_t, compiler::WordSelect> views_;  // bit view -> its words
  // after_challenge's memo, by node id.
  mutable std::vector<uint8_t> chal_memo_;
  // The bit views of priv(e) values stored as words whose words a program
  // fills, keeping its packed bits under the view (expr_advice).
  std::set<size_t> packed_views_;
  // Index of the wiring definitions (concat, gather): each coordinate's
  // (node, index); written by set_def only.
  std::map<size_t, ViewSource> wiring_;
  // The records of public-table selections and lookups (note_table_record).
  std::vector<TableRecord> table_records_;
  std::vector<RangeRequest<F>> requests_;
  // The request bounds the current mod_q pass prices quotient tables
  // against (snapshot_quotient_tables).
  std::optional<std::vector<RequestBound>> quotient_tables_;
  std::map<size_t, Lin<F>> bound_;            // bound node -> its view
  std::map<size_t, std::string> bound_note_;  // report line of a binding
  std::vector<RangeTableStats> range_tables_;
  // The domain's LogUp challenge alpha:<D>, which the assert_in and range
  // lowerings share: declared by
  // the first of them, and T_max, the range tables' bound its excluded set
  // reads (0 until the range lowering sets it).
  std::optional<Ref<F, Field, Public>> logup_alpha_;
  std::shared_ptr<Bound> logup_tmax_ = std::make_shared<Bound>(0);
  Bound max_table_ = 0;
  // Each costed predicate's circuit cost (quad terms, layers), by its
  // expression and assert_true flag: a system compiled again (a bench
  // compiles its relation, then its system) costs no predicate twice
  // (compiler/compiled_domain.h, place_predicates).
  mutable std::map<std::pair<const ExprNode<F> *, bool>,
                   std::pair<size_t, size_t>>
      pred_terms_;
};

namespace internal {
template <class F, class Body, class... In>
std::invoke_result_t<Body, const In &...> assertion(const Domain<F> &D,
                                                     Body body,
                                                     const In &...in) {
  if (D.sys_ == nullptr) fail("domain " + D.name + " belongs to no system");
  return assertion(*D.sys_, body, in...);
}
}  // namespace internal

// A lowering's advice value of type T over the handles REFS: kind K's
// closure (compiler::RecipeFn) wrapped as Domain::declare_advice wraps a
// closure.
template <class F, class T, class K, class... R>
struct AdviceRecipe final
    : compiler::RecipeKind<F, AdviceRecipe<F, T, K, R...>> {
  std::string label;
  std::vector<size_t> dims;
  std::tuple<R...> refs;
  typename K::Params p;
  template <class A>
  void io(A &a) {
    a(label, dims, refs, p);
  }
  compiler::WordSource<F> word_source(
      const compiler::RecipeEnv &env) const override {
    return Domain<F>::template advice_source<T>(
        this->f, label, Shape(dims), Deps<R...>{refs}, K::make(p, *this->f, env));
  }
  NodeGen<F> gen(const compiler::RecipeEnv &env) const override {
    NodeGen<F> g;
    g.eval = Domain<F>::advice_eval(this->f, word_source(env),
                                    Shape(dims).size());
    return g;
  }
};
// The same over a list of handles of F, the nodes IDS.
template <class F, class K>
struct ListAdviceRecipe final
    : compiler::RecipeKind<F, ListAdviceRecipe<F, K>> {
  std::vector<size_t> ids;
  typename K::Params p;
  template <class A>
  void io(A &a) {
    a(ids, p);
  }
  NodeGen<F> gen(const compiler::RecipeEnv &env) const override {
    NodeGen<F> g;
    g.eval = Domain<F>::list_eval(this->f, ids, K::make(p, *this->f, env));
    return g;
  }
};
// A lowering's public computation over the handles REFS (Domain::pub_in).
template <class F, class K, class... R>
struct PubRecipe final : compiler::RecipeKind<F, PubRecipe<F, K, R...>> {
  std::string label;
  std::tuple<R...> refs;
  typename K::Params p;
  template <class A>
  void io(A &a) {
    a(label, refs, p);
  }
  NodeGen<F> gen(const compiler::RecipeEnv &env) const override {
    NodeGen<F> g;
    g.eval = Domain<F>::pub_eval(this->f, label, refs, K::make(p, *this->f, env));
    return g;
  }
};
// A statement codec of kind K (Domain::pub_in with a recipe_fn codec):
// K::make(params, field, env) returns the predicate over the value's
// elements (its bytes, KBYTES).
template <class F, class K, bool kBytes>
struct CodecRecipe final
    : compiler::RecipeKind<F, CodecRecipe<F, K, kBytes>> {
  typename K::Params p;
  template <class A>
  void io(A &a) {
    a(p);
  }
  NodeGen<F> gen(const compiler::RecipeEnv &env) const override {
    NodeGen<F> g;
    auto pred = K::make(p, *this->f, env);
    if constexpr (kBytes) {
      g.accepts_bytes = [pred](const std::vector<uint8_t> &v) {
        return pred(v) ? kAccepted : kRejected;
      };
    } else {
      g.accepts = [pred](const std::vector<typename F::Elt> &v) {
        return pred(v) ? kAccepted : kRejected;
      };
    }
    return g;
  }
};
// A lowering's challenge uniform in F minus the set kind K's closure builds
// (Domain::challenge_outside).
template <class F, class K>
struct OutsideRecipe final : compiler::RecipeKind<F, OutsideRecipe<F, K>> {
  typename K::Params p;
  template <class A>
  void io(A &a) {
    a(p);
  }
  NodeGen<F> gen(const compiler::RecipeEnv &env) const override {
    NodeGen<F> g;
    g.sample =
        Domain<F>::outside_sample(this->f, ExcludedSet<F>(K::make(p, *this->f, env)));
    return g;
  }
};

template <class F, class RSF, class S>
class DomainImpl;

// A domain's generator GEN as the system of field set S runs it: each
// closure's elements wrapped in S::Value.
template <class S, class F>
Generator<S> wrap_generator(NodeGen<F> gen) {
  using G = Generator<S>;
  typename G::Closure fn;
  int closures = 0;
  auto set = [&](auto f) {
    fn = std::move(f);
    ++closures;
  };
  if (gen.eval)
    set(typename G::Eval([e = std::move(gen.eval)](const ValueStore<S> &v) {
      return S::template wrap<F>(e(v));
    }));
  if (gen.sample)
    set(typename G::Sample([s = std::move(gen.sample)](RandomEngine &rng,
                                           const ValueStore<S> &v) {
      return S::template wrap<F>(s(rng, v));
    }));
  if (gen.accepts)
    set(typename G::Accepts([a = std::move(gen.accepts)](
                                const typename S::Value &v) {
      return a(S::template get<F>(v));
    }));
  if (gen.accepts_bytes)
    set(typename G::AcceptsBytes(std::move(gen.accepts_bytes)));
  if (gen.bits) set(typename G::Bits(std::move(gen.bits)));
  if (closures > 1) fail("a node's generator has two closures");
  return G(std::move(fn), std::move(gen.recipe));
}

// The domain of field F in a system of field set S, with its profile's
// Reed-Solomon factory RSF and Ligero parameters: the implementation
// ConstraintSystem::domain creates, which compiles the domain.
template <class F, class RSF, class S>
class DomainImpl final : public Domain<F>, public DomainBase<S> {
 public:
  using Hash = typename S::Hash;
  static_assert(S::template kListed<F>,
                "a domain's field is one of the system's fields: list its "
                "type in System<Fields...>");
  DomainImpl(BasicGraph<S> *g, SystemCore *sys,
             const DomainProfile<F, RSF, Hash> &p, std::string nm, int idx)
      : Domain<F>(g, sys, p.f, std::move(nm), idx, S::template index<F>(),
                  p.has_subfield, p.prime),
        bg_(g),
        p_(p) {
    this->no_bit_packing = p.no_bit_packing;
  }

  const DomainProfile<F, RSF, Hash> &profile() const { return p_; }
  std::optional<uint64_t> round_budget() const override {
    if (!p_.target || p_.target->own_round_fallback) return std::nullopt;
    return round_goal().budget(compiler::field_order(*p_.f));
  }
  std::vector<uint64_t> field_order_limbs() const override {
    return compiler::field_order(*p_.f).limbs;
  }
  // The profile's target as an exact number (compiler::RoundGoal): its
  // half-bit rung, or the last rung SET_NUM / (M - 1), M the order of the
  // smallest field among the system's domains (this domain's alone without
  // a system).
  compiler::RoundGoal round_goal() const {
    if (!p_.target) fail("domain " + this->name + ": no per-round target");
    compiler::RoundGoal g;
    if (p_.target->set_num == 0) {
      g.half = compiler::target_half(*p_.target);
      return g;
    }
    if (p_.target->own_round_fallback)
      fail("domain " + this->name + ": the target " +
           std::to_string(p_.target->set_num) +
           " over the challenge set has no fallback");
    compiler::FieldOrder m = compiler::field_order(*p_.f);
    if (const SystemCore *s = this->core_system())
      for (const DomainCore *d : s->domain_list()) {
        const compiler::FieldOrder o{d->field_order_limbs()};
        if (!o.limbs.empty() && !m.le(o)) m = o;
      }
    g.num = p_.target->set_num;
    g.den = m.minus_one();
    g.half = compiler::RoundGoal::half_below(g.num, g.den);
    return g;
  }
  uint64_t budget_at(size_t half) const override {
    return compiler::power_budget(compiler::field_order(*p_.f), half, 1);
  }
  size_t target_half_max() const override {
    return 128 * compiler::field_order(*p_.f).limbs.size() + 2;
  }
  std::string field_name() const override { return p_.field_name; }
  const compiler::PlacementRates &rates() const override { return p_.rates; }

  std::unique_ptr<CompiledDomainBase<S>> compile(
      const CompilePlan &plan, const DomainSource *source) const override;
  std::unique_ptr<CompiledDomainBase<S>> load(
      const CompilePlan &plan, const compiler::RuntimeFile &rt,
      const std::string &prefix, compiler::RuntimeRole role) const override;
  void describe_profile(std::vector<uint8_t> &out) const override {
    put_str(out, this->name);
    put_u64(out, uint64_t(this->index + 1));
    put_u64(out, this->field_id);
    const auto id = FieldValues<F>::identity(*p_.f);
    put_u64(out, id.size());
    out.insert(out.end(), id.begin(), id.end());
    put_str(out, p_.field_name);
    put_u64(out, p_.rate);
    put_u64(out, p_.nreq);
    put_u64(out, p_.list_radius ? 1 : 0);
    put_u64(out, p_.t);
    put_u64(out, uint64_t(p_.masking));
    put_u64(out, p_.block_enc ? 1 : 0);
    // The Ligero chooser's inputs (compiler/ligero_choice.h): the target,
    // the block grid and its cap; its outputs (block_enc, t, the masking)
    // are computed again on a hit and checked through the system digest.
    // The target's whole bits, and its half bits when it has a half.
    put_u64(out, p_.target_half() / 2);
    if (p_.target_half() % 2 != 0) {
      put_str(out, "ligero.target_half_bits");
      put_u64(out, p_.target_half());
    }
    if (p_.target && compiler::target_names_fallback(*p_.target)) {
      put_str(out, "ligero.target_own_round_fallback");
      put_u64(out, p_.target->own_round_fallback);
    }
    if (p_.target && p_.target->set_num != 0) {
      put_str(out, "ligero.target_set_num");
      put_u64(out, p_.target->set_num);
    }
    if (p_.selector_free) put_str(out, "batch.selector_free");
    if (p_.target && p_.polynomial_test)
      put_str(out, "ligero.polynomial_test");
    if (p_.target && p_.polynomial_test && p_.evaluation_test)
      put_str(out, "ligero.evaluation_test");
    if (p_.target && p_.polynomial_test && p_.evaluation_test &&
        p_.column_grind_bits != 0) {
      put_str(out, "ligero.column_grind");
      put_u64(out, p_.column_grind_bits);
      put_u64(out, uint64_t(p_.column_grind_gain));
    }
    if (p_.target && p_.min_skip_width > 1) {
      put_str(out, "round-target.policy");
      put_u64(out, p_.min_skip_width);
    }
    if (p_.target && p_.polynomial_test && p_.rate_max > p_.rate) {
      put_str(out, "ligero.rate_search");
      put_u64(out, p_.rate_max);
      put_u64(out, p_.work_percent);
      put_u64(out, p_.saving_percent);
      if (p_.saving_per_work_percent != 0) {
        put_str(out, "ligero.rate_search.saving_per_work");
        put_u64(out, p_.saving_per_work_percent);
      }
    }
    if (p_.leaf_salt_bytes != 0) {
      put_str(out, "ligero.leaf_salt_bytes");
      put_u64(out, p_.leaf_salt_bytes);
    }
    if (p_.single_hand) put_str(out, "gkr.single_hand");
    if (p_.product_free) put_str(out, "commitment.product_free");
    put_u64(out, uint64_t(p_.block_grid));
    put_u64(out, p_.max_block_enc);
    if (p_.block_enc_fixed != 0) {
      put_str(out, "ligero.block_enc_fixed");
      put_u64(out, p_.block_enc_fixed);
    }
    put_u64(out, p_.has_subfield ? 1 : 0);
    put_u64(out, uint64_t(p_.prime));
    put_u64(out, p_.d_max);
    put_u64(out, p_.unpacked_s0 ? 1 : 0);
    if (p_.no_skip) put_str(out, "batch.no_skip");
    if (!p_.bit_phase) put_str(out, "batch.no_bit_phase");
    if (p_.no_bit_packing) put_str(out, "no-bit-packing");
    // The placement rates as IEEE-754 bit patterns.
    auto put_double = [&out](double x) {
      uint64_t b;
      std::memcpy(&b, &x, sizeof(b));
      put_u64(out, b);
    };
    const compiler::PlacementRates &r = p_.rates;
    put_str(out, r.source);
    for (double x : {r.commit_full, r.commit_sub, r.gkr_term, r.triple,
                     r.triple_b, r.triple_row, r.triple_row_b,
                     r.triple_hash, r.triple_fixed, r.triple_fixed_b})
      put_double(x);
    put_u64(out, r.batch.size());
    for (const auto &b : r.batch) {
      put_u64(out, uint64_t(b.eval));
      for (double x : {b.fixed, b.mul, b.add, b.mac, b.lane_lookup,
                       b.lane_mul, b.lane_term, b.lin, b.map_mul, b.map_add,
                       b.map_mac, b.region})
        put_double(x);
    }
    put_u64(out, r.stage.chains.size());
    for (const auto &c : r.stage.chains) {
      put_u64(out, c.chain.size());
      for (size_t d : c.chain) put_u64(out, d);
      for (double x : {c.fixed_p, c.coord_p, c.other_p, c.fixed_v, c.coord_v,
                       c.other_v})
        put_double(x);
    }
  }
  void lower_ranges(compiler::ConstraintSystemBuilder<S> &b) override {
    compiler::lower_ranges(static_cast<Domain<F> &>(*this), b);
  }

 protected:
  size_t add_node(Node nd, NodeGen<F> gen) const override {
    return bg_->add(std::move(nd), wrap_generator<S>(std::move(gen)));
  }

 private:
  friend class compiler::CompiledDomain<F, RSF, S>;
  BasicGraph<S> *bg_;
  DomainProfile<F, RSF, Hash> p_;
};

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_DOMAIN_H_
