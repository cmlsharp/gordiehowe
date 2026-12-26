// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: a compiled domain's V2 proof format as plain data, for the
// plan export (compiler/v2_export.h builds it from the compiled domain,
// compiler/plan_export.h writes it). Every number is the compiler's own
// value: LigeroParam's layout, the tableau choice, the circuit's layers,
// the transcript's stream budget and grants.
//
// Counts are in field elements unless a name says bytes. A challenge
// point's STREAM_BYTES is the bytes of its stream it may read before the
// transcript is marked exhausted (random/transcript.h): the digest length
// plus kFSStreamExtraBytes plus the point's grants.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_V2_RECORD_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_V2_RECORD_H_

#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace proofs::gordiehowe {

struct V2DomainRecord {
  // COUNT challenge points of one form, each a verifier message:
  //   kField    ELEMENTS field elements, each uniform in the field;
  //   kOutside  one field element uniform in the field without EXCLUDED,
  //             by rejection of whole field elements on the point's
  //             stream. A natural n of EXCLUDED denotes the field element
  //             n * 1 (the image of n under the canonical map from the
  //             naturals); only 0 and 1 occur;
  //   kColumns  CHOOSE distinct naturals below OF.
  // A COUNT above one is used only for the round points of a sumcheck: a
  // single-hand GKR layer's (COUNT = logw), a batch's multilinear rounds
  // and its bit phase's. Each of them follows its round's message, so the
  // points are not consecutive verifier messages; the protocol gives the
  // interleaving and the record the count. Every other point has COUNT one.
  // ELEMENT_BYTES is the field's serialized element size, the bytes one
  // draw of an element without rejection reads.
  // A ground point (GRIND = w, 1 to kMaxGrindBits; 0: none; random/
  // transcript.h's grind): the prover's nonce of NONCE_BYTES bytes
  // (grind_nonce_bytes(w, digest)) is written to the transcript right
  // before the point; the point's first ceil(w / 8) stream bytes are its
  // grind test, which passes iff their first w bits (most significant bit
  // of the first byte first) are zero, and the point's draws read the
  // stream after them. STREAM_BYTES counts the test's bytes.
  struct Point {
    enum Kind { kField, kOutside, kColumns } kind = kField;
    std::string name;
    size_t count = 1;
    size_t elements = 1;
    std::vector<uint64_t> excluded;
    size_t choose = 0, of = 0;
    size_t element_bytes = 0, stream_bytes = 0;
    unsigned grind = 0;
    size_t nonce_bytes = 0;
    bool operator==(const Point &) const = default;
  };
  // COUNT prover messages of ELEMENTS field elements each; a COUNT above
  // one is one message per round of a sumcheck, each before its round's
  // point.
  struct Message {
    std::string name;
    size_t elements = 0, count = 1;
    bool operator==(const Message &) const = default;
  };
  // COUNT rounds of one error each, exact:
  //   kField  NUM / |K| + NONZERO / (|K| - 1);
  //   kPower  NUM / |K|^POWER;
  //   kRatio  NUM / DEN;
  // each times 2^-GRIND (a ground point's round: GRIND its bits; 0: none).
  // NUM and DEN are decimal naturals of any size.
  struct Round {
    enum Kind { kField, kPower, kRatio } kind = kField;
    std::string name;
    size_t count = 1;
    std::string num = "0", den = "0";
    uint64_t nonzero = 0;
    size_t power = 1;
    unsigned grind = 0;
    bool operator==(const Round &) const = default;
  };

  // The domain's per-round target and strengthening policy: the target
  // 2^-(HALF / 2), its numerator floor(|K| / 2^(HALF / 2)) (the largest B
  // with B / |K| at most the target), and the policy
  // (DomainProfile::min_skip_width). HALF is 0 for a domain without a
  // target.
  // On the ladder's last rung the target is TARGET_SET_NUM / TARGET_DEN
  // exactly (TARGET_DEN in decimal: one less than the order of the smallest
  // field among the system's domains), HALF is the largest half-bit rung
  // that is no smaller than it, and TARGET_NUM the largest B with B / |K|
  // at most it; TARGET_SET_NUM is 0 on a half-bit rung. TARGET_NONZERO is
  // the largest numerator a round over |K| - 1 may have, as TARGET_NUM is
  // over |K|.
  size_t target_half = 0;
  uint64_t target_num = 0, target_nonzero = 0, target_set_num = 0;
  std::string target_den;
  unsigned min_skip_width = 1;
  // The domain's own rounds besides the opening test's (DomainPlan::
  // own_rounds), as rounds of kind kField; a ground phase's with its
  // grind (CompilePlan::phase_grind).
  std::vector<Round> own_rounds;

  // The evaluation test (LigeroMode::poly_evaluation; ligero/
  // ligero_param.h, "The evaluation test").
  struct Eval {
    bool on = false;
    // The code length (leaves), the dimension, the batching degree, the
    // cutoff, the opened columns, the blinding cells per row, the cube's
    // positions k - blinding and its variables ceil(log2 kappa).
    size_t N = 0, k = 0, s = 0, a = 0, t = 0, blinding = 0, kappa = 0, nu = 0;
    // Whether the first round's challenge is drawn from the field without
    // one (kappa no power of two).
    bool first_restricted = false;
    // The committed rows and their roles, as row indices: fstar, the mask
    // rows R and R', the first witness row; the witness rows, of
    // which the first PREFIX_ROWS are the subfield rows of the prefix-row
    // test.
    size_t rows = 0, fstar = 0, mask_r = 0, mask_r1 = 0;
    size_t first_witness = 0, witness_rows = 0, prefix_rows = 0;
    // The committed witness cells (LigeroParam::nw), KAPPA per witness
    // row in row order; the cells of the prefix rows (the first
    // PREFIX_CELLS committed cells, each a subfield element), of which the
    // first PREFIX_MASKS are the subfield-masks stages' masks.
    size_t witness_cells = 0, prefix_cells = 0, prefix_masks = 0;
    // Whether the column round counts the prefix-row test's term
    // C(k - 1 + s, t) beside C(a - 1, t): exactly when the layout has
    // prefix cells (compiled_domain.h's prefix_term). The export refuses a
    // domain where this differs from PREFIX_CELLS != 0
    // (v2_domain_unsupported).
    bool subfield_rows = false;
    // The product constraints (0: the test admits none).
    size_t nq = 0;
    // The linear constraints the test batches (alphal's elements).
    size_t linear_rows = 0;
    // A leaf: the hash of the tag byte, SALT_BYTES of salt and the
    // column's entry in every row, rows 0 .. ROWS - 1 in order, each
    // ELEMENT_BYTES. The proof holds the entries of rows FIRST_SENT_ROW ..
    // ROWS - 1 (the verifier computes fstar's and R's), an entry in
    // the subfield in SUBFIELD_BYTES.
    size_t salt_bytes = 0, element_bytes = 0, subfield_bytes = 0;
    size_t first_sent_row = 0, sent_rows = 0;
    // The test's challenge points, prover messages and rounds, each list
    // in transcript order.
    std::vector<Point> points;
    std::vector<Message> messages;
    std::vector<Round> rounds;
    bool operator==(const Eval &) const = default;
  } eval;

  // GKR by the single-hand sumcheck with a linear terminal (sumcheck/
  // single_hand.h), one circuit.
  struct Layer {
    // The rounds (bits of a wire index), the layer's wires (its inputs),
    // its outputs (the wires of the layer above, or the circuit's
    // outputs), its terms, its assertion terms (coefficient zero), the
    // gates with an assertion term and the most assertion terms on one
    // gate.
    size_t logw = 0, wires = 0, outputs = 0, terms = 0, assertions = 0;
    size_t assertion_gates = 0, max_gate_assertions = 0;
    // The layer in the GKR certificate (ghc_gkr.h's sections layer<d> and
    // GkrCertificate::wires at depth d + 1): CERT_LAYER = d.
    size_t cert_layer = 0;
    // The assertion terms in the order of their weights: entry i is the
    // term the i-th assertion weight of the layer's weights point
    // multiplies, as (gate, the term's index among the gate's terms in the
    // certificate's layer). ASSERTIONS entries; empty when the domain
    // recorded no certificate. Not part of the plan: the export writes it
    // to a file of its own (v2_assertion_order_text).
    std::vector<std::pair<uint32_t, uint32_t>> assertion_terms;
    // The layer's challenge points in order: the weights point, LOGW round
    // points, the terminal's point.
    std::vector<Point> points;
    bool operator==(const Layer &) const = default;
  };
  struct SingleHand {
    bool on = false;
    // The circuit's outputs (Circuit::nv), the layers from the outputs,
    // the point of the last alpha, the committed pads (2 logw + 4 per
    // layer: a pair per round, then p_A, p_B, p_AB, p_D) and the sent
    // elements (2 logw + 3 per layer: a pair per round, then d, then m_A
    // and m_B). The pads are PADS consecutive committed cells, the layers'
    // in order, the first at the committed index PAD_START.
    size_t outputs = 0;
    std::vector<Layer> layers;
    Point last_alpha;
    size_t pads = 0, messages = 0, pad_start = 0;
    bool operator==(const SingleHand &) const = default;
  } single;

  // The link in the exponent on its odd domain (link.h; compiled_domain.h's
  // link step), after the GKR sumcheck on the domain's branch, in
  // transcript order: the label "gordiehowe.link.eta", the point ETA (one
  // element outside {0}), the message MU (one element), in the rescaled
  // case the point ALPHA (ELEMENTS elements, each outside {0}, drawn in
  // turn by rejection on the point's stream), the message of ADVICE_BYTES
  // bytes (the masked quotient bits), and the label "gordiehowe.link.tree";
  // then, on the same branch, the binary domain's link circuit's sumcheck
  // in the binary field (that domain's LINK_SINGLE).
  struct Link {
    bool on = false, rescaled = false;
    Point eta;
    Message mu;
    Point alpha;
    size_t advice_bytes = 0;
    bool operator==(const Link &) const = default;
  } link;
  // On the binary domain of a link, its circuit's single-hand GKR, run on
  // the odd domain's branch after LINK; its pads are root-own committed
  // cells of this domain from PAD_START. OUTPUTS, LAYERS and the points as
  // SINGLE's.
  SingleHand link_single;

  // A batch's zerocheck (compiler/field_skip.h), the plan's batch record
  // (v2_export.h's v2_batch_fields). The relation Q over OPERANDS operands
  // as its monomials at gamma = 1: each a coefficient class (+1, -1, or 0
  // for any other coefficient) and its operand indices, with repetition;
  // no monomial is constant. PARTS relations are merged in it (1: none).
  // SELECTOR_FREE: the verifier's claim form in the multilinear rounds
  // (MaskedFieldSkip::selector_free). LINEAR_TERMINAL: the zerocheck ends
  // in the linear terminal.
  // The pads are PADS consecutive circuit inputs from PAD_INPUT; with the
  // linear terminal they are also PADS consecutive committed cells, the
  // first at the committed index PAD_START (0 otherwise). Their
  // places, as offsets in that block, in order: SKIP_PADS for the skip
  // values from offset 0; ROUND_PADS = DEGREE per round (ROUNDS rounds)
  // from offset SKIP_PADS; the OPERANDS terminal pads p_1 .. p_k from
  // offset TERMINAL_PAD; with the linear terminal the D - 1 masks p_D,k
  // from offset D_PAD and TOP_PADS cells p_top, one per merged relation,
  // from offset TOP_PAD (D_PAD + D - 1); then BIT_PADS = 2 per bit-phase round from offset BIT_PAD
  // (both 0 without a bit phase).
  // POINTS, MESSAGES: the reduction's challenge points and prover messages,
  // each list in transcript order (v2_batch_fields interleaves them); a
  // COUNT above one is that many rounds, each round's message before its
  // point. CHARGES: the batch's rounds in transcript order as the compiler
  // charges them (CompiledDomain::own_rounds lists the same rounds per
  // domain, by kind).
  struct BatchShape {
    std::string name;
    size_t operands = 0, degree = 0, rounds = 0, width = 0, parts = 1;
    size_t bit_phase_rounds = 0;
    bool linear_terminal = false, coordinate_points = false;
    bool selector_free = false;
    size_t pads = 0, pad_input = 0, pad_start = 0;
    size_t skip_pads = 0, round_pads = 0;
    size_t terminal_pad = 0, d_pad = 0, top_pad = 0, top_pads = 0;
    size_t bit_pad = 0, bit_pads = 0;
    std::vector<std::pair<int, std::vector<unsigned>>> monomials;
    // Whether Q has a monomial of degree 1, and of degree 2.
    bool linear_monomial = false, quadratic_monomial = false;
    std::vector<Point> points;
    std::vector<Message> messages;
    std::vector<Round> charges;
    bool operator==(const BatchShape &) const = default;
  };
  std::vector<BatchShape> batches;

  // The commitment without product constraints
  // (DomainProfile::product_free): the Frobenius response of the squaring
  // chains (tree_zk.h's TreeRows::frobenius), when the layout has chain
  // cells: RELATIONS relations y = x^2, one challenge point of one element
  // per relation after the root's point, one sent element, two committed
  // cells (the mask r and its square), and two rows of the opening test's
  // linear test. The relations are those of STAGES squaring-chain stages
  // (the stages with chain cells), each over a base field of degree
  // BASE_DEGREE over the prime field. MIXED_BASE_DEGREES: the stages'
  // base degrees differ, which the record cannot state (BASE_DEGREE is
  // then the first stage's, and the export refuses the system).
  struct Frobenius {
    bool on = false;
    size_t relations = 0, stages = 0, base_degree = 0;
    bool mixed_base_degrees = false;
    Point point;
    bool operator==(const Frobenius &) const = default;
  } frobenius;
  bool product_free = false;

  bool operator==(const V2DomainRecord &) const = default;
};

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_V2_RECORD_H_
