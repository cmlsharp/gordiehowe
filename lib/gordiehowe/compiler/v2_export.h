// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the V2 proof format's records of the plan export.
//
// v2_domain_record builds a compiled domain's record (v2_record.h) from its
// plan, circuit and tableau; the *_term functions print it as fields of the
// plan's `Domain` (plan_export.h), each a tagged alternative whose default,
// written by leaving the field out, is the published form:
//
//   openingTest := .eval { .. }         the evaluation test (default .v1)
//   gkrForm     := .singleHand { .. }   the single-hand GKR (default .twoHand)
//   commitment  := .productFree { .. }  no product constraint (default
//                                       .products)
//   roundTarget := some { .. }          the per-round target and the policy
//   ownRounds   := [ .. ]               the domain's own rounds, exact (a
//                                       ground phase's with `grind`)
//   link        := some { .. }          a link's step on its odd domain:
//                                       eta, mu, the rescalings, and the
//                                       masked quotients' bytes
//   linkCircuit := .singleHand { .. }   the link circuit's GKR on its
//                                       binary domain
//
// and of the plan: `sealing := .sealed { .. }` (default .none; the field
// is not named `seal`, a command keyword of Lean),
// `canonicalColumns := true` (default false) and `phaseGrinds := [ .. ]`
// (default []: the ground phases, each `{ phase, bits, nonceBytes }`,
// CompilePlan::phase_grind). A point of a record with `grind := w` (and
// `nonceBytes`) is a ground point (v2_record.h's Point), a round with
// `grind := w` has its error times 2^-w. A domain of the published
// format has none of them, so its plan's text does not change.
//
// and of a batch (v2_batch_fields): `selectorFree := true` (default false,
// the prefixed claim), `terminal := .linear { .. }` (default .products)
// with the pads' places, `bitPhaseRounds`, the reduction's `transcript` and
// its `charges`. A batch with no multilinear round (rounds = 0) has no
// zerocheck point: its transcript has no `batch.point` move and its charges
// no `batch.point` round. A batch that draws its zerocheck point one
// coordinate per challenge point (`point := .coordinates`) has in its
// place one `batch.coordinate` move of one element with count n, and the
// round `batch.coordinate` n times at 1 / |K|.
//
// v2_system_unsupported names what the export does not cover, and the
// export refuses such a system for that reason before it writes anything:
// a gap of the program that names a part of the V2 format the export does
// not model (program_builder.h); and of a batch
// (v2_batch_unsupported): a
// zerocheck point drawn one coordinate per challenge point under the
// product terminal, several relations merged under the linear terminal
// (with either point form), the linear terminal with the prefixed claim or the
// selector-free claim with product cells (the claim and the terminal are
// exported in the two combinations that are a format: prefixed with
// product cells, selector-free with the linear terminal), and a linear
// terminal at skip width 1; and of a domain (v2_domain_unsupported): a
// Frobenius response over squaring-chain stages of different base degrees.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_V2_EXPORT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_V2_EXPORT_H_

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

#include "circuits/compiler/gkr_certificate.h"
#include "gordiehowe/compiler/field_skip.h"
#include "gordiehowe/compiler/ligero_choice.h"
#include "gordiehowe/compiler/tree_zk.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/v2_record.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "sumcheck/single_hand.h"

namespace proofs::gordiehowe::compiler {

namespace v2_export_internal {

// X in decimal.
inline std::string decimal(FieldOrder x) {
  while (x.limbs.size() > 1 && x.limbs.back() == 0) x.limbs.pop_back();
  if (x.limbs.empty()) return "0";
  constexpr uint64_t kBase = 1000000000000000000ull;  // 10^18
  std::vector<uint64_t> parts;
  while (!(x.limbs.size() == 1 && x.limbs[0] == 0)) {
    unsigned __int128 rem = 0;
    for (size_t i = x.limbs.size(); i-- > 0;) {
      const unsigned __int128 v = (rem << 64) | x.limbs[i];
      x.limbs[i] = uint64_t(v / kBase);
      rem = v % kBase;
    }
    parts.push_back(uint64_t(rem));
    while (x.limbs.size() > 1 && x.limbs.back() == 0) x.limbs.pop_back();
  }
  std::string s = std::to_string(parts.back());
  for (size_t i = parts.size() - 1; i-- > 0;) {
    const std::string p = std::to_string(parts[i]);
    s += std::string(18 - p.size(), '0') + p;
  }
  return s;
}

// A + B.
inline FieldOrder sum(const FieldOrder &a, const FieldOrder &b) {
  FieldOrder r;
  unsigned __int128 carry = 0;
  for (size_t i = 0; i < std::max(a.limbs.size(), b.limbs.size()); ++i) {
    const unsigned __int128 v =
        carry + (i < a.limbs.size() ? a.limbs[i] : 0) +
        (unsigned __int128)(i < b.limbs.size() ? b.limbs[i] : 0);
    r.limbs.push_back(uint64_t(v));
    carry = v >> 64;
  }
  if (carry != 0) r.limbs.push_back(uint64_t(carry));
  return r;
}

}  // namespace v2_export_internal

// The stream bytes of a challenge point of hash HASH that grants itself N
// elements of F (BasicTranscript::extend_point_budget_for), or none.
template <class Hash, class F>
size_t v2_point_bytes(size_t granted_elements) {
  return fs_stream_budget<Hash>() + 4 * granted_elements * F::kBytes;
}

// The V2 record of the compiled domain with plan P, circuit C and tableau
// TP over F; SUBFIELD_ROWS is whether the column round counts the
// prefix-row test's term (compiled_domain.h's prefix_term: the layout has
// prefix cells).
// CERT is the circuit's certificate (null: none recorded), whose layers the
// assertion terms are named in. LINK is the domain's link circuit (a link's
// binary domain; null otherwise): its circuit C, its index IX and its pads'
// first root-own coordinate PAD_L.
template <class F, class Hash>
struct V2LinkCircuit {
  const Circuit<F> *c = nullptr;
  const typename SingleHand<F>::Index *ix = nullptr;
  size_t pad_L = 0;
  // Its certificate (the assertion terms' order), or null.
  const GkrCertificate<F> *cert = nullptr;
};
template <class F, class Hash>
V2DomainRecord v2_domain_record(const DomainPlan &p, const Circuit<F> &c,
                                const TreePlan<F, Hash> &tp,
                                bool subfield_rows, const F &f,
                                const GkrCertificate<F> *cert,
                                const std::vector<const MaskedFieldSkip<F> *>
                                    &skips = {},
                                const V2LinkCircuit<F, Hash> *link = nullptr) {
  using Point = V2DomainRecord::Point;
  using Round = V2DomainRecord::Round;
  namespace in = v2_export_internal;
  namespace pc = polynomial_choice_detail;
  V2DomainRecord r;
  const size_t kb = F::kBytes;
  const size_t plain = v2_point_bytes<Hash, F>(0);
  auto field_point = [&](const std::string &name, size_t elements,
                         size_t granted) {
    Point x;
    x.kind = Point::kField;
    x.name = name;
    x.elements = elements;
    x.element_bytes = kb;
    x.stream_bytes = v2_point_bytes<Hash, F>(granted);
    return x;
  };
  auto outside_point = [&](const std::string &name, uint64_t excluded) {
    Point x;
    x.kind = Point::kOutside;
    x.name = name;
    x.excluded = {excluded};
    x.element_bytes = kb;
    x.stream_bytes = plain;
    return x;
  };

  r.product_free = p.product_free;
  r.target_half = p.round_target_half != 0
                      ? p.round_target_half
                      : size_t(std::llround(2 * p.target));
  r.target_num = p.round_target_num;
  r.target_nonzero = p.round_target_nonzero;
  r.target_set_num = p.round_target_set_num;
  r.target_den = p.round_target_den;
  r.min_skip_width = p.min_skip_width;
  for (const auto &x : p.own_rounds) {
    Round o;
    o.name = x.name;
    o.count = x.count;
    o.num = std::to_string(x.num);
    o.nonzero = x.nonzero;
    o.grind = x.grind;
    r.own_rounds.push_back(o);
  }

  const LigeroParam<F, Hash> &lp = *tp.param;
  if (lp.mode.evaluation()) {
    auto &e = r.eval;
    e.on = true;
    e.N = lp.block_ext;
    e.k = lp.block;
    e.s = lp.mode.poly_s;
    e.a = p.agreement;
    e.t = lp.nreq;
    e.blinding = lp.r;
    e.kappa = lp.w;
    e.nu = lp.nk;
    e.first_restricted = lp.evaluation_first_restricted();
    e.rows = lp.nrow;
    e.fstar = lp.ildt;
    e.mask_r = lp.iu;
    e.mask_r1 = lp.im;
    e.first_witness = lp.iw;
    e.witness_rows = lp.nwrow;
    e.prefix_rows = tp.prefix_rows();
    e.witness_cells = lp.nw;
    e.prefix_cells = tp.layout->prefix_padded;
    e.prefix_masks = tp.layout->prefix;
    e.subfield_rows = subfield_rows;
    e.nq = lp.nq;
    e.salt_bytes = lp.salt_bytes();
    e.element_bytes = kb;
    e.subfield_bytes = F::kSubFieldBytes;
    e.first_sent_row = lp.solved_rows();
    e.sent_rows = lp.sent_rows();
    // The linear constraints: the rows of the linear test's point but
    // gamma's (TreePlan::stream_rows).
    size_t alphal_rows = 0;
    for (const auto &sp : p.stream_points)
      if (sp.name == "ligero.alphal") alphal_rows = sp.rows;
    check(alphal_rows >= lp.ngamma(), "v2 export: the linear test's point");
    e.linear_rows = alphal_rows - lp.ngamma();
    // The transcript, in order. The first point and H1 are the commit
    // round, right after the roots; the others end the domain's branch.
    const size_t batch = lp.mode.ldt_reps * lp.nldt * (lp.mode.poly_s + 1);
    e.points.push_back(field_point("ligero.batch", batch, batch));
    e.messages.push_back({"ligero.h1", lp.mode.ldt_reps * lp.ny_ldt, 1});
    e.points.push_back(field_point("ligero.eval.gamma", alphal_rows,
                                   alphal_rows));
    e.messages.push_back({"ligero.eval.sigma", 1, 1});
    e.points.push_back(field_point("ligero.eval.rho", 1, 0));
    for (size_t j = 0; j < lp.nk; ++j) {
      e.messages.push_back({"ligero.eval.coefficients", 2, 1});
      if (j == 0)
        e.points.push_back(e.first_restricted
                               ? outside_point("ligero.eval.round1", 1)
                               : field_point("ligero.eval.round1", 1, 0));
      else
        e.points.push_back(field_point("ligero.eval.round", 1, 0));
    }
    e.messages.push_back({"ligero.eval.e", lp.ny_dot - 1 - 2 * lp.nk, 1});
    Point cols;
    cols.kind = Point::kColumns;
    cols.name = "ligero.columns";
    cols.choose = lp.nreq;
    cols.of = lp.block_ext;
    cols.element_bytes = kb;
    // The column round's grind (LigeroMode::grind_bits): its test's bytes
    // are granted to the point (BasicTranscript::ground).
    cols.grind = lp.mode.grind_bits;
    cols.nonce_bytes = lp.grind_nonce_bytes();
    cols.stream_bytes = plain + grind_test_bytes(cols.grind);
    e.points.push_back(cols);
    // The rounds: the batching round mu = C(N, k + 2s + 1) / |K|^(s + 1),
    // the test's rounds (DomainPlan::opening_rounds) and the column round
    // (C(a - 1, t) + [prefix] C(k - 1 + s, t)) / C(N, t) 2^-w at its grind
    // w (ligero_choice.h's choose_polynomial).
    Round mu;
    mu.kind = Round::kPower;
    mu.name = "ligero.batch";
    mu.num = in::decimal(pc::binomial(e.N, e.k + 2 * e.s + 1));
    mu.power = e.s + 1;
    e.rounds.push_back(mu);
    for (const auto &x : p.opening_rounds) {
      Round o;
      o.name = x.name;
      o.count = x.count;
      o.num = std::to_string(x.num);
      o.nonzero = x.nonzero;
      e.rounds.push_back(o);
    }
    Round col;
    col.kind = Round::kRatio;
    col.name = "ligero.columns";
    FieldOrder num = pc::binomial(e.a - 1, e.t);
    if (e.subfield_rows) num = in::sum(num, pc::binomial(e.k - 1 + e.s, e.t));
    col.num = in::decimal(num);
    col.den = in::decimal(pc::binomial(e.N, e.t));
    col.grind = cols.grind;
    e.rounds.push_back(col);
  }

  // A single-hand GKR's record: circuit C with index IX, its pads root-own
  // coordinates from PAD_L, its certificate CERT (null: none recorded).
  auto single_record = [&](const Circuit<F> &c,
                           const typename SingleHand<F>::Index &ix,
                           size_t pad_L, const GkrCertificate<F> *cert) {
    V2DomainRecord::SingleHand s;
    using SH = SingleHand<F>;
    s.on = true;
    s.outputs = size_t(c.nv);
    s.pads = SH::pad_size(c);
    s.messages = SH::message_size(c);
    // The pads are root-own coordinates, one block (TreeLayout::pad_L).
    check(s.pads == 0 || pad_L + s.pads <= tp.layout->own,
          "v2 export: the GKR pads are root-own coordinates");
    s.pad_start = tp.layout->committed(pad_L);
    for (size_t ly = 0; ly < c.nl; ++ly) {
      const auto &li = ix.l[ly];
      V2DomainRecord::Layer o;
      o.logw = c.l[ly].logw;
      o.wires = size_t(c.l[ly].nw);
      o.outputs = li.nout;
      const Quad<F> &quad = *c.l[ly].quad;
      o.terms = size_t(quad.size());
      o.assertions = li.nassert;
      // The layer's assertion terms (coefficient zero) in Quad order: the
      // gate and the hands h[0] <= h[1].
      std::vector<std::tuple<uint32_t, uint32_t, uint32_t>> zero;
      for (const auto &ec : quad)
        if (ec.v == f.zero())
          zero.emplace_back(uint32_t(ec.g), uint32_t(ec.h[0]),
                            uint32_t(ec.h[1]));
      check(zero.size() == li.nassert, "v2 export: the assertion terms");
      std::map<uint32_t, size_t> per_gate;
      for (const auto &t : zero) ++per_gate[std::get<0>(t)];
      o.assertion_gates = per_gate.size();
      for (const auto &[g, n] : per_gate)
        o.max_gate_assertions = std::max(o.max_gate_assertions, n);
      // The assertion terms in the order the single-hand passes number them:
      // the order of the layer's Quad (sorted by the Morton order of the
      // hands, then the gate, then the coefficient; EQuad::canonicalize),
      // which is the order of the weights rho. Each is named in the
      // certificate's layer, whose depth is nl - ly: the term of its gate
      // with a zero coefficient and the same two hands.
      o.cert_layer = c.nl - 1 - ly;
      if (cert != nullptr) {
        const ScheduleCert &w = cert->wires;
        const size_t depth = c.nl - ly;
        check(depth < w.depths(), "v2 export: the certificate has the depth");
        std::map<std::tuple<uint32_t, uint32_t, uint32_t>, uint32_t> at;
        for (size_t g = 0; g < w.width(depth); ++g) {
          const size_t wire = w.first_wire[depth] + g;
          for (size_t t = w.term_begin[wire]; t < w.term_begin[wire + 1];
               ++t) {
            if (!(cert->constants.at(w.terms[3 * t]) == f.zero())) continue;
            const uint32_t x = w.terms[3 * t + 1], y = w.terms[3 * t + 2];
            const bool fresh =
                at.emplace(std::make_tuple(uint32_t(g), std::min(x, y),
                                           std::max(x, y)),
                           uint32_t(t - w.term_begin[wire]))
                    .second;
            if (!fresh)
              throw std::runtime_error(
                  "v2 export: two assertion terms of one gate with the same "
                  "hands in layer " + std::to_string(o.cert_layer) +
                  " of the certificate");
          }
        }
        o.assertion_terms.reserve(zero.size());
        for (const auto &t : zero) {
          const auto it = at.find(t);
          if (it == at.end())
            throw std::runtime_error(
                "v2 export: an assertion term of layer " + std::to_string(ly) +
                " is no assertion term of the layer in the certificate");
          o.assertion_terms.push_back({std::get<0>(t), it->second});
        }
      }
      // The weights point: the previous layer's alpha (after layer 0),
      // the output weights (layer 0), the assertion weights; its grant is
      // for one element more than its weights (SingleHand::draw_weights).
      const size_t weights = ix.weights(ly);
      o.points.push_back(field_point("gkr.weights",
                                     weights + (ly > 0 ? 1 : 0), weights + 1));
      if (o.logw > 0) {
        Point z = field_point("gkr.round", 1, 0);
        z.count = o.logw;
        o.points.push_back(z);
      }
      o.points.push_back(outside_point("gkr.terminal", 0));
      s.layers.push_back(o);
    }
    s.last_alpha = field_point("gkr.alpha", 1, 0);
    return s;
  };
  if (p.gkr && p.single_hand && tp.single != nullptr)
    r.single = single_record(c, *tp.single, tp.layout->pad_L, cert);
  // The link's step on its odd domain, and its circuit on its binary one.
  if (p.link.odd) {
    r.link.on = true;
    r.link.rescaled = !p.link.exact;
    r.link.eta = outside_point("link.eta", 0);
    r.link.mu = {"link.mu", 1, 1};
    if (r.link.rescaled) {
      r.link.alpha = outside_point("link.alpha", 0);
      r.link.alpha.elements = p.link.trees;
      r.link.alpha.stream_bytes = v2_point_bytes<Hash, F>(p.link.trees);
    }
    r.link.advice_bytes = (p.link.trees * p.link.qbits + 7) / 8;
  }
  if (link != nullptr)
    r.link_single = single_record(*link->c, *link->ix, link->pad_L, link->cert);

  // The batches' shapes: SKIPS[i] is batch i's zerocheck (its layout and
  // its relation at gamma = 1), in the plan's batch order.
  check(skips.empty() || skips.size() == p.batches.size(),
        "v2 export: one zerocheck per batch");
  for (size_t i = 0; i < skips.size(); ++i) {
    const MaskedFieldSkip<F> &sk = *skips[i];
    const DomainPlan::Batch &b = p.batches[i];
    V2DomainRecord::BatchShape o;
    o.name = b.name;
    o.operands = sk.K;
    o.degree = sk.D;
    o.rounds = sk.layout.logs;
    o.width = sk.width();
    o.parts = b.parts.empty() ? 1 : b.parts.size();
    o.bit_phase_rounds = b.bit_phase;
    o.linear_terminal = sk.linear;
    o.coordinate_points = b.coordinate_points;
    o.selector_free = b.selector_free;
    o.pads = b.pads;
    o.pad_input = b.pad_input;
    // Under the linear terminal the pads are root-own cells, one block of
    // consecutive committed cells in the order of the circuit inputs.
    if (sk.linear && b.pads != 0) {
      const auto &l = *tp.layout;
      const size_t first = l.input_L[b.pad_input];
      check(first != TreeLayout<F>::kNone && first + b.pads <= l.own,
            "v2 export: a batch's pads are root-own coordinates");
      o.pad_start = l.committed(first);
      for (size_t j = 0; j < b.pads; ++j)
        check(l.input_L[b.pad_input + j] == first + j &&
                  l.committed(first + j) == o.pad_start + j,
              "v2 export: a batch's pads are consecutive committed cells");
    }
    o.skip_pads = sk.extra();
    o.round_pads = size_t(sk.D) * sk.layout.logs;
    o.terminal_pad = sk.layout.terminal;
    o.d_pad = sk.linear ? sk.middle_pad() : 0;
    o.top_pad = sk.linear ? sk.top_pad() : 0;
    o.top_pads = sk.linear ? sk.rel.parts() : 0;
    o.bit_pads = 2 * b.bit_phase;
    o.bit_pad = b.bit_phase != 0 ? sk.layout.count : 0;
    check(sk.layout.count + o.bit_pads == b.pads,
          "v2 export: a batch's pads are its zerocheck's and its bit phase's");
    check(!sk.linear || sk.rel.parts() == o.parts,
          "v2 export: a merged batch's layout has a top cell per relation");
    // The reduction's transcript (BatchKernel::reduce, MaskedFieldSkip::
    // rows_of, coord_sumcheck_rounds): no point has a grant. gamma of a
    // merged batch is drawn at the zerocheck point's challenge point,
    // before rho. Under coordinate points (MaskedFieldSkip::draw_point)
    // the point is n challenge points of one element each, rho_0 first,
    // each closed after its draw; the export refuses a merged one
    // (v2_batch_unsupported). The rest of the transcript is the same in
    // both forms.
    const size_t n = sk.layout.logs, merge = o.parts - 1;
    auto rounds_of = [&](const std::string &name, size_t count) {
      Point x = field_point(name, 1, 0);
      x.count = count;
      return x;
    };
    if (b.coordinate_points) {
      if (n > 0) o.points.push_back(rounds_of("batch.coordinate", n));
    } else if (n + merge > 0) {
      o.points.push_back(field_point("batch.point", n + merge, 0));
    }
    o.messages.push_back({"batch.skip.values", o.skip_pads, 1});
    o.points.push_back(field_point("batch.skip", 1, 0));
    if (n > 0) {
      o.messages.push_back({"batch.round.coefficients", sk.D, n});
      o.points.push_back(rounds_of("batch.round", n));
    }
    if (sk.linear) {
      // The D - 1 middles d_k, each written as one field element.
      o.messages.push_back({"batch.terminal.d", 1, sk.middles()});
      o.points.push_back(outside_point("batch.terminal", 0));
    }
    o.messages.push_back({"batch.terminal.operands", sk.K, 1});
    o.points.push_back(field_point("batch.opening", sk.K, 0));
    if (b.bit_phase != 0) {
      o.messages.push_back({"batch.bit.values", 2, b.bit_phase});
      o.points.push_back(rounds_of("batch.bit", b.bit_phase));
    }
    size_t sent = 0;
    for (const auto &m : o.messages) sent += m.elements * m.count;
    check(sent == sk.message_elts() + 2 * b.bit_phase,
          "v2 export: a batch's messages");
    // The batch's rounds in transcript order, as CompiledDomain::own_rounds
    // charges them.
    auto charge = [&](const char *name, size_t count, uint64_t num,
                      uint64_t nonzero) {
      if (count == 0 || (num == 0 && nonzero == 0)) return;
      Round x;
      x.name = name;
      x.count = count;
      x.num = std::to_string(num);
      x.nonzero = nonzero;
      o.charges.push_back(x);
    };
    if (b.coordinate_points) {
      charge("batch.gamma", 1, merge, 0);
      charge("batch.coordinate", n, 1, 0);
    } else {
      charge("batch.point", 1, n + merge, 0);
    }
    charge("batch.skip", 1, uint64_t(sk.D) * (sk.width() - 1), 0);
    charge("batch.round", n, sk.D + (b.selector_free ? 0 : 1), 0);
    if (sk.linear) charge("batch.terminal", 1, 0, sk.D);
    charge("batch.opening", 1, 1, 0);
    charge("batch.bit", b.bit_phase, 2, 0);
    for (const auto &m : sk.rel.monomials) {
      const int cls = m.coeff == f.one()             ? 1
                      : m.coeff == f.negf(f.one()) ? -1
                                                   : 0;
      o.monomials.push_back({cls, m.ops});
      o.linear_monomial = o.linear_monomial || m.ops.size() == 1;
      o.quadratic_monomial = o.quadratic_monomial || m.ops.size() == 2;
    }
    r.batches.push_back(std::move(o));
  }
  // With the batches charged round by round, the domain's list holds the
  // batches' charges by kind: per name and error, the batches' counts
  // summed.
  if (p.single_hand && !skips.empty()) {
    std::map<std::tuple<std::string, std::string, uint64_t>, size_t> mine,
        listed;
    for (const auto &b : r.batches)
      for (const auto &x : b.charges)
        mine[std::make_tuple(x.name, x.num, x.nonzero)] += x.count;
    for (const auto &x : r.own_rounds)
      if (x.name.rfind("batch.", 0) == 0)
        listed[std::make_tuple(x.name, x.num, x.nonzero)] += x.count;
    check(mine == listed,
          "v2 export: the batches' charges are the domain's list's");
  }

  if (tp.layout->frobenius()) {
    r.frobenius.on = true;
    r.frobenius.relations = tp.layout->nquad;
    // The squaring-chain stages with chain cells, and their base degree.
    size_t cells = 0;
    for (int x : tp.layout->tree->bottom_up()) {
      const auto &st = tp.layout->stages[size_t(x)];
      if (!st.squaring_chain() || st.chain_cells() == 0) continue;
      cells += st.chain_cells();
      if (r.frobenius.stages++ == 0)
        r.frobenius.base_degree = st.b;
      else if (st.b != r.frobenius.base_degree)
        r.frobenius.mixed_base_degrees = true;
    }
    check(cells == tp.layout->nquad,
          "v2 export: the Frobenius response's relations are the stages'");
    r.frobenius.point =
        field_point("frobenius", tp.layout->nquad, tp.layout->nquad);
  }
  return r;
}

// Why the export does not cover the program's system, or "": the first of
// the program's gaps that names a part of the V2 format the export does
// not model (program_builder.h's finish).
inline std::string v2_unsupported(const std::vector<std::string> &gaps) {
  static const char kSuffix[] = "export does not model";
  for (const std::string &g : gaps)
    if (g.size() >= sizeof(kSuffix) - 1 &&
        g.compare(g.size() - (sizeof(kSuffix) - 1), sizeof(kSuffix) - 1,
                  kSuffix) == 0)
      return g;
  return "";
}

// Why the export does not cover batch B of domain DOMAIN, or "". The
// claim form and the terminal are exported in two combinations, each a
// format's: the prefixed claim with product cells (the published formats',
// no field) and the selector-free claim with the linear terminal at every
// degree D >= 2 (the V2 format's).
inline std::string v2_batch_unsupported(const std::string &domain,
                                        const V2DomainRecord::BatchShape &b) {
  const std::string who =
      "the batch '" + b.name + "' of domain " + domain + " ";
  static const char kSuffix[] = ", which the program export does not model";
  if (b.coordinate_points && !b.linear_terminal)
    return who + "draws its zerocheck point one coordinate per challenge "
                 "point under the product terminal (the rounds "
                 "batch.coordinate; the round target)" + kSuffix;
  if (b.linear_terminal && b.parts > 1)
    return who + "merges " + std::to_string(b.parts) +
           " relations under the linear terminal (one pad p_top per merged "
           "relation)" + kSuffix;
  if (b.linear_terminal && !b.selector_free)
    return who + "ends in the linear terminal with the prefixed claim "
                 "(DomainProfile::selector_free off)" + kSuffix;
  if (b.selector_free && !b.linear_terminal)
    return who + "keeps the selector-free claim with product cells (degree " +
           std::to_string(b.degree) + ", no linear terminal)" + kSuffix;
  if (b.linear_terminal && b.width < 2)
    return who + "ends in the linear terminal at skip width 1 (no skip "
                 "round)" + kSuffix;
  return "";
}

// Why the export does not cover the domain DOMAIN with record R besides
// its batches, or "": the Frobenius record states one base degree for all
// its squaring-chain stages; and the evaluation test's column round counts
// the prefix-row term exactly when the tableau has prefix cells. The
// compiler charges the term where the layout has prefix cells
// (compiled_domain.h's prefix_term, held to the laid-out tableau by
// ligero_choice.h's subfield_term_error), the reader where prefixCells !=
// 0, so the two cases below do not occur; a record in either is refused
// all the same.
inline std::string v2_domain_unsupported(const std::string &domain,
                                         const V2DomainRecord &r) {
  if (r.frobenius.on && r.frobenius.mixed_base_degrees)
    return "the Frobenius response of domain " + domain + " checks the "
           "squaring chains of " + std::to_string(r.frobenius.stages) +
           " stages of different base degrees (the record states one base "
           "degree), which the program export does not model";
  if (r.eval.on && r.eval.subfield_rows && r.eval.prefix_cells == 0)
    return "the evaluation test of domain " + domain + " counts the "
           "prefix-row term in its column round (the profile declares a "
           "subfield: DomainProfile::has_subfield) over a tableau with no "
           "prefix cell, which the program export does not model";
  if (r.eval.on && !r.eval.subfield_rows && r.eval.prefix_cells != 0)
    return "the evaluation test of domain " + domain + " commits " +
           std::to_string(r.eval.prefix_cells) + " prefix cells and counts "
           "no prefix-row term in its column round (the profile declares no "
           "subfield), which the program export does not model";
  return "";
}

// Why the export does not cover the compiled system CS, or "": a gap of its
// program (v2_unsupported), a domain's Frobenius response
// (v2_domain_unsupported), or a batch of one of its domains
// (v2_batch_unsupported). The plan export and the program export both ask
// before they write anything.
template <class CS>
std::string v2_system_unsupported(const CS &cs) {
  if (std::string why = v2_unsupported(cs.program().unmodeled); !why.empty())
    return why;
  for (size_t d = 0; d < cs.num_domains(); ++d) {
    const V2DomainRecord r = cs.compiled_domain(d).v2_record();
    if (std::string why = v2_domain_unsupported(cs.domain(d).name, r);
        !why.empty())
      return why;
    for (const auto &b : r.batches)
      if (std::string why = v2_batch_unsupported(cs.domain(d).name, b);
          !why.empty())
        return why;
  }
  return "";
}

// ---------------------------------------------------------------- text --
// T is plan_export.h's Term.

template <class T>
T v2_point_term(const V2DomainRecord::Point &x) {
  using Point = V2DomainRecord::Point;
  std::string kind;
  if (x.kind == Point::kField) {
    kind = ".field " + std::to_string(x.elements);
  } else if (x.kind == Point::kOutside) {
    // ELEMENTS elements, each drawn by rejection in turn: `.outsideEach`.
    kind = x.elements == 1 ? ".outside ["
                           : ".outsideEach " + std::to_string(x.elements) + " [";
    for (size_t i = 0; i < x.excluded.size(); ++i)
      kind += (i ? ", " : "") + std::to_string(x.excluded[i]);
    kind += "]";
  } else {
    kind = ".columns " + std::to_string(x.choose) + " " + std::to_string(x.of);
  }
  T t = T::obj();
  t.f("name", "\"" + x.name + "\"").f("kind", kind);
  if (x.count != 1) t.f("count", std::to_string(x.count));
  t.f("elementBytes", std::to_string(x.element_bytes))
      .f("streamBytes", std::to_string(x.stream_bytes));
  // A ground point (absent: none).
  if (x.grind != 0)
    t.f("grind", std::to_string(x.grind))
        .f("nonceBytes", std::to_string(x.nonce_bytes));
  return t;
}

template <class T>
T v2_round_term(const V2DomainRecord::Round &x) {
  using Round = V2DomainRecord::Round;
  T t = T::obj();
  t.f("name", "\"" + x.name + "\"");
  if (x.count != 1) t.f("count", std::to_string(x.count));
  if (x.kind == Round::kField)
    t.f("error", ".field " + x.num + " " + std::to_string(x.nonzero));
  else if (x.kind == Round::kPower)
    t.f("error", ".fieldPower " + x.num + " " + std::to_string(x.power));
  else
    t.f("error", ".ratio " + x.num + " " + x.den);
  // A ground round's bits (absent: none).
  if (x.grind != 0) t.f("grind", std::to_string(x.grind));
  return t;
}

template <class T>
T v2_rounds_term(const std::vector<V2DomainRecord::Round> &v) {
  T l = T::list();
  for (const auto &x : v) l.push(v2_round_term<T>(x));
  return l;
}

// `.eval { .. }`: the evaluation test's record.
template <class T>
T v2_eval_term(const V2DomainRecord::Eval &e) {
  auto n = [](size_t x) { return std::to_string(x); };
  T t = T::obj();
  t.tag = ".eval ";
  t.f("N", n(e.N)).f("k", n(e.k)).f("s", n(e.s)).f("a", n(e.a))
      .f("t", n(e.t)).f("blinding", n(e.blinding)).f("kappa", n(e.kappa))
      .f("nu", n(e.nu))
      .f("firstRound", e.first_restricted ? ".outside [1]" : ".field")
      .f("rows", n(e.rows)).f("fstar", n(e.fstar))
      .f("maskR", n(e.mask_r)).f("maskRPrime", n(e.mask_r1))
      .f("firstWitness", n(e.first_witness))
      .f("witnessRows", n(e.witness_rows))
      .f("prefixRows", n(e.prefix_rows))
      .f("witnessCells", n(e.witness_cells))
      .f("prefixCells", n(e.prefix_cells))
      .f("prefixMasks", n(e.prefix_masks))
      .f("subfieldRows", e.subfield_rows ? "true" : "false")
      .f("nq", n(e.nq))
      .f("linearRows", n(e.linear_rows));
  T leaf = T::obj();
  leaf.f("saltBytes", n(e.salt_bytes)).f("rows", n(e.rows))
      .f("elementBytes", n(e.element_bytes))
      .f("firstSentRow", n(e.first_sent_row)).f("sentRows", n(e.sent_rows))
      .f("subfieldBytes", n(e.subfield_bytes));
  t.f("leaf", leaf);
  // The transcript: the points and the messages interleaved, as the
  // protocol runs them (a point, then the message that answers it).
  T tr = T::list();
  size_t pi = 0, mi = 0;
  auto challenge = [&]() {
    T x = v2_point_term<T>(e.points.at(pi++));
    x.tag = ".challenge ";
    tr.push(x);
  };
  auto message = [&]() {
    const auto &m = e.messages.at(mi++);
    T x = T::obj();
    x.tag = ".message ";
    x.f("name", "\"" + m.name + "\"").f("elements", n(m.elements));
    tr.push(x);
  };
  challenge();  // ligero.batch
  message();    // H1
  challenge();  // gamma and alphal
  message();    // sigma
  challenge();  // rho
  for (size_t j = 0; j < e.nu; ++j) {
    message();
    challenge();
  }
  message();    // E
  challenge();  // the columns
  check(pi == e.points.size() && mi == e.messages.size(),
        "v2 export: the evaluation test's transcript");
  t.f("transcript", tr);
  t.f("rounds", v2_rounds_term<T>(e.rounds));
  return t;
}

// `.singleHand { .. }`: the single-hand GKR's record.
template <class T>
T v2_single_hand_term(const V2DomainRecord::SingleHand &s) {
  auto n = [](size_t x) { return std::to_string(x); };
  T t = T::obj();
  t.tag = ".singleHand ";
  t.f("outputs", n(s.outputs)).f("pads", n(s.pads))
      .f("padStart", n(s.pad_start)).f("messages", n(s.messages));
  T layers = T::list();
  for (const auto &l : s.layers) {
    T o = T::obj();
    o.f("logw", n(l.logw)).f("wires", n(l.wires)).f("outputs", n(l.outputs))
        .f("terms", n(l.terms)).f("assertions", n(l.assertions))
        .f("assertionGates", n(l.assertion_gates))
        .f("maxGateAssertions", n(l.max_gate_assertions));
    o.f("certLayer", n(l.cert_layer));
    T pts = T::list();
    for (const auto &x : l.points) pts.push(v2_point_term<T>(x));
    o.f("points", pts);
    layers.push(o);
  }
  t.f("layers", layers);
  t.f("lastAlpha", v2_point_term<T>(s.last_alpha));
  return t;
}

// `some { .. }`: the link's step on its odd domain (V2DomainRecord::Link):
// its transcript after the GKR sumcheck, the labels left implicit, and
// the masked quotients' bytes.
template <class T>
T v2_link_term(const V2DomainRecord::Link &l) {
  T t = T::obj();
  t.tag = "some ";
  T tr = T::list();
  T eta = v2_point_term<T>(l.eta);
  eta.tag = ".challenge ";
  tr.push(eta);
  T mu = T::obj();
  mu.tag = ".message ";
  mu.f("name", "\"" + l.mu.name + "\"").f("elements",
                                          std::to_string(l.mu.elements));
  tr.push(mu);
  if (l.rescaled) {
    T a = v2_point_term<T>(l.alpha);
    a.tag = ".challenge ";
    tr.push(a);
  }
  t.f("transcript", tr);
  t.f("adviceBytes", std::to_string(l.advice_bytes));
  return t;
}

// The order of the assertion weights of DOMAIN's single-hand GKR, as a text
// file of its own beside the certificate (GKR/<domain>.assertion-order):
// not part of the plan and not read by the Lean, which numbers a layer's
// assertion terms in the certificate's order (the assignment of weights to
// terms is a relabelling of independent uniform challenges). One line per
// layer with assertion terms, `layer <index from the outputs> cert <the
// certificate's layer> n <terms>:` and then the pairs `gate.term` in the
// order of the weights rho[0], rho[1], ...; empty when no layer lists any.
inline std::string v2_assertion_order_text(const std::string &domain,
                                           const V2DomainRecord::SingleHand &s) {
  std::string out;
  for (size_t ly = 0; ly < s.layers.size(); ++ly) {
    const auto &l = s.layers[ly];
    if (l.assertion_terms.empty()) continue;
    out += "layer " + std::to_string(ly) + " cert " +
           std::to_string(l.cert_layer) + " n " +
           std::to_string(l.assertion_terms.size()) + ":";
    for (const auto &[g, j] : l.assertion_terms)
      out += " " + std::to_string(g) + "." + std::to_string(j);
    out += "\n";
  }
  if (out.empty()) return out;
  return "# GordieHowe: the order of the assertion weights of domain " +
         domain +
         "'s single-hand GKR. NOT READ BY LEAN.\n"
         "# Each line: a layer (index from the outputs), the certificate's "
         "layer that holds its terms,\n"
         "# the number of assertion terms, then gate.term for the weights "
         "rho[0], rho[1], ... in order\n"
         "# (term: the index among the gate's terms in the certificate's "
         "layer).\n" +
         out;
}

// `.productFree { .. }`: the commitment without product constraints. The
// Frobenius record's `relations` is the total; `stages` and `baseDegree`
// are the squaring-chain stages that contribute them and their base degree.
template <class T>
T v2_product_free_term(const V2DomainRecord &r) {
  T t = T::obj();
  t.tag = ".productFree ";
  if (r.frobenius.on) {
    T f = T::obj();
    f.tag = "some ";
    f.f("relations", std::to_string(r.frobenius.relations))
        .f("stages", std::to_string(r.frobenius.stages))
        .f("baseDegree", std::to_string(r.frobenius.base_degree))
        .f("point", v2_point_term<T>(r.frobenius.point))
        .f("messageElements", "1")
        .f("cells", "2");
    t.f("frobenius", f);
  } else {
    t.f("frobenius", "none");
  }
  return t;
}

// `some { .. }`: the target and the policy.
template <class T>
T v2_target_term(const V2DomainRecord &r) {
  T t = T::obj();
  t.tag = "some ";
  t.f("halfBits", std::to_string(r.target_half))
      .f("numerator", std::to_string(r.target_num))
      .f("minSkipWidth", std::to_string(r.min_skip_width))
      .f("nonzeroNumerator", std::to_string(r.target_nonzero));
  // The ladder's last rung: the target is the rational itself (absent: the
  // half-bit rung 2^-(halfBits / 2)).
  if (r.target_set_num != 0)
    t.f("exact", ".ratio " + std::to_string(r.target_set_num) + " " +
                     r.target_den);
  return t;
}

// The V2 format's fields of a batch, appended to the plan's batch T; none
// for a batch of the published format (the prefixed claim, product cells,
// the zerocheck point in one message).
//   selectorFree := true            the claim form (default false)
//   terminal := .linear { .. }      the linear terminal (default .products):
//                                   the operands k, the relation's degree,
//                                   the merged relations, the pad block's
//                                   first circuit input (padInput) and
//                                   first committed index (padStart, as
//                                   the single-hand record's), and the
//                                   pads' places as offsets in the block
//   point := .coordinates           (default .oneMessage; exported under
//                                   the linear terminal with one relation)
//   bitPhaseRounds := n             (default 0)
//   transcript := [ .. ]            the reduction's moves
//   charges := [ .. ]               its rounds, in transcript order
template <class T>
void v2_batch_fields(T &t, const V2DomainRecord::BatchShape &b) {
  if (!b.selector_free && !b.linear_terminal && !b.coordinate_points) return;
  auto n = [](size_t x) { return std::to_string(x); };
  if (b.selector_free) t.f("selectorFree", "true");
  if (b.linear_terminal) {
    T l = T::obj();
    l.tag = ".linear ";
    l.f("operands", n(b.operands)).f("degree", n(b.degree))
        .f("parts", n(b.parts)).f("padInput", n(b.pad_input))
        .f("padStart", n(b.pad_start))
        .f("skipPads", n(b.skip_pads)).f("roundPads", n(b.round_pads))
        .f("operandPads", n(b.terminal_pad)).f("pD", n(b.d_pad))
        .f("pTop", n(b.top_pad)).f("topCells", n(b.top_pads))
        .f("bitPads", n(b.bit_pads));
    t.f("terminal", l);
  }
  if (b.coordinate_points) t.f("point", ".coordinates");
  if (b.bit_phase_rounds != 0) t.f("bitPhaseRounds", n(b.bit_phase_rounds));
  // The transcript: each message before the point that follows it; the
  // zerocheck point first (batch.point, or the coordinates' batch.coordinate).
  T tr = T::list();
  auto challenge = [&](const V2DomainRecord::Point &p) {
    T x = v2_point_term<T>(p);
    x.tag = ".challenge ";
    tr.push(x);
  };
  auto message = [&](const V2DomainRecord::Message &m) {
    T x = T::obj();
    x.tag = ".message ";
    x.f("name", "\"" + m.name + "\"").f("elements", n(m.elements));
    if (m.count != 1) x.f("count", n(m.count));
    tr.push(x);
  };
  size_t pi = 0;
  if (!b.points.empty() && (b.points[0].name == "batch.point" ||
                            b.points[0].name == "batch.coordinate"))
    challenge(b.points[pi++]);
  for (const auto &m : b.messages) {
    message(m);
    challenge(b.points.at(pi++));
  }
  check(pi == b.points.size(), "v2 export: a batch's transcript");
  if (!b.points.empty()) t.f("transcript", tr);
  t.f("charges", v2_rounds_term<T>(b.charges));
}

// Whether the record is of a domain of the V2 format: one whose plan the
// fields above are written into.
inline bool v2_format(const V2DomainRecord &r) {
  return r.eval.on || r.single.on || r.product_free;
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_V2_EXPORT_H_
