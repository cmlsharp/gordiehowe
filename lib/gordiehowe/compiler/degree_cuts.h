// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: degree cuts, the committed values the compiler chooses to
// bring a predicate's degree down.
//
// A predicate has a batched form (batch_form.h) when its expression is a
// polynomial of degree at most kMaxBatchDegree in affine operands,
// distributed to at most kMaxFormMonomials monomials. A predicate that
// reads a product of high degree (a selector of several bits times a
// value, a carry chain), or a product of a non-affine value with another
// (a multiplexed value hashed by a round of degree 2), has none, or one of
// many monomials of high degree. This pass commits subexpressions of such
// a predicate, each y = s as an ordinary private value and equality
// (Domain::priv(nm, e)), and reads y in s's place.
//
// The cuts for a degree bound B: bottom up, a node's degree counts a cut
// as 1; a product whose factors' degrees sum above B cuts its factor of
// higher degree, then if needed the other. Cutting a factor commits its
// largest non-affine subexpressions below its affine operations (a sum, a
// view, a negation, a scale), so the factor becomes affine: a hashed
// multiplexer commits the multiplexed value, not the round's input. Every
// cut has degree at most B, and so has the predicate. The bounds tried are
// 16, 8, 4 and 2, those below the predicate's degree; a bound is
// admissible when the predicate and every new cut have batched forms.
//
// Which predicates, and which bound. A predicate pinned to a batch
// (Placement::kBatch) without a batched form takes the admissible bound
// of least modeled work under measured rates, else the largest one: the
// pin asks for a batch, and the cuts are how it gets one. An automatic
// predicate, under measured rates only, takes the admissible bound of
// least modeled work when that work is below both its own form's (when it
// has one) and its circuit's least work (a quad term per coordinate of
// each product); otherwise it is left to the placement as written. The
// modeled work of a plan is its forms' (as the placement's kernel counts
// price them) and its cuts' committed coordinates. A node cut for one
// predicate is one value for every predicate the pass rewrites after it.
//
// The pass leaves alone a predicate pinned to anything else, a pinned one
// with a form, one that reads a structured operator or a Logic
// comparison or reduction, and one no bound makes admissible (a product of
// a whole axis, an operator applied to a non-affine expression). A cut of
// a Bit expression is a Bit value; any other a Field value. The placement
// then weighs the rewritten predicate and its cuts as any others.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DEGREE_CUTS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DEGREE_CUTS_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/batch_form.h"
#include "gordiehowe/compiler/public_expr.h"
#include "gordiehowe/core.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::compiler {

template <class F, class S>
class DegreeCuts : Lowering {
  using Node_ = ExprNode<F>;

 public:
  DegreeCuts(Domain<F> &d, ConstraintSystemBuilder<S> &b,
             LoweringSummary &summary)
      : d_(d), b_(b), summary_(summary) {}

  // Rewrites every predicate whose cuts the pass takes (the file
  // comment); whether one was.
  bool run() {
    bool any = false;
    const PlacementRates &rates = d_.rates();
    // The cuts' own predicates follow the ones the loop reads; each has a
    // batched form already.
    const size_t np = predicate_count(d_);
    for (size_t k = 0; k < np; ++k) {
      const Placement pin = predicate_pin(d_, k);
      const bool pinned = pin == Placement::kBatch;
      if (!pinned && (pin != Placement::kAuto || !rates.measured())) continue;
      const ExprPtr<F> e = predicate_expr(d_, k);
      if (e->structured) continue;
      const size_t deg = expr_degree(e);
      // The bounds tried are 2 and above: a predicate of degree 2 or less
      // has no cut that lowers it.
      if (deg == kCircuitDegree || deg <= 2) continue;
      std::optional<BatchForm<F>> form;
      if (deg <= kMaxBatchDegree) form = form_of(e);
      if (form && pinned) continue;
      // An automatic predicate's cuts must cost less than its own form and
      // than its circuit's least work; a pinned one's, the least of its
      // admissible bounds.
      double best = 0;
      if (!pinned) {
        best = circuit_floor(e);
        if (form) {
          const auto w = form_cost(*form, e);
          if (!w) continue;
          best = std::min(best, *w);
        }
      }
      std::optional<Plan> chosen;
      for (size_t bound : {size_t(16), size_t(8), size_t(4), size_t(2)}) {
        if (bound >= deg) continue;
        Plan plan(bound);
        degree(plan, e);
        order(plan, e);
        // The cuts' commitments alone bound the plan's work from below;
        // its forms are priced only when they could still win.
        if (!pinned) {
          double commits = 0;
          for (const auto &c : plan.order) commits += commit_cost(c);
          if (commits >= best) continue;
        }
        const auto cost = priced(plan, e);
        if (!cost) continue;
        if (!*cost) {
          // A form without rates: the largest admissible bound, pinned only.
          if (pinned && !chosen) chosen = std::move(plan);
          if (pinned) break;
          continue;
        }
        if ((pinned && !chosen) || **cost < best) {
          best = **cost;
          chosen = std::move(plan);
        }
      }
      if (!chosen) continue;
      commit(*chosen, k, e);
      any = true;
    }
    return any;
  }

 private:
  // One bound's cuts: the degree of each node visited (a cut's is 1), the
  // nodes cut, in ORDER each after the cuts below it once ordered (order),
  // and whether a node could not be brought within the bound.
  struct Plan {
    explicit Plan(size_t b) : bound(b) {}
    size_t bound;
    std::unordered_map<const Node_ *, size_t> deg;
    std::unordered_set<const Node_ *> cut;
    std::vector<ExprPtr<F>> order;
    bool failed = false;
  };
  // PLAN's cuts below E in post-order (each after the cuts below it).
  static void order(Plan &plan, const ExprPtr<F> &e) {
    std::unordered_set<const Node_ *> seen;
    std::vector<std::pair<ExprPtr<F>, size_t>> st{{e, 0}};
    seen.insert(e.get());
    while (!st.empty()) {
      auto &[x, i] = st.back();
      if (i < x->kids.size()) {
        const ExprPtr<F> k = x->kids[i++];
        if (seen.insert(k.get()).second) st.push_back({k, 0});
        continue;
      }
      if (plan.cut.count(x.get())) plan.order.push_back(x);
      st.pop_back();
    }
  }

  static std::optional<BatchForm<F>> form_of(const ExprPtr<F> &e) {
    std::string why;
    if (expr_degree(e) > kMaxBatchDegree) return std::nullopt;
    return batch_form<F>(e, why, kMaxFormMonomials, /*pad_affine=*/true);
  }
  // Whether every leaf X reads is a Bit value (a stand-in: its cut's).
  bool bits_only(const ExprPtr<F> &x) {
    auto it = bits_.find(x.get());
    if (it != bits_.end()) return it->second;
    bool all = true;
    if (x->op == ExprOp::kLin) {
      const auto &N = b_.system().graph().nodes;
      for (const auto &t : x->lin.terms)
        all = all && (t.node < N.size() ? N[t.node].type.base == Base::kBit
                                        : x->bit);
    }
    for (const auto &k : x->kids) all = bits_only(k) && all;
    bits_[x.get()] = all;
    return all;
  }
  // The modeled work of the form Q of E at the measured rates (none
  // without rates for its evaluator), the counts op_counts.h prices taken
  // to first order: over a form of K operands, degree D and F further
  // factors in its monomials, on R rows (N coordinates over the skip width
  // w: 16 bits a row for a form over Bit values, 4 otherwise),
  //   the first round's byte-lane steps (Bit values: at each of the
  //   (D - 1)(w - 1) skip points, per 16 rows, a lookup per operand and
  //   byte and a product per further factor, view_batch.h's lane_work),
  //   the later rounds' products, 2 R (D + 1)(F + K): each round's rows
  //   (R, R / 2, ...) evaluate the relation and its operands at D + 1
  //   points, and
  //   the operand map's products, K R.
  std::optional<double> form_cost(const BatchForm<F> &q,
                                  const ExprPtr<F> &e) {
    const PlacementRates &rates = d_.rates();
    const bool bits = bits_only(e);
    const BatchEval eval = bits ? BatchEval::kBitSliced : BatchEval::kField;
    uint64_t factors = 0;
    for (const auto &m : q.monos) factors += m.ops.size() - 1;
    const uint64_t D = std::max<unsigned>(q.degree(), 2), K = q.atoms.size();
    const uint64_t w = bits ? 16 : 4, rows = (e->n + w - 1) / w;
    for (const auto &r : rates.batch) {
      if (r.eval != eval) continue;
      const uint64_t points = (D - 1) * (w - 1), blocks = (rows + 15) / 16;
      double c = r.mul * double(2 * rows * (D + 1) * (factors + K)) +
                 r.map_mul * double(K * rows);
      if (bits)
        c += r.lane_lookup * double(points * blocks * K * 2) +
             r.lane_mul * double(points * blocks * factors);
      return c;
    }
    return std::nullopt;
  }
  // The committed coordinates of a cut X at the measured rates.
  double commit_cost(const ExprPtr<F> &x) const {
    const PlacementRates &rates = d_.rates();
    return double(x->n) * (x->bit ? rates.commit_sub : rates.commit_full);
  }
  // The least modeled work of E's circuit: a quad term per coordinate of
  // each product it computes (a product, AND, OR or multiplexer, and an XOR
  // outside characteristic two), at the measured rate per term.
  double circuit_floor(const ExprPtr<F> &e) const {
    std::unordered_set<const Node_ *> seen;
    std::vector<const Node_ *> st{e.get()};
    uint64_t terms = 0;
    while (!st.empty()) {
      const Node_ *x = st.back();
      st.pop_back();
      if (!seen.insert(x).second) continue;
      switch (x->op) {
        case ExprOp::kMul:
        case ExprOp::kAnd:
        case ExprOp::kOr:
        case ExprOp::kMux:
          terms += x->n;
          break;
        case ExprOp::kXor:
          if (!F::kCharacteristicTwo) terms += x->n;
          break;
        default:
          break;
      }
      for (const auto &k : x->kids) st.push_back(k.get());
    }
    return double(terms) * d_.rates().gkr_term;
  }
  // An operation that is affine in its kids: a cut below it keeps it so.
  static bool affine_op(const Node_ &x) {
    switch (x.op) {
      case ExprOp::kAdd:
      case ExprOp::kScale:
      case ExprOp::kGather:
      case ExprOp::kBroadcast:
      case ExprOp::kSum:
      case ExprOp::kNot:
        return true;
      case ExprOp::kXor:
        return F::kCharacteristicTwo;
      default:
        return false;
    }
  }
  bool leaf(const Node_ &x) const { return leaf_.count(&x) != 0; }

  // X's degree under PLAN's cuts, cutting where a product exceeds the
  // bound.
  size_t degree(Plan &plan, const ExprPtr<F> &xp) {
    const Node_ &x = *xp;
    if (leaf(x) || plan.cut.count(&x)) return 1;
    auto it = plan.deg.find(&x);
    if (it != plan.deg.end()) return it->second;
    size_t d = 0;
    const auto [is_aff, reads] = aff_.of(x);
    if (is_aff) {
      d = reads ? 1 : 0;
    } else if (affine_op(x)) {
      for (const auto &k : x.kids) d = std::max(d, degree(plan, k));
    } else if (x.op == ExprOp::kMul || x.op == ExprOp::kAnd ||
               x.op == ExprOp::kOr || x.op == ExprOp::kXor) {
      d = product(plan, {x.kids[0]}, {x.kids[1]});
    } else if (x.op == ExprOp::kMux) {
      // c (t - e) + e.
      d = product(plan, {x.kids[0]}, {x.kids[1], x.kids[2]});
    } else {
      plan.failed = true;
      d = kCircuitDegree;
    }
    plan.deg[&x] = d;
    return d;
  }
  // The degree of the product of the factors A and B (each the largest of
  // its parts' degrees), cutting the larger factor and then the other while
  // their sum exceeds the bound.
  size_t product(Plan &plan, const std::vector<ExprPtr<F>> &a,
                 const std::vector<ExprPtr<F>> &b) {
    auto deg = [&](const std::vector<ExprPtr<F>> &xs) {
      size_t d = 0;
      for (const auto &x : xs) d = std::max(d, degree(plan, x));
      return d;
    };
    size_t da = deg(a), db = deg(b);
    for (int step = 0; step < 2 && da + db > plan.bound; ++step) {
      if (da >= db) {
        for (const auto &x : a) cut_inside(plan, x);
        da = deg(a);
      } else {
        for (const auto &x : b) cut_inside(plan, x);
        db = deg(b);
      }
    }
    return da + db;
  }
  // Cuts X's largest non-affine subexpressions below its affine
  // operations, so that X is affine.
  void cut_inside(Plan &plan, const ExprPtr<F> &xp) {
    const Node_ &x = *xp;
    if (degree(plan, xp) <= 1) return;
    if (affine_op(x)) {
      for (const auto &k : x.kids) cut_inside(plan, k);
      plan.deg[&x] = 1;
      return;
    }
    plan.cut.insert(&x);
    plan.deg[&x] = 1;
  }

  // X with PLAN's cuts and the committed ones read as leaves: LEAVES gives
  // each its leaf (a stand-in or a committed value's). X itself is
  // rewritten below its root when ROOT is set (a cut's own expression).
  ExprPtr<F> rewrite(
      const ExprPtr<F> &x,
      const std::unordered_map<const Node_ *, ExprPtr<F>> &leaves,
      std::unordered_map<const Node_ *, ExprPtr<F>> &memo, bool root) {
    if (!root) {
      auto l = leaves.find(x.get());
      if (l != leaves.end()) return l->second;
      auto c = leaf_.find(x.get());
      if (c != leaf_.end()) return c->second;
      auto m = memo.find(x.get());
      if (m != memo.end()) return m->second;
    }
    std::vector<ExprPtr<F>> kids;
    bool changed = false;
    for (const auto &k : x->kids) {
      kids.push_back(rewrite(k, leaves, memo, false));
      changed = changed || kids.back() != k;
    }
    ExprPtr<F> out = changed ? rebuilt_expr(x, std::move(kids)) : x;
    if (!root) memo[x.get()] = out;
    return out;
  }

  // A stand-in leaf for X: an affine leaf of X's shape that no other
  // expression reads (batch_form keys an atom by its node).
  ExprPtr<F> stand_in(const ExprPtr<F> &x) {
    auto n = std::make_shared<Node_>();
    n->op = ExprOp::kLin;
    n->f = x->f;
    n->n = x->n;
    n->shape = x->shape;
    n->bit = x->bit;
    n->lin.f = x->f;
    n->lin.n = x->n;
    n->lin.shape = x->shape;
    Term<F> t;
    t.scale = x->f->one();
    t.node = SIZE_MAX - 1 - stand_ins_++;
    t.in_n = x->n;
    n->lin.terms.push_back(std::move(t));
    return n;
  }

  // The modeled work of E and PLAN's cuts (their forms and committed
  // coordinates), the cuts read through stand-ins: none when one of them
  // has no batched form; a form without measured rates for its evaluator,
  // an admissible plan without a cost.
  std::optional<std::optional<double>> priced(const Plan &plan,
                                              const ExprPtr<F> &e) {
    if (plan.failed || plan.cut.empty()) return std::nullopt;
    std::unordered_map<const Node_ *, ExprPtr<F>> leaves, memo;
    for (const auto &c : plan.order) leaves[c.get()] = stand_in(c);
    const ExprPtr<F> top = rewrite(e, leaves, memo, false);
    const auto q = form_of(top);
    if (!q) return std::nullopt;
    const bool measured = d_.rates().measured();
    std::optional<double> cost = measured ? form_cost(*q, top) : std::nullopt;
    for (const auto &c : plan.order) {
      const ExprPtr<F> s = rewrite(c, leaves, memo, true);
      const auto qc = form_of(s);
      if (!qc) return std::nullopt;
      if (!cost) continue;
      const auto w = form_cost(*qc, s);
      if (w)
        *cost += *w + commit_cost(c);
      else
        cost.reset();
    }
    return std::optional<std::optional<double>>(cost);
  }

  // Commits PLAN's cuts (a cut's own cuts first) and rewrites predicate K,
  // E, to read them.
  void commit(const Plan &plan, size_t k, const ExprPtr<F> &e) {
    const std::string pred = predicate_name(d_, k);
    const std::unordered_map<const Node_ *, ExprPtr<F>> none;
    std::unordered_map<const Node_ *, ExprPtr<F>> memo;
    size_t count = 0;
    for (const auto &c : plan.order) {
      memo.clear();
      const ExprPtr<F> s = rewrite(c, none, memo, true);
      const std::string nm = pred + ".cut" + std::to_string(count++);
      ExprPtr<F> y;
      if (c->bit) {
        y = Expr<F, Bit>(d_.priv(nm, Expr<F, Bit>(s))).node;
      } else {
        y = Expr<F, Field>(d_.priv(nm, Expr<F, Field>(s))).node;
      }
      leaf_[c.get()] = y;
      put_str(summary_.descr, nm);
      put_u64(summary_.descr, c->n);
    }
    memo.clear();
    rewrite_predicate(d_, k, rewrite(e, none, memo, false));
    summary_.report.push_back(pred + ": " + std::to_string(count) +
                              " cuts at degree " +
                              std::to_string(plan.bound));
  }

  Domain<F> &d_;
  ConstraintSystemBuilder<S> &b_;
  LoweringSummary &summary_;
  batch_form_internal::Affinity<F> aff_;
  // The committed cuts: each cut node's committed value, read as a leaf.
  std::unordered_map<const Node_ *, ExprPtr<F>> leaf_;
  std::unordered_map<const Node_ *, bool> bits_;
  size_t stand_ins_ = 0;
};

template <class S, class F>
bool cut_degrees(ConstraintSystemBuilder<S> &b, Domain<F> &d,
                 LoweringSummary &summary) {
  return DegreeCuts<F, S>(d, b, summary).run();
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DEGREE_CUTS_H_
