// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// GordieHowe: the round target's pass over a system's phase challenges.
//
// A domain's profile names a per-round target 2^-(half / 2)
// (ligero_choice.h's LigeroTarget), read as the numerator B = floor(|K| /
// 2^(half / 2)) over the domain's field K (DomainCore::round_budget): every
// round of the domain is to have error at most B / |K|. The tableau is
// chosen at that target (compiled_domain.h's choose_tableau), the batches'
// skip widths and point forms too (kernel_width, batch_coordinate_points),
// and the MACs' key form (mac.h). This pass, which runs after every
// lowering, chooses the grind of each phase's challenge point.
//
// A phase is one verifier message: the challenges of every field drawn in
// it are decoded from one challenge point (system.h's challenges), so a
// field K's error at the phase is the sum S_K of its challenges'
// numerators over |K| (a union bound over the challenges' events), and the
// phase's error is the sum over its fields, sum_K S_K / |K|. A phase may be
// ground (random/transcript.h, "Grinding"): before its point the prover
// writes a nonce, the point's first ceil(w / 8) stream bytes pass only when
// their first w bits are zero, and the phase's challenges are read from
// the stream after them. A fixed transcript up to the nonce then passes and
// draws challenges in a field's bad event with probability at most
// S_K / |K| times 2^-w: the w bits and the challenges are independent parts
// of one uniform stream. One grind at a phase's point divides every field's
// sum at that phase.
//
// The rule, per phase, over its fields K with budgets B_K: the grind is
// the least w with sum_K S_K / B_K <= 2^w (0 when the sum is at most 1),
// computed exactly as sum_K S_K prod_{L != K} B_L <= 2^w prod_L B_L, and at
// most the transcript's kMaxGrindBits (16), the one limit on a grind. Then
// the phase's error, sum_K S_K 2^-w / |K|, is at most the largest field's
// round target max_K B_K / |K|, and every field's own share S_K 2^-w / |K|
// is at most its B_K / |K| (compiled_domain.h's own_rounds, the phase
// round's grind). A phase that needs more fails the compile, naming the
// field or the phase's fields. Every challenge with a positive numerator
// must be of a field with a budget; one that is not fails the compile.
//
// The prover's search at w bits takes 2^w attempts on average. One attempt
// took 0.52 to 0.63 us with SHA-256 and 0.63 to 0.82 us with SHA-384 on one
// thread of an x86-64 server. The largest grinds of the
// measured programs are ML-DSA-44 emulated's at the highest target: 13
// bits at v2 (5.19 ms on one thread, 1.50 ms on four) and 14 at v2q (13.47
// ms and 3.55 ms). The compile report lists every ground phase per domain
// with its bits w and its expected attempts 2^w (text only: in no key and
// no digest).
//
// The choices are recorded in the system's records (PlanRecords::
// phase_grinds), which compile() copies into the plan (CompilePlan::
// phase_grind), and the lowering's summary (which the system digest and a
// runtime file's identity hold).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_ROUND_TARGET_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_ROUND_TARGET_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/ligero_choice.h"
#include "gordiehowe/compiler/lowering.h"
#include "gordiehowe/core.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/system_core.h"
#include "random/transcript.h"

namespace proofs::gordiehowe::compiler {

// The least w with S <= B 2^w (0 when S <= B), or kMaxGrindBits + 1 when no
// w up to kMaxGrindBits meets it (B = 0 included).
inline unsigned phase_grind_bits(const Bound &s, const Bound &b) {
  for (unsigned w = 0; w <= kMaxGrindBits; ++w)
    if (!(s > bound_mul(b, Bound(uint64_t{1} << w)))) return w;
  return kMaxGrindBits + 1;
}

// The least w with sum_K S_K / B_K <= 2^w over the pairs (S_K, B_K) of
// SUMS, every B_K positive: phase_grind_bits of sum_K S_K prod_{L != K} B_L
// over prod_L B_L, exactly (bound_mul and bound_add fail on an overflow).
inline unsigned phase_sum_grind_bits(const std::vector<std::pair<Bound, Bound>> &sums) {
  Bound prod = 1;
  for (const auto &sb : sums) prod = bound_mul(prod, sb.second);
  Bound total = 0;
  for (const auto &sb : sums) total = bound_add(total, bound_mul(sb.first, prod / sb.second));
  return phase_grind_bits(total, prod);
}

template <class S>
class RoundTargetLowering final : public BasicLowering<S> {
 public:
  std::string name() const override { return "round-target"; }
  // Whether the pass ground a phase: a system it leaves as it is records
  // no summary, so its digest does not name the pass.
  bool ran() const { return ran_; }
  LoweringSummary summary() const override { return summary_; }

  void rewrite(ConstraintSystemBuilder<S> &b) override {
    b.set_summary(&summary_);
    auto &sys = b.system();
    using FieldKey = std::pair<size_t, const void *>;
    // Each field's budget: the least over its domains.
    std::map<FieldKey, uint64_t> budget;
    std::map<FieldKey, std::string> domain;
    for (const auto &d : sys.domains()) {
      const auto bd = d->round_budget();
      if (!bd) continue;
      const FieldKey k{d->field_id, d->fobj};
      auto it = budget.find(k);
      if (it == budget.end() || *bd < it->second) budget[k] = *bd;
      domain[k] = d->name;
    }
    if (budget.empty()) return;

    // The challenges' numerators: a source challenge's summed degree over
    // the predicates that read it, a realization's declared charge (its
    // exact numerator when it has one).
    std::map<size_t, Bound> num;
    {
      std::map<std::string, size_t> by_label;
      const auto &N = b.graph().nodes;
      for (size_t id = 0; id < N.size(); ++id)
        if (N[id].kind == Kind::kChallenge) by_label[N[id].name] = id;
      for (const auto &d : sys.domains())
        for (const auto &[pred, degs] : d->predicate_degrees())
          for (const auto &[c, deg] : degs) {
            if (realization_challenge(N[c]) || deg == kCircuitDegree) continue;
            num[c] = bound_add(num[c], Bound(deg));
          }
      for (const auto &ch : b.records().charges) {
        const auto it = by_label.find(ch.label);
        if (it == by_label.end() || !realization_challenge(N[it->second]))
          continue;
        num[it->second] =
            bound_add(num[it->second], ch.exact.value_or(ch.degree));
        // A challenge drawn outside a set: n / (|K| - |U|) <= (n + 1) / |K|
        // (compiled_domain.h's own_rounds lists n + 1).
        if (ch.exact && ch.degree != *ch.exact)
          num[it->second] = bound_add(num[it->second], Bound(1));
      }
    }
    const std::vector<size_t> phase = b.phases();
    // Per phase, per field: the challenges.
    std::map<size_t, std::map<FieldKey, std::vector<size_t>>> groups;
    {
      const auto &N = b.graph().nodes;
      for (const auto &[id, n] : num) {
        const FieldKey fk{N[id].field, N[id].fobj};
        if (budget.count(fk) == 0) {
          // A challenge of a field with no round target: its error would
          // enter no phase's grind.
          if (n != 0)
            fail("phase " + std::to_string(phase.at(id)) + ": the challenge '" +
                 N[id].name + "' (numerator " + bound_str(n) +
                 ") is of a field no domain gives a round target");
          continue;
        }
        groups[phase.at(id)][fk].push_back(id);
      }
    }
    const auto &N = b.graph().nodes;
    for (const auto &[ph, fields] : groups) {
      unsigned w = 0;
      // Per field: the report's head (domain, phase, target) and its sum's
      // text and bits.
      std::vector<std::tuple<std::string, std::string, unsigned>> shares;
      // The fields' (S_K, B_K), for the phase's sum.
      std::vector<std::pair<Bound, Bound>> sums;
      for (const auto &[fk, ids] : fields) {
        const Bound B = Bound(budget.at(fk));
        Bound s = 0;
        size_t worst = ids.front();
        for (size_t id : ids) {
          s = bound_add(s, num.at(id));
          if (num.at(id) > num.at(worst)) worst = id;
        }
        sums.push_back({s, B});
        const unsigned wk = phase_grind_bits(s, B);
        const std::string where = "domain " + domain.at(fk) + ", phase " +
                                  std::to_string(ph) + ": the round target " +
                                  bound_str(B) + "/|K|";
        if (wk > kMaxGrindBits)
          fail(where + " cannot be met: the challenges' sum " + bound_str(s) +
               " (the largest '" + N[worst].name + "', of numerator " +
               bound_str(num.at(worst)) + ") needs a grind of more than " +
               std::to_string(kMaxGrindBits) + " bits, the most a phase takes");
        shares.emplace_back(where, bound_str(s), wk);
        w = std::max(w, wk);
      }
      // The phase's grind (every B_K is positive: a zero budget failed
      // above).
      const unsigned wp = phase_sum_grind_bits(sums);
      if (wp > kMaxGrindBits)
        fail("phase " + std::to_string(ph) +
             ": the round targets cannot be met: the fields' summed error " +
             "needs a grind of more than " + std::to_string(kMaxGrindBits) +
             " bits, the most a phase takes");
      const bool summed = wp > w;
      w = std::max(w, wp);
      if (w == 0) continue;
      // The report: each domain of the phase with its share and the
      // phase's grind, w bits and 2^w expected attempts.
      const std::string ground = "; the phase is ground by " +
                                 std::to_string(w) + " bits, 2^" +
                                 std::to_string(w) + " = " +
                                 std::to_string(uint64_t{1} << w) +
                                 " expected attempts";
      for (const auto &[where, s, wk] : shares)
        summary_.report.push_back(
            where + ": the challenges' sum " + s +
            (wk == 0 ? " needs no grind" : " needs a grind of " +
                                               std::to_string(wk) + " bits") +
            ground);
      if (summed)
        summary_.report.push_back("phase " + std::to_string(ph) +
                                  ": the fields' summed error needs a grind of " +
                                  std::to_string(wp) + " bits" + ground);
      put_str(summary_.descr, "phase-grind");
      put_u64(summary_.descr, ph);
      put_u64(summary_.descr, w);
      b.records().phase_grinds.push_back({ph, w});
      ran_ = true;
    }
  }

 private:
  LoweringSummary summary_;
  bool ran_ = false;
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_ROUND_TARGET_H_
