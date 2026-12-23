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
// lowering, chooses the draws of the phase challenges.
//
// A phase is one verifier message: the challenges of a field drawn in it
// are decoded from one challenge point (system.h's challenges), so the
// phase's error is the sum of its challenges' numerators over |K| (a union
// bound over the challenges' events). A gadget that registered an amplifier
// (SystemCore::amplifier) can be drawn again: a second copy of its checks
// under fresh challenges of the same phase. Its event then has probability
// at most (n / |K|)^2 for its numerator n, and the strengthened gadgets of
// a phase together are charged one unit, 1 / |K| (ligero_choice.h's
// pair_within_unit; compiled_domain.h's own_rounds).
//
// The rule, per field and phase whose plain sum S exceeds B:
//   1. the candidates are the amplifiers all of whose challenges lie in the
//      phase, by decreasing numerator (ties by name);
//   2. while S' + 1 > B, S' the sum of the challenges not yet strengthened:
//      if strengthening one candidate alone reaches S' - n + 1 <= B, the
//      candidate of the smallest such n is taken (a second copy's prover
//      work is its gadget's product or fraction tree over its records,
//      whose count its numerator bounds, so the smaller numerator is the
//      cheaper copy by the work model); otherwise the candidate of the
//      largest numerator is taken, which leaves the fewest copies;
//   3. a phase that still exceeds B when no candidate is left fails the
//      compile, naming its largest challenge without a strengthening and
//      the smallest error the phase reaches.
// A gadget takes two draws or one: in every field here n^2 <= |K|, so a
// third draw lowers no charge.
//
// The choices are recorded in the system's records
// (PlanRecords::strengthened, Charge::copies), the lowering's summary
// (which the system digest and a runtime file's identity hold) and the plan's
// charges (CompilePlan::PhaseCharge::copies).
//
// The strengthening policy: a costly amplifier (SystemCore::Amplifier::
// costly: the range lookups' second fraction tree) is a candidate only
// when every domain of the field allows it (DomainProfile::
// allow_second_lookup). A phase the target asks more of than the policy
// allows fails the compile as in step 3, naming the policy.
//
// Not covered, a compile error when the target asks for them: a challenge
// whose gadget registered no amplifier (assert_in's alpha and gamma, a
// LogUp challenge shared with assert_in, an application's own challenge);
// a gadget whose challenges fall in different phases.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_ROUND_TARGET_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_ROUND_TARGET_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/lowering.h"
#include "gordiehowe/core.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/system_core.h"

namespace proofs::gordiehowe::compiler {

template <class S>
class RoundTargetLowering final : public BasicLowering<S> {
 public:
  std::string name() const override { return "round-target"; }
  // Whether the pass strengthened a gadget: a system it leaves as it is
  // records no summary, so its digest does not name the pass.
  bool ran() const { return ran_; }
  LoweringSummary summary() const override { return summary_; }

  void rewrite(ConstraintSystemBuilder<S> &b) override {
    b.set_summary(&summary_);
    auto &sys = b.system();
    using FieldKey = std::pair<size_t, const void *>;
    // Each field's budget: the least over its domains.
    std::map<FieldKey, uint64_t> budget;
    std::map<FieldKey, std::string> domain;
    // Whether the field's domains all allow a costly second draw.
    std::map<FieldKey, bool> costly_ok;
    for (const auto &d : sys.domains()) {
      const auto bd = d->round_budget();
      if (!bd) continue;
      const FieldKey k{d->field_id, d->fobj};
      costly_ok[k] = (costly_ok.count(k) == 0 || costly_ok[k]) &&
                     d->allow_second_lookup();
      auto it = budget.find(k);
      if (it == budget.end() || *bd < it->second) budget[k] = *bd;
      domain[k] = d->name;
    }
    if (budget.empty()) return;

    // The challenges' numerators at one draw: a source challenge's summed
    // degree over the predicates that read it, a realization's declared
    // charge (its exact numerator when it has one).
    std::map<size_t, Bound> num;
    std::map<std::string, size_t> by_label;
    {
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
    using Key = std::tuple<size_t, const void *, size_t>;
    std::map<Key, std::vector<size_t>> groups;
    {
      const auto &N = b.graph().nodes;
      for (const auto &[id, n] : num) {
        if (budget.count({N[id].field, N[id].fobj}) == 0) continue;
        groups[Key{N[id].field, N[id].fobj, phase.at(id)}].push_back(id);
      }
    }
    std::set<size_t> used;
    for (const auto &[key, ids] : groups) {
      const FieldKey fk{std::get<0>(key), std::get<1>(key)};
      const Bound B = Bound(budget.at(fk));
      Bound plain = 0;
      for (size_t id : ids) plain = bound_add(plain, num.at(id));
      if (!(plain > B)) continue;
      const Bound before = plain;
      const std::set<size_t> in_phase(ids.begin(), ids.end());
      // The candidates: (numerator, amplifier), largest first.
      struct Candidate {
        Bound n;
        size_t amp;
      };
      std::vector<Candidate> cands;
      const auto &amps = sys.amplifiers();
      // Whether the policy kept a costly amplifier of the phase out.
      bool refused = false;
      for (size_t a = 0; a < amps.size(); ++a) {
        if (used.count(a) != 0 || amps[a].challenges.empty()) continue;
        bool all = true;
        Bound n = 0;
        for (size_t c : amps[a].challenges) {
          all = all && in_phase.count(c) != 0;
          if (all) n = bound_add(n, num.at(c));
        }
        if (all && amps[a].costly && !costly_ok.at(fk)) {
          refused = true;
          continue;
        }
        if (all) cands.push_back({n, a});
      }
      std::sort(cands.begin(), cands.end(),
                [&](const Candidate &x, const Candidate &y) {
                  if (x.n != y.n) return x.n > y.n;
                  return amps[x.amp].name < amps[y.amp].name;
                });
      std::set<size_t> strengthened_ids;
      bool any = false;
      std::string chosen;
      while (bound_add(plain, Bound(1)) > B && !cands.empty()) {
        // The smallest candidate that reaches the target alone, else the
        // largest.
        size_t pick = 0;
        const char *rule = "largest numerator";
        for (size_t i = cands.size(); i-- > 0;)
          if (!(bound_add(plain - cands[i].n, Bound(1)) > B)) {
            pick = i;
            rule = "smallest numerator that reaches the target";
            break;
          }
        const Candidate c = cands[pick];
        cands.erase(cands.begin() + long(pick));
        const std::string label = strengthen(b, c.amp, c.n);
        used.insert(c.amp);
        for (size_t x : sys.amplifiers()[c.amp].challenges)
          strengthened_ids.insert(x);
        plain = plain - c.n;
        any = true;
        chosen += (chosen.empty() ? "" : ", ") + label + " (" +
                  bound_str(c.n) + ", by " + rule + ")";
      }
      const Bound after = any ? bound_add(plain, Bound(1)) : plain;
      const auto &N = b.graph().nodes;
      const std::string where =
          "domain " + domain.at(fk) + ", phase " +
          std::to_string(std::get<2>(key)) + ": the round target " +
          bound_str(B) + "/|K|";
      if (after > B) {
        // The largest challenge left at one draw.
        size_t worst = SIZE_MAX;
        for (size_t id : ids)
          if (strengthened_ids.count(id) == 0 &&
              (worst == SIZE_MAX || num.at(id) > num.at(worst)))
            worst = id;
        fail(where + " cannot be met: " +
             (worst == SIZE_MAX
                  ? std::string("every challenge of the phase is drawn twice")
                  : "the challenge '" + N[worst].name + "', of numerator " +
                        bound_str(num.at(worst)) +
                        ", has no strengthening the compiler applies" +
                        (refused ? " under the domain's strengthening policy "
                                   "(allow_second_lookup = false: no second "
                                   "draw of a range lookup's challenge)"
                                 : "")) +
             ", and the phase's smallest reachable error is " +
             bound_str(after) + "/|K| (" +
             (chosen.empty() ? std::string("no gadget")
                             : "after a second draw of " + chosen) +
             ")");
      }
      summary_.report.push_back(where + ": the challenges' sum " +
                                bound_str(before) + " becomes " +
                                bound_str(after) + " with a second draw of " +
                                chosen);
    }
    // A copy declares nothing a lowering would have to realize.
    size_t req = 0;
    for (const auto &d : sys.domains()) req += d->pending_requests();
    if (req != 0 || sys.pending_equalities() != 0)
      fail("the round target's pass: a gadget's second copy declared a "
           "range request or an equality, which no lowering runs after it "
           "to realize");
  }

 private:
  // Declares the second copy of amplifier AMP, of numerator N, and records
  // it; returns its label for the report.
  std::string strengthen(ConstraintSystemBuilder<S> &b, size_t amp,
                         const Bound &n) {
    auto &sys = b.system();
    // A copy of the amplifier: its closure may register amplifiers of its
    // own, which moves the list.
    const auto a = sys.amplifiers()[amp];
    const unsigned copies = 2;
    PlanRecords::Strengthened rec;
    rec.gadget = a.name;
    rec.copies = copies;
    rec.numerator = n;
    {
      const auto &N = b.graph().nodes;
      for (size_t c : a.challenges) rec.challenges.push_back(N[c].name);
    }
    // Every predicate with a degree in one of the gadget's challenges is
    // one of the gadget's own, which the copy declares again: a predicate
    // outside it would be checked at the first draw alone while its degree
    // is charged as two draws.
    // Per challenge, the degrees in it of the gadget's predicates, one per
    // predicate that reads it.
    std::vector<std::vector<size_t>> own_degrees(a.challenges.size());
    std::vector<size_t> preds_before;
    for (const auto &d : sys.domains()) {
      const auto degs = d->predicate_degrees();
      preds_before.push_back(degs.size());
      for (size_t k = 0; k < degs.size(); ++k)
        for (const auto &[c, deg] : degs[k].second) {
          const auto at =
              std::find(a.challenges.begin(), a.challenges.end(), c);
          if (at == a.challenges.end()) continue;
          if (d->index != a.own.domain || k < a.own.begin || k >= a.own.end)
            fail("the round target's pass: the challenge '" +
                 b.graph().nodes[c].name + "' of '" + a.name +
                 "' is drawn a second time and the predicate '" +
                 degs[k].first + "' of domain " + d->name +
                 ", which is not one of the gadget's own, reads it (degree " +
                 (deg == kCircuitDegree ? std::string("of a circuit")
                                        : std::to_string(deg)) +
                 "): the second copy does not check it again");
          own_degrees[size_t(at - a.challenges.begin())].push_back(deg);
        }
    }
    const size_t first = b.graph().nodes.size();
    const std::vector<size_t> fresh = a.again(copies);
    const auto &N = b.graph().nodes;
    if (fresh.size() != a.challenges.size())
      fail("the round target's pass: the second copy of '" + a.name +
           "' has " + std::to_string(fresh.size()) + " challenges for " +
           std::to_string(a.challenges.size()));
    for (size_t i = 0; i < fresh.size(); ++i) {
      const size_t c = fresh[i];
      if (c < first || c >= N.size() || N[c].kind != Kind::kChallenge ||
          N[c].field != N[a.challenges[i]].field ||
          N[c].fobj != N[a.challenges[i]].fobj ||
          N[c].n != N[a.challenges[i]].n)
        fail("the round target's pass: the second copy of '" + a.name +
             "' does not draw a fresh challenge for '" +
             N[a.challenges[i]].name + "'");
      rec.redraws.push_back(N[c].name);
    }
    // A committed value among the copy's nodes would be chosen after the
    // first copy's challenges.
    for (size_t id = first; id < N.size(); ++id)
      if (N[id].kind != Kind::kChallenge &&
          N[id].kind != Kind::kPublicCompute && N[id].kind != Kind::kConstant)
        fail("the round target's pass: the second copy of '" + a.name +
             "' declares '" + N[id].name +
             "', which is no challenge and no public value");
    // The copy's predicates have, in its challenges, the degrees the
    // gadget's own have in the first copy's, predicate by predicate: per
    // challenge, the two lists of degrees are equal up to order.
    {
      std::vector<std::vector<size_t>> copy_degrees(fresh.size());
      size_t di = 0;
      for (const auto &d : sys.domains()) {
        const auto degs = d->predicate_degrees();
        for (size_t k = preds_before.at(di); k < degs.size(); ++k)
          for (const auto &[c, deg] : degs[k].second) {
            const auto at = std::find(fresh.begin(), fresh.end(), c);
            if (at == fresh.end()) continue;
            copy_degrees[size_t(at - fresh.begin())].push_back(deg);
          }
        ++di;
      }
      for (size_t i = 0; i < fresh.size(); ++i) {
        std::sort(copy_degrees[i].begin(), copy_degrees[i].end());
        std::sort(own_degrees[i].begin(), own_degrees[i].end());
      }
      for (size_t i = 0; i < fresh.size(); ++i)
        if (copy_degrees[i] != own_degrees[i])
          fail("the round target's pass: the second copy of '" + a.name +
               "' does not declare the predicates of the first again (the "
               "degrees in '" + N[fresh[i]].name + "' and in '" +
               N[a.challenges[i]].name + "' differ)");
    }
    for (auto &ch : b.records().charges)
      if (std::find(rec.challenges.begin(), rec.challenges.end(), ch.label) !=
          rec.challenges.end())
        ch.copies = copies;
    put_str(summary_.descr, "strengthened");
    put_str(summary_.descr, rec.gadget);
    put_u64(summary_.descr, rec.copies);
    put_u64(summary_.descr, rec.challenges.size());
    for (size_t i = 0; i < rec.challenges.size(); ++i) {
      put_str(summary_.descr, rec.challenges[i]);
      put_str(summary_.descr, rec.redraws[i]);
    }
    b.records().strengthened.push_back(rec);
    ran_ = true;
    return a.name;
  }

  LoweringSummary summary_;
  bool ran_ = false;
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_ROUND_TARGET_H_
