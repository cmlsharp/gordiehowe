-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.RealizedProgram.LinkSites
public import GordieHowe.Language.RealizedProgram.Semantics
public import GordieHowe.Language.RealizedProgram.Interval

@[expose] public section

/-!
# GordieHowe: the meaning of a link in the exponent

A cross-field `equal` realized by the link in the exponent (`CrossRealization.link`, design note
F1 §6.5) states that the bits `X_A` of the odd domain are the bits `X_H` of the binary domain.
The link's proof binds `X_A`'s coordinates to `X_H`'s; what it gives the program is a valuation in
which they agree (`RealizedProgram.Linked`), the extracted assignment of the proof system and the
one the honest prover writes. In a linked valuation the cross-field `equal` holds
(`holdsWith_cross_of_linked`, from the operands' width and `A`'s characteristic;
`RealizedProgram.link_holds`, the soundness of the derivation step `Step.link`;
`RealizedProgram.link_holds_of_linksB` in `GordieHowe/Language/RealizedProgram/Links.lean`, from the
link check `linksB`). The link sites `linkSites` are listed with their membership lemmas.
-/

namespace GordieHowe.RealizedProgram

section

variable (ir : RealizedProgram) {I : Interp}

/-- **`linkSitesFrom` lists every link**: entry `i` of `l` with a link body is listed at `n + i`. -/
theorem mem_linkSitesFrom {c : CrossPred} {L : LinkRealization} :
    ∀ (n : ℕ) (l : List Predicate) (i : ℕ) (hi : i < l.length), l[i].body = .cross c →
      c.real = .link L → (n + i, c, L) ∈ linkSitesFrom n l
  | _, [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n, q :: qs, 0, _, hb, hr => by
    simp only [List.getElem_cons_zero] at hb
    simp [linkSitesFrom, hb, hr]
  | n, q :: qs, i + 1, hi, hb, hr => by
    have h := mem_linkSitesFrom (n + 1) qs i (by simpa using hi) (by simpa using hb) hr
    rw [show n + 1 + i = n + (i + 1) by omega] at h
    unfold linkSitesFrom
    split
    · split
      · exact List.mem_cons_of_mem _ h
      · exact h
    · exact h

/-- **Every link of the program is a link site**: a predicate whose body is a cross-field `equal`
realized by the link. -/
theorem mem_linkSites {p : ℕ} {c : CrossPred} {L : LinkRealization} (hp : p < ir.predicates.length)
    (hb : (ir.predicate p).body = .cross c) (hr : c.real = .link L) : (p, c, L) ∈ ir.linkSites := by
  have h := mem_linkSitesFrom 0 ir.predicates p hp (by
    rw [← hb, predicate_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl) hr
  simpa [linkSites] using h

/-- **`linkSitesFrom` lists only links**: an entry is entry `i` of `l`, listed at `n + i`, whose
body is a cross-field `equal` realized by the link. -/
theorem of_mem_linkSitesFrom {p : ℕ} {c : CrossPred} {L : LinkRealization} :
    ∀ (n : ℕ) (l : List Predicate), (p, c, L) ∈ linkSitesFrom n l →
      ∃ i, ∃ hi : i < l.length, p = n + i ∧ l[i].body = .cross c ∧ c.real = .link L
  | _, [], h => by simp [linkSitesFrom] at h
  | n, q :: qs, h => by
    have ih : (p, c, L) ∈ linkSitesFrom (n + 1) qs →
        ∃ i, ∃ hi : i < (q :: qs).length, p = n + i ∧ (q :: qs)[i].body = .cross c ∧
          c.real = .link L := fun h' => by
      obtain ⟨i, hi, rfl, hb, hr⟩ := of_mem_linkSitesFrom (n + 1) qs h'
      exact ⟨i + 1, by simpa using hi, by omega, by simpa using hb, hr⟩
    unfold linkSitesFrom at h
    split at h
    · rename_i c' hq
      split at h
      · rename_i L' hr
        rcases List.mem_cons.1 h with h | h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨0, by simp, by simp, by simpa using hq, hr⟩
        · exact ih h
      · exact ih h
    · exact ih h

/-- **Every link site is a link of the program**: predicate `p` of the program, its body the
cross-field `equal` `c` realized by the link `L`. -/
theorem of_mem_linkSites {p : ℕ} {c : CrossPred} {L : LinkRealization}
    (h : (p, c, L) ∈ ir.linkSites) :
    p < ir.predicates.length ∧ (ir.predicate p).body = .cross c ∧ c.real = .link L := by
  obtain ⟨i, hi, rfl, hb, hr⟩ := of_mem_linkSitesFrom 0 ir.predicates h
  refine ⟨by simpa using hi, ?_, hr⟩
  rw [Nat.zero_add, predicate_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hb

/-- **A program without links has no link site at any predicate.** -/
theorem linkSiteOf?_eq_none (h : ir.linkSites = []) (p : ℕ) : ir.linkSiteOf? p = none := by
  unfold linkSiteOf?
  split
  · rename_i hp
    split
    · rename_i c hb
      split
      · rename_i L hr
        have hm := ir.mem_linkSites hp hb hr
        rw [h] at hm
        cases hm
      · rfl
    · rfl
  · rfl

/-- **A program without links has no link key pad.** -/
theorem linkKeyPadB_eq_false (h : ir.linkSites = []) (d v : ℕ) : ir.linkKeyPadB d v = false := by
  unfold linkKeyPadB
  split
  · rw [ir.linkSiteOf?_eq_none h]
    simp
  · simp

/-- **A program without links has no linked value.** -/
theorem linkedOperandB_eq_false (h : ir.linkSites = []) (d v : ℕ) :
    ir.linkedOperandB d v = false := by
  simp [linkedOperandB, h]

/-- **A program without links places no link pads.** -/
theorem linkPadsOkB_eq_false (h : ir.linkSites = []) (d c p : ℕ) :
    ir.linkPadsOkB d c p = false := by
  simp [linkPadsOkB, ir.linkSiteOf?_eq_none h]

/-- **A program without links places no shared bits.** -/
theorem linkSharedOkB_eq_false (h : ir.linkSites = []) (d c p n : ℕ) :
    ir.linkSharedOkB d c p n = false := by
  simp [linkSharedOkB, ir.linkSiteOf?_eq_none h]

/-- **A valuation is linked** (design note F1 §6.5): at every link `(p, c, L)` of the program,
coordinate `i` of the `y` operand `X_A` is coordinate `i` of the `x` operand `X_H` read into `A`'s
field as `0` or `1`: `1` where `X_H`'s coordinate has integer reading `1`, `0` otherwise. `X_A`'s
values are committed values of `A` (`linkedValueB`), so at an environment's reader this states the
coordinates of `X_A` in the committed assignment. -/
def Linked (rd : ir.Valuation I) : Prop :=
  ∀ p c L, (p, c, L) ∈ ir.linkSites → ∀ i < ir.exprLen c.x,
    ir.evalWith rd c.dy c.y i =
      (I (ir.domainField c.dy)).ofBool
        ((I (ir.domainField c.dx)).toNat (ir.evalWith rd c.dx c.x i) == 1)

/-- **A program without links is linked at every valuation.** -/
theorem linked_of_linkSites_eq_nil (h : ir.linkSites = []) (rd : ir.Valuation I) :
    ir.Linked rd := by
  intro p c L hm
  rw [h] at hm
  cases hm

variable {ir}

/-- **A cross-field `equal` of bits holds at a linked valuation of its operands**: where `y`'s
coordinates are `x`'s read as `0` or `1` and `y`'s field reads `0` and `1` as themselves, every
reading of `y` is below `2` and equals `x`'s where `x`'s is below `2`. -/
theorem holdsWith_cross_of_linked {rd : ir.Valuation I} {c : CrossPred} (hw : c.kind.width = 1)
    (h0 : (I (ir.domainField c.dy)).toNat 0 = 0) (h1 : (I (ir.domainField c.dy)).toNat 1 = 1)
    (hl : ∀ i < ir.exprLen c.x, ir.evalWith rd c.dy c.y i =
      (I (ir.domainField c.dy)).ofBool
        ((I (ir.domainField c.dx)).toNat (ir.evalWith rd c.dx c.x i) == 1)) :
    ir.HoldsWith rd (.cross c) := by
  obtain ⟨dx, x, dy, y, k, r⟩ := c
  simp only at hw h0 h1 hl
  simp only [HoldsWith]
  rw [hw, pow_one]
  refine ⟨fun i hi => ?_, fun hx i hi => ?_⟩
  · rw [hl i hi, FieldInterp.ofBool]
    split <;> simp [h0, h1]
  · have hxi := hx i hi
    rw [hl i hi, FieldInterp.ofBool]
    split
    · rename_i hb
      rw [h1]
      exact (beq_iff_eq.1 hb)
    · rename_i hb
      rw [h0]
      simp only [beq_iff_eq] at hb
      omega

/-- **A link's cross-field `equal` holds at a linked valuation** (design note F1 §6.5; the soundness
of the derivation step `Step.link`, which checks the width and the characteristic): predicate `p`,
realized by the link, of operands of width `1` and with `A`'s field of characteristic above `2`,
holds where the valuation is `Linked`; the integer readings of `0` and `1` are lawful. -/
theorem link_holds {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String}
    (hL : I.Lawful ir primeNodes) {p : ℕ} {c : CrossPred} {L : LinkRealization}
    (hp : p < ir.predicates.length) (hb : (ir.predicate p).body = .cross c) (hr : c.real = .link L)
    (hw : c.kind.width = 1) (hc : 2 < (ir.field (ir.domainField c.dy)).characteristic)
    {rd : ir.Valuation I} (hσ : ir.Linked rd) : ir.HoldsWith rd (ir.predicate p).body := by
  obtain ⟨h0, h1⟩ := toNat_zero_one_of_lawful (f := ir.domainField c.dy) hL (by omega)
  rw [hb]
  exact holdsWith_cross_of_linked hw h0 h1 (hσ p c L (ir.mem_linkSites hp hb hr))

end

end GordieHowe.RealizedProgram
