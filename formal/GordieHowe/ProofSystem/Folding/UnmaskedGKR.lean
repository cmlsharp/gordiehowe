-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.GKRClaims

@[expose] public section

/-!
# Enforcing the GKR pad products in the unmasked outer proof

Before batching the initial linear claims, disclose the two pad factors
of each GKR layer. The verifier computes their product, then adds three
coordinate openings to the same code-switch claim list as the GKR
terminal forms. All three openings address the same decoded table. This
costs two field elements per layer and discharges the product obligation
without a second low-degree oracle.
-/

namespace GordieHowe.Folding.UnmaskedGKR

open SwitchLink GKR GKRClaims

variable {K Pub : Type} [Field K] {k d : ℕ}

def cellClaim (loc : Coordinate k) (val : K) : Claim K k 16 :=
  ⟨basis loc.1 loc.2, val⟩

theorem cellClaim_iff (loc : Coordinate k) (val : K) (M : Message K k 16) :
    (cellClaim loc val).Holds M ↔ assignment M loc = val := by
  simp [cellClaim, Claim.Holds, dot, basis, assignment, Pi.single_apply, ite_apply, ite_mul]

def triple (ab : K × K) (i : Fin 3) : K :=
  if i = 0 then ab.1 else if i = 1 then ab.2 else ab.1 * ab.2

abbrev Factors (S : LayeredCircuit K d) := Fin (S.tail.depth+1) → K × K

def productClaim (S : LayeredCircuit K d) (pad : S.PadIdx → Coordinate k) (ab : Factors S)
    (index : Fin ((S.tail.depth+1)*3)) : Claim K k 16 :=
  let (l, i) := finProdFinEquiv.symm index
  cellClaim (pad (S.padLayout.claimPad l i)) (triple (ab l) i)

def honestFactors (S : LayeredCircuit K d) (pad : S.PadIdx → Coordinate k)
    (M : Message K k 16) : Factors S := fun l =>
  (assignment M (pad (S.padLayout.claimPad l 0)), assignment M (pad (S.padLayout.claimPad l 1)))

theorem product_of_openings (S : LayeredCircuit K d) (pad : S.PadIdx → Coordinate k)
    (M : Message K k 16) (ab : Factors S) (h : ∀ i, (productClaim S pad ab i).Holds M) :
    productPads S pad M := by
  intro l
  have hs (i : Fin 3) : assignment M (pad (S.padLayout.claimPad l i)) = triple (ab l) i := by
    apply (cellClaim_iff _ _ _).mp
    simpa only [productClaim, Equiv.symm_apply_apply] using h (finProdFinEquiv (l,i))
  rw [hs 0, hs 1, hs 2]
  rfl

theorem honest_openings (S : LayeredCircuit K d) (pad : S.PadIdx → Coordinate k)
    (M : Message K k 16) (h : productPads S pad M) (index : Fin ((S.tail.depth+1)*3)) :
    (productClaim S pad (honestFactors S pad M) index).Holds M := by
  obtain ⟨⟨l,i⟩, rfl⟩ := finProdFinEquiv.surjective index
  simp only [productClaim, Equiv.symm_apply_apply, cellClaim_iff]
  fin_cases i
  · rfl
  · rfl
  · exact (h l).symm

variable [Fintype K] [DecidableEq K]

def initial (O : SwitchChain.Oracle K) (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n))
    (ab : Factors S) : SwitchChain.State K where
  O := O
  num := (1+(S.tail.depth+1))+(S.tail.depth+1)*3
  claim := Fin.addCases (terminalClaims S nodes I pad p tr) (productClaim S pad ab)

/-- Validity of the initial switch claims proves the GKR output claim on
the same nearby polynomials, including the three public product openings. -/
theorem valid_output (O : SwitchChain.Oracle K) (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n))
    (ab : Factors S) (hv : (initial O S nodes I pad p tr ab).Valid) :
    ∃ fs, RSCode.Nearby O.code O.table fs ∧
      (sourceSound S nodes I pad).reduction.claimOut (p, O.message fs) tr := by
  obtain ⟨fs, hnear, hclaims⟩ := hv
  have hl (j) : (terminalClaims S nodes I pad p tr j).Holds (O.message fs) := by
    simpa only [initial, Fin.addCases_left] using hclaims (Fin.castAdd _ j)
  have hp (j) : (productClaim S pad ab j).Holds (O.message fs) := by
    simpa only [initial, Fin.addCases_right] using hclaims (Fin.natAdd _ j)
  exact ⟨fs, hnear, terminal_implies_source_claimOut S nodes I pad p tr (O.message fs) hl
    (product_of_openings S pad (O.message fs) ab hp)⟩

/-- The terminal and product claims are checked on the unique decoded
parent. No separate promise that the GKR products hold is required. -/
theorem chain_source (O : SwitchChain.Oracle K) (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n))
    (ab : Factors S) (T : SwitchChain.Chain (initial O S nodes I pad p tr ab))
    (ha : T.accepts) (hg : ¬T.badEvent)
    (hgkr : ∀ fs, RSCode.Nearby O.code O.table fs →
      NoChallengeFlip (sourceSound S nodes I pad).reduction (p, O.message fs) tr) :
    ∃ fs, RSCode.Nearby O.code O.table fs ∧
      S.Satisfied (I.input p (assignment (O.message fs))) := by
  obtain ⟨fs, hnear, hout⟩ := valid_output O S nodes I pad p tr ab (T.extract ha hg)
  exact ⟨fs, hnear, ((sourceSound S nodes I pad).claim_iff p (O.message fs)).mp
    (claim_of_output_noFlip _ _ tr hout (hgkr fs hnear))⟩

/-- Application to the actual GH layered-circuit certificate semantics. -/
theorem chain_certificate (O : SwitchChain.Oracle K) (C : GKR.Certificate.Layered)
    (w : ℕ) (κ : ℕ → K) (d : ℕ) (hu : GKR.CertificateBridge.uniqueAssertsB w C = true)
    (hfit : C.inputs ≤ 2^d) (hr : C.ReadsBelow w) (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : (certificateSource C w κ d).PadIdx → Coordinate O.code.k) (p : Pub)
    (tr : ((certificateSource C w κ d).interaction nodes).spec.Transcript
      (Fin.last ((certificateSource C w κ d).interaction nodes).n))
    (ab : Factors (certificateSource C w κ d))
    (T : SwitchChain.Chain (initial O (certificateSource C w κ d) nodes I pad p tr ab))
    (ha : T.accepts) (hg : ¬T.badEvent)
    (hgkr : ∀ fs, RSCode.Nearby O.code O.table fs →
      NoChallengeFlip (sourceSound (certificateSource C w κ d) nodes I pad).reduction
        (p, O.message fs) tr) :
    ∃ fs, RSCode.Nearby O.code O.table fs ∧ C.Satisfied w κ (RealizedProgram.vecRead
      (I.input p (assignment (O.message fs)))) := by
  obtain ⟨fs, hnear, hs⟩ := chain_source O _ nodes I pad p tr ab T ha hg hgkr
  exact ⟨fs, hnear, GKR.CertificateBridge.toSource_satisfied hu hfit hr hs⟩

end GordieHowe.Folding.UnmaskedGKR
