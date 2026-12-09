-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchChain
public import GordieHowe.ProofSystem.GKR.SourceInput
public import GordieHowe.ProofSystem.GKR.SourceCircuit
public import GordieHowe.ProofSystem.GKR.CertificateBridge
public import GordieHowe.Foundations.Algebra.AffineFormCoeff

@[expose] public section

/-!
# GKR's terminal affine rows as compact switch claims

The source-derived GH GKR reduction has a non-linear source claim: circuit
satisfaction. Its terminal constraints comprise one affine input row, one
affine finalization row per GKR layer, and separately routed product-pad
equations. This module puts the affine rows into the exact `SwitchChain.Claim`
format of a 16-row initial commitment. Product pads remain explicit; treating
them as linear claims would be unsound.
-/

namespace GordieHowe.Folding.GKRClaims

open SwitchLink GKR
open scoped Classical NNReal

/-- An actual full transcript has no verifier challenge that makes the
source reduction's state true after it was false. This identifies the
exceptional event charged by its proved round-by-round bounds. -/
def NoChallengeFlip {n : ℕ} {P : IOP.ProtocolSpec n} {Ctx : Type}
    [∀ i, Fintype (P.Challenge i)] {ε : P.ChallengeIdx → ℝ≥0}
    (R : IOP.ClaimReduction P Ctx ε) (c : Ctx)
    (tr : P.Transcript (Fin.last n)) : Prop :=
  ∀ i : P.ChallengeIdx,
    R.S i.1.succ c (tr.take i.1.succ (Fin.le_last _)) →
      R.S i.1.castSucc c (tr.take i.1.castSucc (Fin.le_last _))

/-- If the actual GKR challenges caused no exceptional state flip, a true
terminal claim implies the source claim. Prover messages cannot cause flips
by `ClaimReduction.next`; this proof walks the concrete transcript backwards. -/
theorem claim_of_output_noFlip {n : ℕ} {P : IOP.ProtocolSpec n} {Ctx : Type}
    [∀ i, Fintype (P.Challenge i)] {ε : P.ChallengeIdx → ℝ≥0}
    (R : IOP.ClaimReduction P Ctx ε) (c : Ctx)
    (tr : P.Transcript (Fin.last n)) (hout : R.claimOut c tr)
    (hgood : NoChallengeFlip R c tr) : R.claim c := by
  have back : ∀ m : Fin (n + 1),
      R.S m c (tr.take m (Fin.le_last _)) → R.claim c := by
    intro m
    induction m using Fin.induction with
    | zero =>
      intro hs
      exact R.claim_of_S hs
    | succ j ih =>
      intro hs
      have hpre : R.S j.castSucc c (tr.take j.castSucc (Fin.le_last _)) := by
        by_cases hd : P.dir j = .P_to_V
        · let post : P.Transcript j.succ := tr.take j.succ (Fin.le_last _)
          let pre : P.Transcript j.castSucc := tr.take j.castSucc (Fin.le_last _)
          have hc : P.concat pre (post ⟨j, by simp⟩) = post := by
            exact P.concat_take_succ post
          by_contra hn
          have hnever := R.next j hd c pre (post ⟨j, by simp⟩) hn
          apply hnever
          rw [hc]
          exact hs
        · have hv : P.dir j = .V_to_P := by
            cases hdir : P.dir j <;> simp_all
          exact hgood ⟨j, hv⟩ hs
      exact ih hpre
  apply back (Fin.last n)
  have hlast : tr.take (Fin.last n) (Fin.le_last _) = tr := by
    funext i
    rfl
  rw [hlast]
  exact R.full c tr hout

variable {K Pub : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

abbrev Coordinate (k : ℕ) := Fin k × Fin 16

def assignment (M : Message K k 16) : Coordinate k → K := fun z => M z.1 z.2

/-- A finite affine row vanishes precisely when its coefficient dot product
equals the negative constant. -/
def ofAffine (a : AffineForm K (Coordinate k)) : Claim K k 16 where
  weights i j := a.coeff (i, j)
  target := -a.eval 0

omit [Fintype K] [DecidableEq K] in
theorem holds_ofAffine (a : AffineForm K (Coordinate k)) (M : Message K k 16) :
    (ofAffine a).Holds M ↔ a.eval (assignment M) = 0 := by
  have hs : a.eval (assignment M) = dot (ofAffine a).weights M + a.eval 0 := by
    rw [AffineForm.eval_eq_sum_coeff]
    simp only [Fintype.sum_prod_type]
    rfl
  constructor
  · intro h
    change dot (ofAffine a).weights M = -a.eval 0 at h
    rw [hs, h]
    ring
  · intro h
    change dot (ofAffine a).weights M = -a.eval 0
    rw [hs] at h
    exact add_eq_zero_iff_eq_neg.mp h

variable {d : ℕ}

/-- The actual source interaction of a fixed GH GKR circuit, with its
terminal input read from the 16-row message. -/
noncomputable def sourceSound (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate k) Pub d)
    (pad : S.PadIdx → Coordinate k) :
    (S.interaction nodes).Sound
      (fun p M => I.input p (assignment M))
      (fun M => assignment M ∘ pad)
      (fun p M => S.Satisfied (I.input p (assignment M))) (S.error nodes) :=
  S.sound nodes (fun p M => I.input p (assignment M))
    (fun M => assignment M ∘ pad)
    (fun p M => S.Satisfied (I.input p (assignment M))) (fun _ _ h => h)

/-- The terminal rows extracted from the *source-derived* GKR transcript:
the input equality first, then every layer finalization equation. -/
def terminalClaims (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate k) Pub d)
    (pad : S.PadIdx → Coordinate k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n)) :
    Fin (1 + (S.tail.depth + 1)) → Claim K k 16 :=
  Fin.cases
    (ofAffine (SourceInput.inputForm I pad (S.interaction nodes) p tr))
    (fun l => ofAffine
      (GKR.Transcript.finalExpr S.padLayout ((S.interaction nodes).transcript tr) pad
        (Fin.cast (Nat.add_comm 1 S.tail.depth) l)).form)

/-- The GKR product pads are genuine quadratic constraints on the decoded
message, held separate from `terminalClaims`. -/
def productPads (S : LayeredCircuit K d) (pad : S.PadIdx → Coordinate k)
    (M : Message K k 16) : Prop :=
  ∀ l : Fin (S.tail.depth + 1),
    assignment M (pad (S.padLayout.claimPad l 0)) *
      assignment M (pad (S.padLayout.claimPad l 1)) =
        assignment M (pad (S.padLayout.claimPad l 2))

theorem terminalClaims_iff (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate k) Pub d)
    (pad : S.PadIdx → Coordinate k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n))
    (M : Message K k 16) :
    (∀ j, (terminalClaims S nodes I pad p tr j).Holds M) ↔
      (SourceInput.inputForm I pad (S.interaction nodes) p tr).eval (assignment M) = 0 ∧
      ∀ l : Fin (S.tail.depth + 1),
        (GKR.Transcript.finalExpr S.padLayout ((S.interaction nodes).transcript tr) pad l).eval
          (assignment M) = 0 := by
  constructor
  · intro h
    constructor
    · exact (holds_ofAffine _ M).mp (h 0)
    · intro l
      let j : Fin (1 + S.tail.depth) := Fin.cast (Nat.add_comm 1 S.tail.depth).symm l
      have hj := h j.succ
      have he := (holds_ofAffine _ M).mp hj
      simpa [terminalClaims, j, GKR.Transcript.Affine.eval_form] using he
  · rintro ⟨hin, hfin⟩ j
    induction j using Fin.cases with
    | zero => exact (holds_ofAffine _ M).mpr hin
    | succ l =>
      apply (holds_ofAffine _ M).mpr
      simpa [terminalClaims, GKR.Transcript.Affine.eval_form] using
        hfin (Fin.cast (Nat.add_comm 1 S.tail.depth) l)

/-- All compact terminal affine claims plus the routed product-pad equations
imply the *actual output claim* of the source-derived GH GKR reduction. -/
theorem terminal_implies_source_claimOut (S : LayeredCircuit K d)
    (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate k) Pub d)
    (pad : S.PadIdx → Coordinate k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n))
    (M : Message K k 16)
    (hlinear : ∀ j, (terminalClaims S nodes I pad p tr j).Holds M)
    (hproduct : productPads S pad M) :
    (sourceSound S nodes I pad).reduction.claimOut (p, M) tr := by
  obtain ⟨hinput, hfinal⟩ := (terminalClaims_iff S nodes I pad p tr M).mp hlinear
  apply ((sourceSound S nodes I pad).claimOut_iff p M tr).2
  constructor
  · intro l
    refine ⟨hproduct l, ?_⟩
    exact (GKR.Transcript.finalExpr_eval_iff S.padLayout
      ((S.interaction nodes).transcript tr) pad (assignment M) l (hproduct l)).mp (hfinal l)
  · have he := SourceInput.inputPolynomial_eval I pad (S.interaction nodes) p tr (assignment M)
    rw [← AffineForm.eval_toMvPolynomial,
      SourceInput.toMvPolynomial_inputForm I pad (S.interaction nodes) p tr, he] at hinput
    exact sub_eq_zero.mp hinput

/-- The initial oracle state whose linear claims are exactly the terminal
rows of one source-derived GKR transcript. -/
def initialState (O : SwitchChain.Oracle K) (S : LayeredCircuit K d)
    (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n)) :
    SwitchChain.State K where
  O := O
  num := 1 + (S.tail.depth + 1)
  claim := terminalClaims S nodes I pad p tr

/-- Extraction of a nearby initial message satisfying all compact linear
rows, together with the separately enforced product pads, yields the real
GKR reduction output claim for that *same* message. -/
theorem valid_source_output (O : SwitchChain.Oracle K) (S : LayeredCircuit K d)
    (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n))
    (hvalid : (initialState O S nodes I pad p tr).Valid)
    (hproducts : ∀ fs, RSCode.Nearby O.code O.table fs →
      productPads S pad (O.message fs)) :
    ∃ fs, RSCode.Nearby O.code O.table fs ∧
      (sourceSound S nodes I pad).reduction.claimOut (p, O.message fs) tr := by
  obtain ⟨fs, hnear, hclaims⟩ := hvalid
  refine ⟨fs, hnear, ?_⟩
  exact terminal_implies_source_claimOut S nodes I pad p tr (O.message fs)
    hclaims (hproducts fs hnear)

/-- The switch chain supplies `hvalid` above from an accepting base
disclosure and the absence of its enumerated bad events. -/
theorem chain_source_output (O : SwitchChain.Oracle K) (S : LayeredCircuit K d)
    (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n))
    (T : SwitchChain.Chain (initialState O S nodes I pad p tr))
    (haccept : T.accepts) (hgood : ¬T.badEvent)
    (hproducts : ∀ fs, RSCode.Nearby O.code O.table fs →
      productPads S pad (O.message fs)) :
    ∃ fs, RSCode.Nearby O.code O.table fs ∧
      (sourceSound S nodes I pad).reduction.claimOut (p, O.message fs) tr :=
  valid_source_output O S nodes I pad p tr (T.extract haccept hgood) hproducts

/-- The final GKR soundness step is expressed by the reduction's own state,
not by an assumed implication from its output claim to circuit satisfaction.
For a transcript with no challenge flip, the extracted message satisfies the
non-linear source circuit. -/
theorem chain_source_circuit (O : SwitchChain.Oracle K) (S : LayeredCircuit K d)
    (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)
    (tr : (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n))
    (T : SwitchChain.Chain (initialState O S nodes I pad p tr))
    (haccept : T.accepts) (hgood : ¬T.badEvent)
    (hproducts : ∀ fs, RSCode.Nearby O.code O.table fs →
      productPads S pad (O.message fs))
    (hgkr : ∀ fs, RSCode.Nearby O.code O.table fs →
      NoChallengeFlip (sourceSound S nodes I pad).reduction (p, O.message fs) tr) :
    ∃ fs, RSCode.Nearby O.code O.table fs ∧
      S.Satisfied (I.input p (assignment (O.message fs))) := by
  obtain ⟨fs, hnear, hout⟩ := chain_source_output O S nodes I pad p tr T
    haccept hgood hproducts
  refine ⟨fs, hnear, ?_⟩
  exact ((sourceSound S nodes I pad).claim_iff p (O.message fs)).mp
    (claim_of_output_noFlip (sourceSound S nodes I pad).reduction (p, O.message fs)
      tr hout (hgkr fs hnear))

/-- A checked GH layered certificate supplies a concrete source circuit,
including assertion corners and multiplication gates. -/
def certificateSource (C : GKR.Certificate.Layered) (w : ℕ)
    (κ : ℕ → K) (d : ℕ) : LayeredCircuit K d :=
  GKR.CertificateBridge.toSource C w κ d

/-- A concrete checked one-input GH certificate. With no encoded layers the
bridge emits its documented squaring layer, a genuine multiplication gate. -/
def oneInputSquare : GKR.Certificate.Layered := ⟨1, []⟩

theorem oneInputSquare_checks :
    GKR.CertificateBridge.uniqueAssertsB 1 oneInputSquare = true ∧
      oneInputSquare.inputs ≤ 2 ^ 0 ∧ oneInputSquare.ReadsBelow 1 := by
  constructor
  · rfl
  constructor
  · norm_num [oneInputSquare]
  · trivial

omit [Fintype K] in
/-- The concrete source circuit accepts exactly the zero input, since its
sole output is that input squared. -/
theorem oneInputSquare_source_iff (x : K) :
    (certificateSource oneInputSquare 1 (fun _ => (0 : K)) 0).Satisfied
      (fun _ => x) ↔ x = 0 := by
  simp [certificateSource, oneInputSquare, GKR.CertificateBridge.toSource,
    GKR.CertificateBridge.ofLayers, GKR.CertificateBridge.squares,
    LayeredCircuit.Satisfied, LayeredCircuit.circuit, LayeredCircuit.inputIndex,
    GKR.Circuit.Satisfied, GKR.Circuit.eval, GKR.Circuit.output,
    GKR.Circuit.AssertionsHold, GKR.Layer.product, GKR.Layer.assertions]
  rfl

/-- For an arbitrary GH layered certificate passing the existing gate checks,
the chain's extracted message satisfies the certificate relation outside the
enumerated switch and GKR challenge events. -/
theorem chain_certificate_relation (O : SwitchChain.Oracle K)
    (C : GKR.Certificate.Layered) (w : ℕ) (κ : ℕ → K) (d : ℕ)
    (hu : GKR.CertificateBridge.uniqueAssertsB w C = true)
    (hfit : C.inputs ≤ 2 ^ d) (hr : C.ReadsBelow w)
    (nodes : Sumcheck.Nodes K)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
    (pad : (certificateSource C w κ d).PadIdx → Coordinate O.code.k)
    (p : Pub)
    (tr : ((certificateSource C w κ d).interaction nodes).spec.Transcript
      (Fin.last ((certificateSource C w κ d).interaction nodes).n))
    (T : SwitchChain.Chain
      (initialState O (certificateSource C w κ d) nodes I pad p tr))
    (haccept : T.accepts) (hgood : ¬T.badEvent)
    (hproducts : ∀ fs, RSCode.Nearby O.code O.table fs →
      productPads (certificateSource C w κ d) pad (O.message fs))
    (hgkr : ∀ fs, RSCode.Nearby O.code O.table fs →
      NoChallengeFlip
        (sourceSound (certificateSource C w κ d) nodes I pad).reduction
        (p, O.message fs) tr) :
    ∃ fs, RSCode.Nearby O.code O.table fs ∧
      C.Satisfied w κ (RealizedProgram.vecRead
        (I.input p (assignment (O.message fs)))) := by
  obtain ⟨fs, hnear, hsource⟩ := chain_source_circuit O (certificateSource C w κ d)
    nodes I pad p tr T haccept hgood hproducts hgkr
  refine ⟨fs, hnear, ?_⟩
  exact GKR.CertificateBridge.toSource_satisfied hu hfit hr hsource

end GordieHowe.Folding.GKRClaims
