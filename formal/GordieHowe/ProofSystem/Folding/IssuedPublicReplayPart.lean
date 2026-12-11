-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2IssuedAggregation

@[expose] public section

/-!
# A disclosed local replay reference

This reference publishes every observed cell. It checks the disclosed record
with the ordinary packet reader and native replay, then pins each cell with
one affine equation. The projected linear calls remain separate literal sites.
The construction has one local equation per observed cell plus one rejection
equation.
-/

namespace GordieHowe.Folding.IssuedPublicReplayPart

open PacketReplayCircuit IssuedAggregationGame IssuedWalletProof WalletBitEquality
  VerifierReplay ProjectedQuadratics GKRClaims
open scoped Classical

variable {K W Statement S : Type} [Field K] [DecidableEq K]
  {B b m n k : ℕ} (P : Program K W Statement S n)
  (lanes : VerifierReplay.Layout B b) (w : Fin B → W) (x : Fin B → Statement)
  (allow : ProofBytes B → Prop)

/-- Linear pins for one publicly disclosed observed record. -/
noncomputable def pins (loc : Observed P b m → Coordinate k)
    (record : Observed P b m → K) : QuadraticSystem K (Coordinate k) :=
  QuadraticSystem.ofForms (Observed P b m)
    (fun z => AffineForm.var (loc z) - AffineForm.ofConst (record z))

omit [DecidableEq K] in
theorem pins_iff (loc : Observed P b m → Coordinate k)
    (record : Observed P b m → K) (a : Coordinate k → K) :
    (pins P loc record).Holds a ↔ ∀ z, a (loc z) = record z := by
  rw [pins, QuadraticSystem.ofForms_holds_iff]
  simp only [AffineForm.eval_sub, AffineForm.eval_var, AffineForm.eval_ofConst,
    sub_eq_zero]

/-- An inconsistent public row when the disclosed native replay fails. -/
noncomputable def guard (record : Observed P b m → K) :
    QuadraticSystem K (Coordinate k) :=
  QuadraticSystem.ofForms Unit
    (fun _ => AffineForm.ofConst (if Local P lanes w x allow record then 0 else 1))

theorem guard_iff (record : Observed P b m → K) (a : Coordinate k → K) :
    (guard P lanes w x allow record).Holds a ↔ Local P lanes w x allow record := by
  rw [guard, QuadraticSystem.ofForms_holds_iff]
  by_cases h : Local P lanes w x allow record <;> simp [h]

noncomputable def rows (loc : Observed P b m → Coordinate k)
    (record : Observed P b m → K) : QuadraticSystem K (Coordinate k) :=
  (pins P loc record).and (guard P lanes w x allow record)

theorem rows_iff (loc : Observed P b m → Coordinate k)
    (record : Observed P b m → K) (a : Coordinate k → K) :
    (rows P lanes w x allow loc record).Holds a ↔
      (∀ z, a (loc z) = record z) ∧ Local P lanes w x allow record := by
  rw [rows, QuadraticSystem.holds_and, pins_iff, guard_iff]

/-- A Part whose local soundness follows from public replay and linear pins. -/
noncomputable def part (loc : Observed P b m → Coordinate k)
    (record : Observed P b m → K) : Part P lanes w x allow k m where
  loc := loc
  checks := rows P lanes w x allow loc record
  local_correct := by
    intro a ha
    obtain ⟨hp, hl⟩ := (rows_iff P lanes w x allow loc record a).mp ha
    have he : a ∘ loc = record := funext hp
    exact he.symm ▸ hl

/-- One row of the root message per observed cell. -/
noncomputable def address : Observed P b m →
    Coordinate (Fintype.card (Observed P b m)) :=
  fun z => (Fintype.equivFin (Observed P b m) z, 0)

/-- A root assignment realizing any disclosed observed record. -/
noncomputable def assignment (record : Observed P b m → K) :
    Coordinate (Fintype.card (Observed P b m)) → K :=
  fun z => record ((Fintype.equivFin (Observed P b m)).symm z.1)

omit [DecidableEq K] in
theorem assignment_address (record : Observed P b m → K) :
    assignment P record ∘ address P = record := by
  funext z
  simp [assignment, address]

noncomputable def canonical (record : Observed P b m → K) :
    Part P lanes w x allow (Fintype.card (Observed P b m)) m :=
  part P lanes w x allow (address P) record

/-- Replay at any physical locations holding the disclosed honest record. -/
theorem honest_literal_at (ps : ProofBytes B) (raw : Bits m) (hp : packets B raw = some ps)
    (loc : Observed P b m → Coordinate k) (a : Coordinate k → K)
    (he : a ∘ loc = honest P lanes w x ps raw) :
    ((batch P loc (part P lanes w x allow loc (honest P lanes w x ps raw)).checks).Literal a) ↔
      allow ps ∧ ∀ j, P.finish (P.run (w j,x j,ps j) (Fin.last n)) = true := by
  let trace := honest P lanes w x ps raw
  constructor
  · intro hl
    obtain ⟨qs,hqs,ha,hfinish⟩ :=
      PacketReplayCircuit.literal_extract P lanes w x allow loc
        (part P lanes w x allow loc trace).checks a
        ((part P lanes w x allow loc trace).local_correct a) hl
    rw [he, honest_bits P lanes w x ps raw, hp] at hqs
    cases Option.some.inj hqs
    exact ⟨ha,hfinish⟩
  · rintro ⟨ha,hfinish⟩
    have hlocal : Local P lanes w x allow trace :=
      honest_local P lanes w x allow ps raw hp ha hfinish
    refine ⟨?_,?_⟩
    · change (rows P lanes w x allow loc trace).Holds a
      exact (rows_iff P lanes w x allow loc trace a).mpr
        ⟨fun z => congrFun he z,hlocal⟩
    · intro s lane
      have hi : values
          (fun l i => AffineForm.var (loc (.inr (.inl ⟨s,l,i⟩)))) a lane =
          args P trace s lane := by
        funext i
        simpa [ProjectedQuadratics.values, PacketReplayCircuit.args] using
          congrFun he (.inr (.inl ⟨s,lane,i⟩))
      have ho : values
          (fun l i => AffineForm.var (loc (.inr (.inr ⟨s,l,i⟩)))) a lane =
          result P trace s lane := by
        funext i
        simpa [ProjectedQuadratics.values, PacketReplayCircuit.result] using
          congrFun he (.inr (.inr ⟨s,lane,i⟩))
      change values
        (fun l i => AffineForm.var (loc (.inr (.inr ⟨s,l,i⟩)))) a lane =
        P.map s (values
          (fun l i => AffineForm.var (loc (.inr (.inl ⟨s,l,i⟩)))) a lane)
      rw [hi, ho]
      exact honest_lane P lanes w x ps raw s lane

/-- The disclosed honest trace is a literal witness exactly when its native
packet verifier accepts the same ordered bytes. -/
theorem honest_literal_iff (ps : ProofBytes B) (raw : Bits m)
    (hp : packets B raw = some ps) :
    ((batch P (address P)
      (canonical P lanes w x allow (honest P lanes w x ps raw)).checks).Literal
      (assignment P (honest P lanes w x ps raw))) ↔
      allow ps ∧ ∀ j, P.finish (P.run (w j,x j,ps j) (Fin.last n)) = true :=
  honest_literal_at P lanes w x allow ps raw hp (address P)
    (assignment P (honest P lanes w x ps raw))
    (assignment_address P (honest P lanes w x ps raw))

/-- Both disclosed field traces refer to the same raw bits and ordered
packet tuple. This is the full issued local relation for this reference. -/
theorem honest_pair_iff {SA SH : Type} {na nh : ℕ}
    (A : Program GoldilocksExt4 W Statement SA na)
    (H : Program GF2_256 W Statement SH nh)
    (ps : ProofBytes B) (raw : Bits m) (hp : packets B raw = some ps) :
    ((batch A (address A)
      (canonical A lanes w x allow (honest A lanes w x ps raw)).checks).Literal
        (assignment A (honest A lanes w x ps raw))) ∧
    ((batch H (address H)
      (canonical H lanes w x (fun _ => True) (honest H lanes w x ps raw)).checks).Literal
        (assignment H (honest H lanes w x ps raw))) ↔
      Accepted A H w x allow ps := by
  constructor
  · rintro ⟨ha, hh⟩
    obtain ⟨permit, fa⟩ :=
      (honest_literal_iff A lanes w x allow ps raw hp).mp ha
    obtain ⟨_, fh⟩ :=
      (honest_literal_iff H lanes w x (fun _ => True) ps raw hp).mp hh
    exact ⟨permit, fun j => ⟨fa j, fh j⟩⟩
  · rintro ⟨permit, hf⟩
    exact ⟨(honest_literal_iff A lanes w x allow ps raw hp).mpr
        ⟨permit, fun j => (hf j).1⟩,
      (honest_literal_iff H lanes w x (fun _ => True) ps raw hp).mpr
        ⟨trivial, fun j => (hf j).2⟩⟩

end GordieHowe.Folding.IssuedPublicReplayPart

namespace GordieHowe.Folding.IssuedPublicReplayPart

open PacketReplayCircuit IssuedWalletProof WalletBitEquality VerifierReplay
open ProjectedQuadratics GKRClaims V2IssuedAggregation V2SignedOpeningPair
open V2WalletWireNativeTranscript
open scoped Classical

variable {B b m : ℕ} (cap : ℕ) (sys : SystemMeta) (R : Reductions)
  (xs : Fin B → ByteArray) (lanes : VerifierReplay.Layout B b)
  (ps : ProofBytes B) (raw : Bits m)

/-- For signed V2 packets, both disclosed literal traces are equivalent to
the existing paired wallet acceptance relation on the identical bytes. -/
theorem signed_honest_pair_iff (hp : packets B raw = some ps) :
    ((batch (outerA cap sys R) (address (outerA cap sys R))
      (canonical (outerA cap sys R) lanes (fun _ => ()) xs
        (sealedPackets cap sys R xs)
        (honest (outerA cap sys R) lanes (fun _ => ()) xs ps raw)).checks).Literal
      (assignment (outerA cap sys R)
        (honest (outerA cap sys R) lanes (fun _ => ()) xs ps raw))) ∧
    ((batch (outerH cap sys R) (address (outerH cap sys R))
      (canonical (outerH cap sys R) lanes (fun _ => ()) xs (fun _ => True)
        (honest (outerH cap sys R) lanes (fun _ => ()) xs ps raw)).checks).Literal
      (assignment (outerH cap sys R)
        (honest (outerH cap sys R) lanes (fun _ => ()) xs ps raw))) ↔
      PairedWalletReplay.accepts (aProgram cap sys R) (hProgram cap sys R) (joint sys)
        (fun _ => ()) xs ps := by
  exact (honest_pair_iff (lanes := lanes) (w := fun _ => ()) (x := xs)
    (allow := sealedPackets cap sys R xs) (outerA cap sys R) (outerH cap sys R)
    ps raw hp).trans (V2IssuedAggregation.accepted_iff cap sys R xs ps)

end GordieHowe.Folding.IssuedPublicReplayPart
