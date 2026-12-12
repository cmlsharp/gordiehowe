-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.FieldProof.Part
public import GordieHowe.ProofSystem.FieldProof.CommitProve
public import GordieHowe.ProofSystem.FieldProof.Respec

@[expose] public section

/-!
# A masked reduction on renamed cells

A masked reduction `M` on cells `ι` and logical coordinates `Z`, an equivalence of cells
`e : ι ≃ ι'` and one of coordinates `ez : Z ≃ Z'` give the masked reduction on `ι'` and `Z'` with
every row and claim's variables renamed (`MaskedReduction.recell`): the same protocol, rows, product
triples and claims. Read at cells `x' : ι' → F`, its output holds exactly when `M`'s holds at
`x' ∘ e` (`MaskedReduction.outHolds_recell`), at a logical assignment `view'` that reads at `x'`
what `view` reads at `x' ∘ e` (`RecellView`). The objects of `M` carry over with the same content:

* soundness, for the relation read at the old witness of each new one (`MaskedReduction.Sound.recell`),
  with the same errors;
* the simulator, unchanged (the protocol is the same);
* the honest prover, the same pads and transcripts, committing the new witness where it commits
  the old (`MaskedReduction.Honest.recell`);
* a part, with the same errors and charges (`Part.recell`), and how cells commit the honest
  prover, at the renamed pad cells (`Part.Commits.recell`).

A commit-and-prove system on `ι` gives one on `ι'` with the same oracle messages, rounds, proof
phase and verifier, its extracted cells renamed (`CommitProve.recell`), with the same soundness
and errors (`CommitProve.Sound.recell`).
-/

namespace GordieHowe.FieldProof

open IOP IOP.ProtocolSpec
open scoped NNReal

variable {F ι ι' : Type} [Field F] [Fintype ι] [Fintype ι'] (e : ι ≃ ι')

/-- **A product layout on renamed cells**: each operand and result at its renamed cell. -/
def _root_.GordieHowe.Ligero.Routing.ProductLayout.recell {Q : Type}
    (L : Ligero.Routing.ProductLayout ι Q) : Ligero.Routing.ProductLayout ι' Q where
  source q k := e (L.source q k)

/-- **Rows on renamed cells hold** at `x'` exactly when the rows hold at `x' ∘ e`. -/
theorem rowsHold_recell {Lin Q : Type} (linear : Lin → AffineForm F ι)
    (products : Ligero.Routing.ProductLayout ι Q) (x' : ι' → F) :
    RowsHold (fun l => (linear l).rename e) (products.recell e) x' ↔
      RowsHold linear products (x' ∘ e) := by
  constructor
  · intro h
    exact ⟨fun l => by simpa only [AffineForm.eval_rename] using h.linear l, h.products⟩
  · intro h
    exact ⟨fun l => by simpa only [AffineForm.eval_rename] using h.linear l, h.products⟩

variable {Z Z' : Type} (ez : Z ≃ Z')

/-- **A logical assignment read on renamed cells and coordinates**: `view'` reads at the cells
`x'` and the coordinate `ez z` what `view` reads at `x' ∘ e` and `z`. -/
def RecellView (view : (ι → F) → Z → F) (view' : (ι' → F) → Z' → F) : Prop :=
  ∀ x', view' x' ∘ ez = view (x' ∘ e)

namespace MaskedReduction

variable {Pub Wit Wit' : Type} {cells : Wit → ι → F} {cells' : Wit' → ι' → F} {nc : ℕ}
  (M : MaskedReduction F ι Pub Wit cells Z nc)

/-- **The masked reduction `M` on renamed cells and coordinates**: the same protocol; every row's
and every claim's variables renamed. -/
def recell : MaskedReduction F ι' Pub Wit' cells' Z' nc where
  n := M.n
  spec := M.spec
  Lin := M.Lin
  linear p tr l := (M.linear p tr l).rename e
  Q := M.Q
  products := M.products.recell e
  claims p tr c := (M.claims p tr c).rename ez

variable {M} {view : (ι → F) → Z → F} {view' : (ι' → F) → Z' → F}

/-- **The output on renamed cells holds** at `x'` exactly when `M`'s holds at `x' ∘ e`. -/
theorem outHolds_recell (hv : RecellView e ez view view') (p : Pub)
    (tr : M.spec.Transcript (Fin.last M.n)) (x' : ι' → F) :
    (M.recell e ez (cells' := cells')).OutHolds view' p tr x' ↔
      M.OutHolds view p tr (x' ∘ e) := by
  constructor
  · intro h
    refine ⟨(rowsHold_recell e (M.linear p tr) M.products x').mp h.rows, fun c => ?_⟩
    have hc := h.claims c
    simp only [recell, AffineForm.eval_rename] at hc
    rw [hv] at hc
    exact hc
  · intro h
    refine ⟨(rowsHold_recell e (M.linear p tr) M.products x').mpr h.rows, fun c => ?_⟩
    show ((M.claims p tr c).rename ez).eval (view' x') = 0
    rw [AffineForm.eval_rename, hv]
    exact h.claims c

/-- **Soundness of `M` gives soundness on renamed cells** for the relation read at the old witness
`ew w'` of each new one, with the same errors; `hw`: the new witness's cells are the old
witness's renamed. -/
def Sound.recell (hv : RecellView e ez view view') {ew : Wit' → Wit}
    (hw : ∀ w', cells (ew w') = cells' w' ∘ e) {sat : Pub → Wit → Prop}
    {ε : M.spec.ChallengeIdx → ℝ≥0} (S : M.Sound view sat ε) :
    (M.recell e ez (cells' := cells')).Sound view' (fun p w' => sat p (ew w')) ε where
  reduction := S.reduction.comap fun c => ⟨c.pub, ew c.wit⟩
  claim_iff p w' := S.claim_iff p (ew w')
  claimOut_iff p w' tr := (S.claimOut_iff p (ew w') tr).trans (by
    rw [hw]
    exact (outHolds_recell e ez hv p tr (cells' w')).symm)

/-- **The honest prover of `M` on renamed cells**: the same pads and transcripts, committing the
new witness `w'` where it commits the old `ew w'`; the same simulator. -/
def Honest.recell (hv : RecellView e ez view view') {ew : Wit' → Wit}
    (hw : ∀ w', cells (ew w') = cells' w' ∘ e) {In : Type} {dom : Pub → In → Prop} {S : M.Sim}
    (H : M.Honest view In dom S) :
    (M.recell e ez (cells' := cells')).Honest view' In dom S where
  Pads := H.Pads
  prover := H.prover
  Commits p x π w' := H.Commits p x π (ew w')
  complete p x hx π w' hw' ch := (outHolds_recell e ez hv p _ (cells' w')).mpr (by
    rw [← hw]
    exact H.complete p x hx π (ew w') hw' ch)
  identDistrib := H.identDistrib


/-- **Renaming cells commutes with two masked reductions in sequence.** -/
theorem recell_append {n₁ n₂ : ℕ} (A : MaskedReduction F ι Pub Wit cells Z n₁)
    (B : MaskedReduction F ι Pub Wit cells Z n₂) :
    (A.append B).recell e ez (cells' := cells') =
      (A.recell e ez (cells' := cells')).append (B.recell e ez) := by
  have hl : ∀ p tr, (fun l => ((A.append B).linear p tr l).rename e) =
      Sum.elim (fun l => (A.linear p tr.left l).rename e)
        (fun l => (B.linear p tr.right l).rename e) := fun p tr => by
    funext l
    cases l <;> rfl
  have hq : (A.products.sum B.products).recell e =
      (A.products.recell e).sum (B.products.recell e) := by
    show (⟨_⟩ : Ligero.Routing.ProductLayout ι' _) = ⟨_⟩
    congr 1
    funext q k
    cases q <;> rfl
  have hc : ∀ p tr, (fun c => ((A.append B).claims p tr c).rename ez) =
      Fin.append (fun c => (A.claims p tr.left c).rename ez)
        (fun c => (B.claims p tr.right c).rename ez) := fun p tr => by
    funext c
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simp only [append, Fin.append_left]
    · simp only [append, Fin.append_right]
  simp only [recell, append, MaskedRowReduction.append]
  congr 1
  · congr 1
    all_goals first
      | (funext p tr; exact hl p tr)
      | exact hq
  · funext p tr
    exact hc p tr


/-- **Renaming cells commutes with a list of masked reductions in sequence.** -/
theorem recell_ofList {β : Type} {ncOf : β → ℕ}
    (M : (b : β) → MaskedReduction F ι Pub Wit cells Z (ncOf b)) :
    (l : List β) → (ofList M l).recell e ez (cells' := cells') =
      ofList (fun b => (M b).recell e ez (cells' := cells')) l
  | [] => by
    show (static _).recell e ez = static _
    simp only [recell, static, MaskedRowReduction.static]
    congr 1
    · congr 1
      · funext p tr l
        exact l.elim
      · show (⟨_⟩ : Ligero.Routing.ProductLayout ι' Empty) = ⟨_⟩
        congr 1
        funext q
        exact q.elim
    · funext p tr c
      exact c.elim0
  | b :: l => (recell_append e ez (M b) (ofList M l)).trans
      (congrArg ((M b).recell e ez).append (recell_ofList M l))


/-- **Renaming cells and renaming messages commute.** -/
theorem recell_respec {n' : ℕ} {P : ProtocolSpec n'} [∀ i, Fintype (P.Challenge i)]
    [∀ i, DecidableEq (P.Challenge i)] [∀ i, Inhabited (P.Challenge i)]
    (g : P.MsgEquivLen M.spec) :
    (M.respec g).recell e ez (cells' := cells') = (M.recell e ez (cells' := cells')).respec g :=
  rfl

end MaskedReduction

namespace Part

variable {Pub Wit Wit' : Type} {cells : Wit → ι → F} {cells' : Wit' → ι' → F} {nc : ℕ}
  {M : MaskedReduction F ι Pub Wit cells Z nc} {view : (ι → F) → Z → F}
  {view' : (ι' → F) → Z' → F}

/-- **A part on renamed cells**: the relation read at the old witness, the same errors and
charges. -/
noncomputable def recell (hv : RecellView e ez view view') {ew : Wit' → Wit}
    (hw : ∀ w', cells (ew w') = cells' w' ∘ e) (A : Part M view) :
    Part (M.recell e ez (cells' := cells')) view' where
  sat p w' := A.sat p (ew w')
  error := A.error
  sound := A.sound.recell e ez hv hw
  charges := A.charges
  bounds := A.bounds

/-- **How cells commit the honest prover on renamed cells**: the same pad values at the renamed
pad cells, the reads at the old witness. -/
def Commits.recell (hv : RecellView e ez view view') {ew : Wit' → Wit}
    (hw : ∀ w', cells (ew w') = cells' w' ∘ e) {In : Type} {dom : Pub → In → Prop} {S : M.Sim}
    {H : M.Honest view In dom S} {Pd : Type} {pad : Pd → ι} (C : Part.Commits H pad) :
    Part.Commits (H.recell e ez hv hw) (e ∘ pad) where
  padValue := C.padValue
  reads p z w' := C.reads p z (ew w')
  commits p z π w' hr hp := C.commits p z π (ew w') hr (by rw [hw]; exact hp)

end Part

namespace CommitProve

variable {Lin Q : Type} [Fintype Lin] [Fintype Q] {products : Ligero.Routing.ProductLayout ι Q}
  {Ctx : Type} {rows : Ctx → Lin → AffineForm F ι}

/-- **A commit-and-prove system on renamed cells**: the same oracle messages, commit rounds, proof
phase, verifier and queries; the extracted cells renamed. -/
def recell (CP : CommitProve F ι products Ctx rows) :
    CommitProve F ι' (products.recell e) Ctx (fun c l => (rows c l).rename e) where
  Com := CP.Com
  nLeaves := CP.nLeaves
  Leaf := CP.Leaf
  leaf := CP.leaf
  leaf_injective := CP.leaf_injective
  ofLeaves := CP.ofLeaves
  leaf_ofLeaves := CP.leaf_ofLeaves
  leafDefault := CP.leafDefault
  nc := CP.nc
  commitRounds := CP.commitRounds
  extract O r := CP.extract O r ∘ e.symm
  n := CP.n
  spec := CP.spec
  V := CP.V
  queries := CP.queries
  reads := CP.reads

variable {CP : CommitProve F ι products Ctx rows} {εc : CP.commitRounds.ChallengeIdx → ℝ≥0}
  {ε : CP.spec.ChallengeIdx → ℝ≥0}

/-- **Soundness on renamed cells**, with the same events and errors. -/
def Sound.recell (S : CP.Sound εc ε) : (CP.recell e).Sound εc ε where
  commitEvent := S.commitEvent
  commitEvent_bound := S.commitEvent_bound
  proof := S.proof
  V_eq := S.V_eq
  claim_iff c := (S.claim_iff c).trans (or_congr Iff.rfl (by
    have h := (rowsHold_recell e (rows c.ctx) products (CP.extract c.com c.rounds ∘ e.symm)).symm
    have hx : (CP.extract c.com c.rounds ∘ e.symm) ∘ e = CP.extract c.com c.rounds :=
      funext fun i => by simp
    rw [hx] at h
    exact h))

/-- **A view of the system as one of the system on renamed cells**: the same leaves, rounds and
transcript. -/
def viewRecell (CP : CommitProve F ι products Ctx rows) (v : CP.View) : (CP.recell e).View :=
  ⟨v.leaves, v.rounds, v.transcript⟩

/-- **The simulator on renamed cells**: the same simulator, its view read as one of the renamed
system (`viewRecell`).

Running time: that of `S`. This running time is argued here, not proved in Lean. -/
def Sim.recell (S : CP.Sim) : (CP.recell e).Sim where
  SimCoins := S.SimCoins
  sim c chc ch r := viewRecell e CP (S.sim c chc ch r)

/-- **The honest prover on renamed cells**: the cells `x'` committed as `x' ∘ e`, the same
coins, rounds and proof; admissible where `x' ∘ e` is. -/
def Honest.recell {S : CP.Sim} (H : CP.Honest S) : (CP.recell e).Honest (S.recell e) where
  Coins := H.Coins
  commit x' := H.commit (x' ∘ e)
  commitRounds x' := H.commitRounds (x' ∘ e)
  prove c x' := H.prove c (x' ∘ e)
  Admissible x' := H.Admissible (x' ∘ e)
  complete c x' hx := H.complete c (x' ∘ e)
    ⟨hx.admissible, (rowsHold_recell e (rows c) products x').mp hx.rowsHold⟩
  hides c x' hx chc ch := (H.hides c (x' ∘ e)
    ⟨hx.admissible, (rowsHold_recell e (rows c) products x').mp hx.rowsHold⟩ chc ch).comp
      (viewRecell e CP)

end CommitProve

end GordieHowe.FieldProof
