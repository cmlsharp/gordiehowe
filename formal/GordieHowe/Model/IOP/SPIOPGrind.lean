-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.SPIOP
public import GordieHowe.Model.IOP.CausalGrindError
public import GordieHowe.Model.IOP.GrindSearch

@[expose] public section

/-!
# Composite IOPs with oracles, with grinding

A composite IOP with oracles (`GordieHowe.IOP.SPIOP`) with grinding at roles `r`
(`GordieHowe.IOP.SPIOP.withGrinding`): the components with grinding (`withGrindingP`), each prover
message's nonce or word added to its non-oracle part, read in full, its trees unchanged
(`GordieHowe.SPBCS.CompIOP.withGrinding`); the verifier with grinding (`withGrindingV`); the query
positions those of the challenges without grinding. Query locality holds because every gate reads
a challenge or a non-oracle part, and the verifier without grinding reads the transcript without
grinding, whose view is a function of the view with grinding.
-/

namespace GordieHowe

open IOP IOP.ProtocolSpec IOP.SPTerm SPBCS

namespace IOP.GrindRound

/-- **A round's types with grinding are equivalent** when its types without are. -/
def widenCongr : (g : GrindRound) → {X Y : Type} → (X ≃ Y) → (g.widen X ≃ g.widen Y)
  | .off, _, _, e => e
  | .nonce _, _, _, e => e.prodCongr (Equiv.refl _)
  | .check _, _, _, e => (Equiv.refl _).prodCongr e

/-- **A message's parts with grinding**: the nonce or word joins the non-oracle part, the leaves
unchanged. -/
def widenParts : (g : GrindRound) → {NO : Type} → {nT : ℕ} → {nL : Fin nT → ℕ} →
    {L : Fin nT → Type} → (g.widen (MessageParts NO nT nL L) ≃ MessageParts (g.widen NO) nT nL L)
  | .off, _, _, _, _ => Equiv.refl _
  | .nonce _, _, _, _, _ =>
    { toFun := fun m => ⟨(m.1.nonOracle, m.2), m.1.leaves⟩
      invFun := fun m => (⟨m.nonOracle.1, m.leaves⟩, m.nonOracle.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | .check _, _, _, _, _ =>
    { toFun := fun m => ⟨(m.1, m.2.nonOracle), m.2.leaves⟩
      invFun := fun m => (m.nonOracle.1, ⟨m.nonOracle.2, m.leaves⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {X NO : Type} {nT : ℕ} {nL : Fin nT → ℕ} {L : Fin nT → Type}
  (e : X ≃ MessageParts NO nT nL L)

/-- **The non-oracle part with grinding, without grinding**, is the non-oracle part of the message
without grinding. -/
theorem drop_nonOracle_widenParts :
    ∀ (g : GrindRound) (m : g.widen X),
      g.drop (g.widenParts (g.widenCongr e m)).nonOracle = (e (g.drop m)).nonOracle
  | .off, _ => rfl
  | .nonce _, _ => rfl
  | .check _, _ => rfl

/-- **The leaves with grinding** are the leaves of the message without grinding. -/
theorem leaves_widenParts :
    ∀ (g : GrindRound) (m : g.widen X),
      (g.widenParts (g.widenCongr e m)).leaves = (e (g.drop m)).leaves
  | .off, _ => rfl
  | .nonce _, _ => rfl
  | .check _, _ => rfl

/-- **The gate reads only the non-oracle part with grinding.** -/
theorem passes_iff_of_nonOracle :
    ∀ (g : GrindRound) {m m' : g.widen X},
      (g.widenParts (g.widenCongr e m)).nonOracle = (g.widenParts (g.widenCongr e m')).nonOracle →
        (g.Passes m ↔ g.Passes m')
  | .off, _, _, _ => Iff.rfl
  | .nonce _, _, _, _ => Iff.rfl
  | .check c, _, _, h => by
    have h1 := congrArg Prod.fst h
    exact Iff.of_eq (congrArg c.pass h1)

/-- **A message read back from its parts with grinding takes its nonce from the non-oracle part
alone**: two messages with the same non-oracle part carry the same nonce, whatever their
leaves. -/
theorem sameNonce_widenParts_symm :
    ∀ (g : GrindRound) (no : g.widen NO) (lv lv' : (t : Fin nT) → Fin (nL t) → L t),
      g.SameNonce ((g.widenCongr e).symm (g.widenParts.symm ⟨no, lv⟩))
        ((g.widenCongr e).symm (g.widenParts.symm ⟨no, lv'⟩))
  | .off, _, _, _ => trivial
  | .nonce _, _, _, _ => rfl
  | .check _, _, _, _ => trivial

end IOP.GrindRound

/-- **A component with grinding at roles `r`** (module docstring): each prover message's nonce or
word in its non-oracle part, its trees unchanged. -/
def SPBCS.CompIOP.withGrinding {m : ℕ} {P : ProtocolSpec m} (c : CompIOP P)
    (r : Fin m → GrindRound) : CompIOP (P.withGrinding r) where
  NonOracle i := (r i.1).widen (c.NonOracle i)
  nTrees := c.nTrees
  nLeaves := c.nLeaves
  Leaf := c.Leaf
  leafDefault := c.leafDefault
  parts i := ((r i.1).widenCongr (c.parts i)).trans (r i.1).widenParts

/-- **The non-oracle part with grinding, without grinding**, is the non-oracle part of the message
without grinding (`GrindRound.drop_nonOracle_widenParts`). -/
theorem SPBCS.CompIOP.drop_nonOracle_withGrinding {m : ℕ} {P : ProtocolSpec m} (c : CompIOP P)
    (r : Fin m → GrindRound) (i : P.MessageIdx) (msg : (r i.1).widen (P.Type i.1)) :
    (r i.1).drop (((c.withGrinding r).parts i msg).nonOracle) =
      (c.parts i ((r i.1).drop msg)).nonOracle :=
  GrindRound.drop_nonOracle_widenParts (c.parts i) (r i.1) msg

/-- **The leaves with grinding** are the leaves of the message without grinding
(`GrindRound.leaves_widenParts`). -/
theorem SPBCS.CompIOP.leaves_withGrinding {m : ℕ} {P : ProtocolSpec m} (c : CompIOP P)
    (r : Fin m → GrindRound) (i : P.MessageIdx) (msg : (r i.1).widen (P.Type i.1)) :
    ((c.withGrinding r).parts i msg).leaves = (c.parts i ((r i.1).drop msg)).leaves :=
  GrindRound.leaves_widenParts (c.parts i) (r i.1) msg

/-- **A message of a component with grinding read back from its parts takes its nonce from the
non-oracle part alone** (`GrindRound.sameNonce_widenParts_symm`). -/
theorem SPBCS.CompIOP.sameNonce_withGrinding {m : ℕ} {P : ProtocolSpec m} (c : CompIOP P)
    (r : Fin m → GrindRound) (i : P.MessageIdx) (no : (c.withGrinding r).NonOracle i)
    (lv lv' : (t : Fin ((c.withGrinding r).nTrees i)) → Fin ((c.withGrinding r).nLeaves i t) →
      (c.withGrinding r).Leaf i t) :
    (r i.1).SameNonce (((c.withGrinding r).parts i).symm ⟨no, lv⟩)
      (((c.withGrinding r).parts i).symm ⟨no, lv'⟩) :=
  GrindRound.sameNonce_widenParts_symm (c.parts i) (r i.1) no lv lv'

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)} {t : SPTerm ι}

/-- **The challenges of a composite transcript without grinding** are its challenges without
grinding. -/
theorem FullTr.challenges_dropGrinding {r : GrindRoles n} (f : FullTr (withGrindingP P r) t) :
    f.dropGrinding.challenges = f.challenges.dropGrinding :=
  rfl

namespace IOP.SPIOP

variable {Stmt : Type}

/-- **A composite IOP with oracles with grinding at roles `r`** (module docstring). -/
def withGrinding (I : SPIOP P t Stmt) (r : GrindRoles n) : SPIOP (withGrindingP P r) t Stmt where
  comp j := (I.comp j).withGrinding (r j)
  V := withGrindingV I.V r
  pos ch := I.pos ch.dropGrinding
  pos_nodup ch := I.pos_nodup _
  reads x f f' hc hn hl := by
    have hch : f.challenges = f'.challenges := funext hc
    have hpass : f.GrindPasses ↔ f'.GrindPasses := by
      refine forall_congr' fun p => forall_congr' fun i => imp_congr_right fun hd => ?_
      exact Iff.of_eq (congrArg _ (congrFun hch ⟨p, ⟨Fin.castLE (by omega) i, hd⟩⟩))
    have hV : I.V x f.dropGrinding = I.V x f'.dropGrinding := by
      refine I.reads x _ _ (fun c => ?_) (fun p i => ?_) fun q hq => ?_
      · rw [FullTr.challenges_dropGrinding, FullTr.challenges_dropGrinding, hch]
      · exact (CompIOP.drop_nonOracle_withGrinding _ (r p.label) i (f p i.1)).symm.trans
          ((congrArg (r p.label i.1).drop (hn p i)).trans
            (CompIOP.drop_nonOracle_withGrinding _ (r p.label) i (f' p i.1)))
      · have h := hl q hq
        exact (congrFun (congrFun (CompIOP.leaves_withGrinding _ (r q.leaf.label) q.pos.msg
          (f q.leaf q.pos.msg.1)) q.pos.tree) q.pos.leaf).symm.trans (h.trans (congrFun (congrFun
            (CompIOP.leaves_withGrinding _ (r q.leaf.label) q.pos.msg (f' q.leaf q.pos.msg.1))
              q.pos.tree) q.pos.leaf))
    change (decide f.GrindPasses && I.V x f.dropGrinding) =
      (decide f'.GrindPasses && I.V x f'.dropGrinding)
    rw [decide_eq_decide.mpr hpass, hV]

/-- **A message of the composite with grinding read back from its parts takes its nonce from the
non-oracle part alone** (`CompIOP.sameNonce_withGrinding`). -/
theorem sameNonce_withGrinding (I : SPIOP P t Stmt) (r : GrindRoles n) (j : ι)
    (i : (withGrindingP P r j).MessageIdx) (no : ((I.withGrinding r).comp j).NonOracle i)
    (lv lv' : (τ : Fin (((I.withGrinding r).comp j).nTrees i)) →
      Fin (((I.withGrinding r).comp j).nLeaves i τ) → ((I.withGrinding r).comp j).Leaf i τ) :
    (r j i.1).SameNonce ((((I.withGrinding r).comp j).parts i).symm ⟨no, lv⟩)
      ((((I.withGrinding r).comp j).parts i).symm ⟨no, lv'⟩) :=
  (I.comp j).sameNonce_withGrinding (r j) ⟨i.1, i.2⟩ no lv lv'

/-- **Without grinding the composite IOP is unchanged** (`withGrindingV_off`). -/
theorem withGrinding_off (I : SPIOP P t Stmt) : I.withGrinding (fun _ _ => .off) = I := by
  unfold withGrinding
  congr 1
  exact withGrindingV_off I.V

/-- **The composite with grinding queries the entries the composite queries at the challenges
without grinding.** -/
theorem queries_withGrinding (I : SPIOP P t Stmt) (r : GrindRoles n) (p : t.Leaf)
    (i : (withGrindingP P r p.label).MessageIdx) (ch : Chs (withGrindingP P r) t) :
    ((I.withGrinding r).views.msg p i).queries ch =
      (I.views.msg p ⟨i.1, i.2⟩).queries ch.dropGrinding := by
  rfl

end IOP.SPIOP

end GordieHowe
