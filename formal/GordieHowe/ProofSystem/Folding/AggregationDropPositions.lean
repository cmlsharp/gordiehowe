-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationPositions

@[expose] public section

/-!
# Openings after moving a commitment to the common header

Every retained prover round has the same tree and leaf numbering. An
opening of the original protocol at any other round has a unique inverse
in the shortened transcript. Its leaf value survives message restoration.
-/

namespace GordieHowe.Folding.AggregationDropPositions

open IOP SPBCS ProtocolSpec AggregationShape AggregationPositions

variable {n : ℕ} {P : ProtocolSpec n} (sh : Shapes P) (s : Fin n)

def kept : Shapes (P.dropMsg s) := fun i => sh (dropMsgIdx i)

def lift (p : Pos (kept sh s)) : Pos sh := ⟨dropMsgIdx p.msg,p.tree,p.leaf⟩

def removeIdx (i : P.MessageIdx) (h : i.1 ≠ s) : (P.dropMsg s).MessageIdx :=
  ⟨dropDown s i.1 h, by change P.dir _ = _; rw [dropUp_dropDown]; exact i.2⟩

theorem recovered (i : P.MessageIdx) (h : i.1 ≠ s) : dropMsgIdx (removeIdx s i h) = i :=
  Subtype.ext (dropUp_dropDown s i.1 h)

def remove (p : Pos sh) (h : p.msg.1 ≠ s) : Pos (kept sh s) :=
  let a := move (congrArg (fun j => trees (sh j)) (recovered s p.msg h)).symm
    (⟨p.tree,p.leaf⟩ : Address (trees (sh p.msg)))
  ⟨removeIdx s p.msg h,a.tree,a.leaf⟩

theorem lift_remove (p : Pos sh) (h : p.msg.1 ≠ s) : lift sh s (remove sh s p h) = p := by
  apply key_injective sh
  apply Prod.ext
  · exact congrArg (fun i : P.MessageIdx => i.1.val) (recovered s p.msg h)
  · exact move_values (congrArg (fun j => trees (sh j)) (recovered s p.msg h)).symm _

variable (root root' : P.Type s) (t u : (P.dropMsg s).Transcript (Fin.last _))

theorem leaf_lift (p : Pos (kept sh s)) :
    leafAt sh (dropFull root t) (dropFull root' u) (lift sh s p) ↔ leafAt (kept sh s) t u p := by
  change sameLeaf _ _ (dropFull root t (dropUp s p.msg.1)) (dropFull root' u (dropUp s p.msg.1)) ↔ _
  rw [dropFull_apply_dropUp,dropFull_apply_dropUp]
  rfl

theorem leaf_remove (p : Pos sh) (h : p.msg.1 ≠ s) :
    leafAt sh (dropFull root t) (dropFull root' u) p ↔ leafAt (kept sh s) t u (remove sh s p h) := by
  simpa only [lift_remove] using leaf_lift sh s root root' t u (remove sh s p h)

theorem plain_kept (i : (P.dropMsg s).MessageIdx) :
    plainAt sh (dropFull root t) (dropFull root' u) (dropMsgIdx i) ↔ plainAt (kept sh s) t u i := by
  change samePlain _ (dropFull root t (dropUp s i.1)) (dropFull root' u (dropUp s i.1)) ↔ _
  rw [dropFull_apply_dropUp,dropFull_apply_dropUp]
  rfl

end GordieHowe.Folding.AggregationDropPositions
