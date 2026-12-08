-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.BatchAt

@[expose] public section

/-!
# Lane-major conjunction of affine batches

An `AffineBatch` uses one relation and one skip domain.  This construction puts `L` copies of
its instances in lane-major order, retaining each lane's public affine offsets.  Its cells have
coordinates `Fin L × V`, so each original form reads only its own lane.  The joint batch uses
`n + b` row rounds when `L ≤ 2 ^ b`.  The regular skip map fills the suffix after the `L * N`
live instances with zero operands; these entries vanish because a monomial relation has zero
constant term.  No constraint is imposed by those entries.  The constructor requires `L > 0`.
-/

namespace GordieHowe.BatchedZerocheck

open GordieHowe
open GordieHowe.RealizedProgram (BatchTerminal)

namespace AffineBatch

variable {K Pub V : Type} [Field K] (B : AffineBatch K Pub V)

/-- Dense lane-major combination of `L` copies of one affine batch.  Public inputs and
assignments are separate in every lane; the relation, degree, operands, width and skip domain
are shared.  `finProdFinEquiv` enumerates `(lane, instance)` as `lane * N + instance`.
An empty batch is excluded. -/
def laneBatch (L b : ℕ) (hL : L ≤ 2 ^ b) (_hpositive : 0 < L) :
    AffineBatch K (Fin L → Pub) (Fin L × V) where
  k := B.k
  D := B.D
  N := L * B.N
  w := B.w
  n := B.n + b
  rel := B.rel
  form p t j :=
    let q := (finProdFinEquiv (m := L) (n := B.N)).symm t
    (B.form (p q.1) q.2 j).rename (q.1, ·)
  dom := B.dom
  fits := by
    calc
      L * B.N ≤ 2 ^ b * (2 ^ B.n * B.w) := Nat.mul_le_mul hL B.fits
      _ = 2 ^ (B.n + b) * B.w := by rw [pow_add]; ring
  width_ne := B.width_ne
  degree_ne := B.degree_ne

/-- At a live joint instance the form evaluates on exactly that lane's cells, including its
affine constant. -/
theorem laneBatch_form_eval (L b : ℕ) (hL : L ≤ 2 ^ b) (hpositive : 0 < L) (p : Fin L → Pub)
    (z : Fin L × V → K) (lane : Fin L) (t : Fin B.N) (j : Fin B.k) :
    ((B.laneBatch L b hL hpositive).form p (finProdFinEquiv (lane, t)) j).eval z =
      (B.form (p lane) t j).eval (fun v => z (lane, v)) := by
  simp [laneBatch, AffineForm.eval_rename, Function.comp_def]

/-- The joint GH batch holds exactly when every original lane batch holds.  Inactive cells
after `L * N` are handled by `AffineBatch.map_holds_iff` on the joint batch. -/
theorem laneBatch_holds_iff (L b : ℕ) (hL : L ≤ 2 ^ b) (hpositive : 0 < L) (p : Fin L → Pub)
    (z : Fin L × V → K) :
    (B.laneBatch L b hL hpositive).Holds p z ↔
      ∀ lane : Fin L, B.Holds (p lane) (fun v => z (lane, v)) := by
  constructor
  · intro h lane t
    have ht := h (finProdFinEquiv (lane, t))
    change B.rel.eval (fun j =>
      ((B.laneBatch L b hL hpositive).form p (finProdFinEquiv (lane, t)) j).eval z) = 0 at ht
    simpa only [B.laneBatch_form_eval] using ht
  · intro h t
    obtain ⟨⟨lane, i⟩, rfl⟩ :=
      (finProdFinEquiv (m := L) (n := B.N)).surjective t
    change B.rel.eval (fun j =>
      ((B.laneBatch L b hL hpositive).form p (finProdFinEquiv (lane, i)) j).eval z) = 0
    simp_rw [B.laneBatch_form_eval]
    exact h lane i

/-- The masked GH stage on the joint affine map proves the conjunction, including the zero
suffix prescribed by the native affine operand map. -/
theorem laneBatch_map_holds_iff (L b : ℕ) (hL : L ≤ 2 ^ b) (hpositive : 0 < L) (p : Fin L → Pub)
    (z : Fin L × V → K) :
    Sumcheck.FieldSkip.Holds (B.laneBatch L b hL hpositive).rel.toRelation
      ((B.laneBatch L b hL hpositive).map.ops p z) ↔
        ∀ lane : Fin L, B.Holds (p lane) (fun v => z (lane, v)) := by
  rw [(B.laneBatch L b hL hpositive).map_holds_iff, B.laneBatch_holds_iff]

section Terminals

variable [Fintype K] [DecidableEq K] {ι : Type} [Fintype ι]

/-- The actual part at either supported terminal proves every lane's batch relation.  At the
product terminal its `sat` also requires the original GH product pad equations; at the linear
terminal `sat` is the batch relation itself. -/
theorem laneBatch_partAt_holds (L b : ℕ) (hL : L ≤ 2 ^ b) (hpositive : 0 < L)
    (terminal : BatchTerminal) (hterminal : terminal.Fits B.D)
    (pad : PadIdxAt terminal B.D B.w (B.n + b) B.k B.Cell → ι)
    (Lv : Level K ι (Fin L × V)) (p : Fin L → Pub) (x : ι → K)
    (h : ((B.laneBatch L b hL hpositive).partAt terminal hterminal pad Lv).sat p x) :
    ∀ lane : Fin L, B.Holds (p lane) (fun v => Lv.view x (lane, v)) :=
  (B.laneBatch_holds_iff L b hL hpositive p (Lv.view x)).mp
    ((B.laneBatch L b hL hpositive).partAt_holds terminal hterminal pad Lv h)

/-- Soundness of the actual GH V1 product or V2 eligible linear terminal, projected to the
lane-wise relation.  The retained `partAt.sat` records the product pad equations in V1.  The
error function is exactly the existing terminal's error, with `n + b` rounds. -/
noncomputable def laneBatch_soundAt (L b : ℕ) (hL : L ≤ 2 ^ b) (hpositive : 0 < L)
    (terminal : BatchTerminal) (hterminal : terminal.Fits B.D)
    (pad : PadIdxAt terminal B.D B.w (B.n + b) B.k B.Cell → ι)
    (Lv : Level K ι (Fin L × V)) :
    ((B.laneBatch L b hL hpositive).ipAt (Fin L → Pub) terminal hterminal pad Lv).Sound Lv.view
      (fun p x => (∀ lane : Fin L, B.Holds (p lane) (fun v => Lv.view x (lane, v))) ∧
        ((B.laneBatch L b hL hpositive).partAt terminal hterminal pad Lv).sat p x)
      ((B.laneBatch L b hL hpositive).partAt terminal hterminal pad Lv).error :=
  ((B.laneBatch L b hL hpositive).partAt terminal hterminal pad Lv).sound.congr
    (fun p x => ⟨fun h => ⟨B.laneBatch_partAt_holds L b hL hpositive terminal hterminal pad Lv p x h,
      h⟩, And.right⟩)

end Terminals

end AffineBatch

end GordieHowe.BatchedZerocheck
