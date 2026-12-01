-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.PartCharges
public import GordieHoweNative.ProofSystem.GKR.SingleHand.Charges
public import GordieHowe.ProofSystem.GKR.SingleHand.Spec

@[expose] public section

/-!
# The round charges of the single-hand GKR

The errors of the single-hand protocol (`GKR.SingleHand.error`), in transcript order: per layer of
input dimension `b`, its weights point's error, `2 / |F|` at each of the `b` rounds and `2 / |Ch|`
at the terminal challenge (`layerCharges`); `1 / |F|` at the first weights point, `2 / |F|` at the
later ones, `1 / |F|` at the last `alpha` (`tailCharges`, `charges`). They are within the diagonal
charges of that list (`bounds_error`). As fractions on a field of `q` elements with `qc` terminal
challenges (`fracs`), with values the charges (`map_fracs`). The protocol has `2 b + 4` moves per
layer and one for the last `alpha` (`rounds`, `length_eq_rounds`). The charges, fractions and
moves are functions of the layers' input dimensions (`dims`; `charges_eq`, `fracs_eq`,
`length_eq_roundsOfDims`).
-/

namespace GordieHowe.GKR.SingleHand

open IOP IOP.ProtocolSpec IOP.PartCharges
open scoped NNReal

variable (F : Type) [Field F] [DecidableEq F] [Fintype F] (Ch : Type) [Fintype Ch]

/-- **The charges of one layer** of input dimension `b` with weights point error `w`: `w`, `b`
copies of `2 / |F|`, and `2 / |Ch|`. -/
noncomputable def layerCharges (w : ℝ≥0) (b : ℕ) : List ℝ≥0 :=
  w :: (List.replicate b (2 / Fintype.card F : ℝ≥0) ++ [(2 / Fintype.card Ch : ℝ≥0)])

/-- **The charges of the later layers and the last `alpha`**: each layer's at weights point error
`2 / |F|`, then `1 / |F|`. -/
noncomputable def tailCharges : {d : ℕ} → GKR.Circuit F d → List ℝ≥0
  | _, .input _ => [1 / Fintype.card F]
  | _, .layer (inDim := b) _ tail => layerCharges F Ch (2 / Fintype.card F) b ++ tailCharges tail

/-- **The charges of the single-hand protocol** of `S`: the first layer's at weights point error
`1 / |F|`, then the later layers' and the last `alpha`'s. -/
noncomputable def charges {d : ℕ} (S : LayeredCircuit F d) : PartCharges ℝ≥0 :=
  diag (layerCharges F Ch (1 / Fintype.card F) S.inDim ++ tailCharges F Ch S.tail)

omit [Field F] [DecidableEq F] in
/-- **The errors of one layer are within its charges.** -/
theorem bounds_layerError {Wt : Type} (w : ℝ≥0) (b : ℕ) :
    (diag (layerCharges F Ch w b)).Bounds (layerError (F := F) (Ch := Ch) (Wt := Wt) w b) :=
  (bounds_verifier Wt w).append
    ((bounds_const (roundIndex F b) (2 / Fintype.card F)).append
      ((bounds_none (fun _ : (one .P_to_V F).ChallengeIdx => (0 : ℝ≥0))).append
        ((bounds_verifier Ch (2 / Fintype.card Ch)).append
          (bounds_none (fun _ : (one .P_to_V (F × F)).ChallengeIdx => (0 : ℝ≥0))))))

/-- **The errors of the later layers and the last `alpha` are within their charges.** -/
theorem bounds_tailError : {d : ℕ} → (C : GKR.Circuit F d) →
    (diag (tailCharges F Ch C)).Bounds (tailError (F := F) (Ch := Ch) C)
  | _, .input _ => bounds_verifier F (1 / Fintype.card F)
  | _, .layer (inDim := b) _ tail =>
    (bounds_layerError F Ch (2 / Fintype.card F) b).append (bounds_tailError tail)

/-- **The errors of the single-hand protocol are within its charges.** -/
theorem bounds_error {Out : Type} {d : ℕ} (S : LayeredCircuit F d) :
    (charges F Ch S).Bounds (error (F := F) (Ch := Ch) (Out := Out) S) :=
  (bounds_layerError F Ch (1 / Fintype.card F) S.inDim).append (bounds_tailError F Ch S.tail)

/-! ### The fractions and the moves -/

variable {F} in
/-- **The fractions of the later layers and the last `alpha`.** -/
def tailFracs (q qc : ℕ) : {d : ℕ} → GKR.Circuit F d → List Frac
  | _, .input _ => [⟨1, q⟩]
  | _, .layer (inDim := b) _ tail => layerFracs q qc ⟨2, q⟩ b ++ tailFracs q qc tail

variable {F} in
/-- **The fractions of the single-hand protocol** of `S`. -/
def fracs (q qc : ℕ) {d : ℕ} (S : LayeredCircuit F d) : PartCharges Frac :=
  diag (layerFracs q qc ⟨1, q⟩ S.inDim ++ tailFracs q qc S.tail)

omit [Field F] [DecidableEq F] in
/-- **One layer's fractions have its charges as values.** -/
theorem map_layerFracs (w : Frac) (b : ℕ) :
    (layerFracs (Fintype.card F) (Fintype.card Ch) w b).map Frac.val =
      layerCharges F Ch (Frac.val w) b := by
  simp only [layerFracs, layerCharges, List.map_cons, List.map_append, List.map_replicate,
    List.map_nil, Frac.val, Nat.cast_ofNat]

omit [Field F] [DecidableEq F] in
/-- **The later layers' and the last `alpha`'s fractions have their charges as values.** -/
theorem map_tailFracs : {d : ℕ} → (C : GKR.Circuit F d) →
    (tailFracs (Fintype.card F) (Fintype.card Ch) C).map Frac.val = tailCharges F Ch C
  | _, .input _ => by simp only [tailFracs, tailCharges, List.map_cons, List.map_nil, Frac.val,
    Nat.cast_one]
  | _, .layer (inDim := b) _ tail => by
    rw [tailFracs, tailCharges, List.map_append, map_layerFracs, map_tailFracs tail]
    simp only [Frac.val, Nat.cast_ofNat]

omit [DecidableEq F] in
/-- **The fractions have the charges as values.** -/
theorem map_fracs {q qc : ℕ} (hq : Fintype.card F = q) (hqc : Fintype.card Ch = qc) {d : ℕ}
    (S : LayeredCircuit F d) : (fracs q qc S).map Frac.val = charges F Ch S := by
  subst hq hqc
  rw [fracs, charges, map_diag, List.map_append, map_layerFracs, map_tailFracs]
  simp only [Frac.val, Nat.cast_one]

variable {F} in
/-- **The moves of the later layers and the last `alpha`**: `2 b + 4` per layer and one. -/
def tailRounds : {d : ℕ} → GKR.Circuit F d → ℕ
  | _, .input _ => 1
  | _, .layer (inDim := b) _ tail => (2 * b + 4) + tailRounds tail

variable {F} in
/-- **The moves of the single-hand protocol** of `S`. -/
def rounds {d : ℕ} (S : LayeredCircuit F d) : ℕ := (2 * S.inDim + 4) + tailRounds S.tail

omit [Field F] [DecidableEq F] [Fintype F] in
/-- The later layers and the last `alpha` have `tailRounds` moves. -/
theorem tailLength_eq_tailRounds : {d : ℕ} → (C : GKR.Circuit F d) → tailLength F C = tailRounds C
  | _, .input _ => rfl
  | _, .layer (inDim := b) _ tail => by
    rw [tailLength, tailRounds, layerLength_eq, tailLength_eq_tailRounds tail]

omit [DecidableEq F] [Fintype F] in
/-- The single-hand protocol of `S` has `rounds S` moves. -/
theorem length_eq_rounds {d : ℕ} (S : LayeredCircuit F d) : length F S = rounds S := by
  rw [length, rounds, layerLength_eq, tailLength_eq_tailRounds]

/-! ### The charges at the layers' dimensions -/

variable {F} in
/-- **The input dimensions of the later layers**, from the output down. -/
def tailDims : {d : ℕ} → GKR.Circuit F d → List ℕ
  | _, .input _ => []
  | _, .layer (inDim := b) _ tail => b :: tailDims tail

variable {F} in
/-- **The input dimensions of the layers of `S`**, from the output down: the first layer's, then
the later layers'. -/
def dims {d : ℕ} (S : LayeredCircuit F d) : List ℕ := S.inDim :: tailDims S.tail

/-- **The charges of the later layers and the last `alpha` at the input dimensions `bs`**: each
layer's at weights point error `2 / |F|`, then `1 / |F|`. -/
noncomputable def tailChargesOfDims : List ℕ → List ℝ≥0
  | [] => [1 / Fintype.card F]
  | b :: bs => layerCharges F Ch (2 / Fintype.card F) b ++ tailChargesOfDims bs

/-- **The charge list of the single-hand protocol at the layers' input dimensions `bs`**, from the
output down: the first layer's at weights point error `1 / |F|`, then the later layers' and the
last `alpha`'s. The empty list, which is the dimensions of no circuit (`dims`), has no charges. -/
noncomputable def chargeListOfDims : List ℕ → List ℝ≥0
  | [] => []
  | b :: bs => layerCharges F Ch (1 / Fintype.card F) b ++ tailChargesOfDims F Ch bs

/-- **The charges of the single-hand protocol at the layers' input dimensions `bs`**: the diagonal
charges of `chargeListOfDims`. -/
noncomputable def chargesOfDims (bs : List ℕ) : PartCharges ℝ≥0 := diag (chargeListOfDims F Ch bs)

omit [Field F] [DecidableEq F] in
/-- The later layers' charges are those at their input dimensions. -/
theorem tailCharges_eq : {d : ℕ} → (C : GKR.Circuit F d) →
    tailCharges F Ch C = tailChargesOfDims F Ch (tailDims C)
  | _, .input _ => rfl
  | _, .layer (inDim := b) _ tail => by
    rw [tailCharges, tailDims, tailChargesOfDims, tailCharges_eq tail]

omit [DecidableEq F] in
/-- **A circuit's charges are the charges at its layers' input dimensions.** -/
theorem charges_eq {d : ℕ} (S : LayeredCircuit F d) :
    charges F Ch S = chargesOfDims F Ch (dims S) := by
  rw [charges, dims, chargesOfDims, chargeListOfDims, tailCharges_eq]

omit [Field F] [DecidableEq F] [Fintype F] in
/-- The later layers' fractions are those at their input dimensions. -/
theorem tailFracs_eq (q qc : ℕ) : {d : ℕ} → (C : GKR.Circuit F d) →
    tailFracs q qc C = tailFracsOfDims q qc (tailDims C)
  | _, .input _ => rfl
  | _, .layer (inDim := b) _ tail => by
    rw [tailFracs, tailDims, tailFracsOfDims, tailFracs_eq q qc tail]

omit [DecidableEq F] [Fintype F] in
/-- **A circuit's fractions are the fractions at its layers' input dimensions.** -/
theorem fracs_eq (q qc : ℕ) {d : ℕ} (S : LayeredCircuit F d) :
    fracs q qc S = fracsOfDims q qc (dims S) := by
  rw [fracs, dims, fracsOfDims, fracListOfDims, tailFracs_eq]

omit [Field F] [DecidableEq F] in
/-- The later layers' fractions at input dimensions have their charges as values. -/
theorem map_tailFracsOfDims : (bs : List ℕ) →
    (tailFracsOfDims (Fintype.card F) (Fintype.card Ch) bs).map Frac.val =
      tailChargesOfDims F Ch bs
  | [] => by simp only [tailFracsOfDims, tailChargesOfDims, List.map_cons, List.map_nil, Frac.val,
    Nat.cast_one]
  | b :: bs => by
    rw [tailFracsOfDims, tailChargesOfDims, List.map_append, map_layerFracs, map_tailFracsOfDims bs]
    simp only [Frac.val, Nat.cast_ofNat]

omit [Field F] [DecidableEq F] in
/-- **The fraction list at input dimensions has the charge list as values.** -/
theorem map_fracListOfDims {q qc : ℕ} (hq : Fintype.card F = q) (hqc : Fintype.card Ch = qc) :
    (bs : List ℕ) → (fracListOfDims q qc bs).map Frac.val = chargeListOfDims F Ch bs
  | [] => rfl
  | b :: bs => by
    subst hq hqc
    rw [fracListOfDims, chargeListOfDims, List.map_append, map_layerFracs, map_tailFracsOfDims]
    simp only [Frac.val, Nat.cast_one]

omit [Field F] [DecidableEq F] in
/-- **The fractions at input dimensions have the charges as values.** -/
theorem map_fracsOfDims {q qc : ℕ} (hq : Fintype.card F = q) (hqc : Fintype.card Ch = qc)
    (bs : List ℕ) : (fracsOfDims q qc bs).map Frac.val = chargesOfDims F Ch bs := by
  rw [fracsOfDims, chargesOfDims, map_diag, map_fracListOfDims F Ch hq hqc]

/-! ### The fractions at a shape bound -/

/-- **A layer's fractions at a smaller input dimension** are a sublist of those at a larger one. -/
theorem layerFracs_sublist (q qc : ℕ) (w : Frac) {b b' : ℕ} (h : b ≤ b') :
    (layerFracs q qc w b).Sublist (layerFracs q qc w b') :=
  (((List.replicate_sublist_replicate _).2 h).append_right _).cons_cons w

/-- **The last `alpha`'s fraction `1 / q` is among the later layers' fractions.** -/
theorem one_mem_tailFracsOfDims (q qc : ℕ) : (bs : List ℕ) → ⟨1, q⟩ ∈ tailFracsOfDims q qc bs
  | [] => List.mem_singleton_self _
  | _ :: bs => List.mem_append_right _ (one_mem_tailFracsOfDims q qc bs)

/-- **The later layers' fractions at most `L` input dimensions, each at most `w`**, are a sublist
of those at `L` input dimensions `w`. -/
theorem tailFracsOfDims_sublist (q qc : ℕ) {w : ℕ} : {bs : List ℕ} → {L : ℕ} → bs.length ≤ L →
    (∀ b ∈ bs, b ≤ w) →
    (tailFracsOfDims q qc bs).Sublist (tailFracsOfDims q qc (List.replicate L w))
  | [], _, _, _ => List.singleton_sublist.2 (one_mem_tailFracsOfDims q qc _)
  | _ :: _, 0, hl, _ => absurd hl (by simp)
  | b :: bs, L + 1, hl, hw => by
    rw [List.replicate_succ, tailFracsOfDims, tailFracsOfDims]
    exact (layerFracs_sublist q qc _ (hw b List.mem_cons_self)).append
      (tailFracsOfDims_sublist q qc (Nat.le_of_succ_le_succ hl)
        fun b' h => hw b' (List.mem_cons_of_mem _ h))

/-- **The fraction list at most `L` input dimensions, each at most `w`**, is a sublist of that
at `L` input dimensions `w`. -/
theorem fracListOfDims_sublist (q qc : ℕ) {w : ℕ} : {bs : List ℕ} → {L : ℕ} → bs.length ≤ L →
    (∀ b ∈ bs, b ≤ w) →
    (fracListOfDims q qc bs).Sublist (fracListOfDims q qc (List.replicate L w))
  | [], _, _, _ => List.nil_sublist _
  | _ :: _, 0, hl, _ => absurd hl (by simp)
  | b :: bs, L + 1, hl, hw => by
    rw [List.replicate_succ, fracListOfDims, fracListOfDims]
    exact (layerFracs_sublist q qc _ (hw b List.mem_cons_self)).append
      (tailFracsOfDims_sublist q qc (Nat.le_of_succ_le_succ hl)
        fun b' h => hw b' (List.mem_cons_of_mem _ h))

/-- **The fractions at most `L` input dimensions, each at most `w`, are within those at the shape
bound `(w, L)`** (`fracsOfShape`). -/
theorem fracsOfDims_sublist_fracsOfShape (q qc : ℕ) {bs : List ℕ} {w L : ℕ} (hl : bs.length ≤ L)
    (hw : ∀ b ∈ bs, b ≤ w) : (fracsOfDims q qc bs).Sublist (fracsOfShape q qc w L) :=
  PartCharges.Sublist.diag (fracListOfDims_sublist q qc hl hw)

variable {F} in
omit [Field F] [DecidableEq F] [Fintype F] in
/-- **A circuit has as many later input dimensions as layers.** -/
theorem length_tailDims : {d : ℕ} → (C : GKR.Circuit F d) → (tailDims C).length = C.depth
  | _, .input _ => rfl
  | _, .layer _ tail => by
    simp only [tailDims, List.length_cons, length_tailDims tail, Circuit.depth]

variable {F} in
omit [Field F] [DecidableEq F] [Fintype F] in
/-- **The later input dimensions of a circuit of widths at most `w`** are at most `w`. -/
theorem le_of_mem_tailDims {w : ℕ} : {d : ℕ} → (C : GKR.Circuit F d) →
    CircuitBudget.WidthsAtMost C w → ∀ b ∈ tailDims C, b ≤ w
  | _, .input _, _ => fun b hb => by simp [tailDims] at hb
  | _, .layer _ tail, h => by
    simp only [CircuitBudget.WidthsAtMost] at h
    intro b hb
    rw [tailDims, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact h.1
    · exact le_of_mem_tailDims tail h.2 b hb

variable {F} in
omit [DecidableEq F] [Fintype F] in
/-- **A circuit of shape at most `(w, L)` has its fractions within those at the shape bound**
(`fracsOfShape`): at most `L` layers, each of input dimension at most `w`. -/
theorem fracsOfDims_dims_sublist {d w L : ℕ} {S : LayeredCircuit F d} (h : S.ShapeAtMost w L)
    (q qc : ℕ) : (fracsOfDims q qc (dims S)).Sublist (fracsOfShape q qc w L) := by
  have hw := h.widths
  have hd := h.depth_le
  simp only [LayeredCircuit.circuit, CircuitBudget.WidthsAtMost] at hw
  simp only [LayeredCircuit.circuit, Circuit.depth] at hd
  refine fracsOfDims_sublist_fracsOfShape q qc ?_ ?_
  · rw [dims, List.length_cons, length_tailDims]
    exact hd
  · intro b hb
    rw [dims, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hw.1
    · exact le_of_mem_tailDims S.tail hw.2 b hb

/-- **The moves of the later layers and the last `alpha` at the input dimensions `bs`**: `2 b + 4`
per layer and one. -/
def tailRoundsOfDims : List ℕ → ℕ
  | [] => 1
  | b :: bs => (2 * b + 4) + tailRoundsOfDims bs

/-- **The moves of the single-hand protocol at the layers' input dimensions `bs`**; none at the
empty list. -/
def roundsOfDims : List ℕ → ℕ
  | [] => 0
  | b :: bs => (2 * b + 4) + tailRoundsOfDims bs

omit [Field F] [DecidableEq F] [Fintype F] in
/-- The later layers' moves are those at their input dimensions. -/
theorem tailRounds_eq : {d : ℕ} → (C : GKR.Circuit F d) →
    tailRounds C = tailRoundsOfDims (tailDims C)
  | _, .input _ => rfl
  | _, .layer (inDim := b) _ tail => by
    rw [tailRounds, tailDims, tailRoundsOfDims, tailRounds_eq tail]

omit [DecidableEq F] [Fintype F] in
/-- **The single-hand protocol of `S` has `roundsOfDims (dims S)` moves.** -/
theorem length_eq_roundsOfDims {d : ℕ} (S : LayeredCircuit F d) :
    length F S = roundsOfDims (dims S) := by
  rw [length_eq_rounds F S, rounds, dims, roundsOfDims, tailRounds_eq]

end GordieHowe.GKR.SingleHand
