-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.GkrInput
public import GordieHowe.ProofSystem.Folding.SignedPaymentPhasePublic

@[expose] public section

/-!
# The signed A circuit's physical input ports

The generated GKR circuit has 1,934 public inputs, 24,197 inputs from
subfield child coordinates 424..24620, 30 root-owned private coordinates
0..29, then zero padding up to 2^15. These equalities identify the exact
values read by its terminal input row for every physical slot.
-/

namespace GordieHowe.Folding.SignedPaymentOddSourcePorts

open GordieHowe
open GordieHowe.QROM GordieHowe.SPBCS
open GordieHowe.Folding.SignedPaymentGkrInput
open GordieHowe.Folding.SignedPaymentInputMap
open GordieHowe.Folding.V2WalletWireGkrCircuit
open GordieHowe.Folding.SignedPaymentGkrRows
open GordieHowe.Folding.SignedPaymentPhasePublic
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireSystem

variable (pub : Fin 1934 → GoldilocksExt2)
  (w : Fin 24621 → GoldilocksExt2)

/-- Value at the native A source port, including its zero-padded tail. -/
def sourceValue (x : Fin (2 ^ 15)) : GoldilocksExt2 :=
  if h : x.val < 1934 then pub ⟨x.val, h⟩
  else if h : x.val < 26131 then w ⟨424 + x.val - 1934, by omega⟩
  else if h : x.val < 26161 then w ⟨x.val - 26131, by omega⟩
  else 0

theorem public_input (x : Fin (2 ^ 15)) (hx : x.val < 1934) :
    (aForms.input pub w) x = pub ⟨x.val, hx⟩ := by
  change (aForm pub x).eval w = _
  simp [aForm, hx]

theorem child_input (x : Fin (2 ^ 15))
    (lo : 1934 ≤ x.val) (hi : x.val < 26131) :
    (aForms.input pub w) x = w ⟨424 + x.val - 1934, by omega⟩ := by
  have hpublic : ¬ x.val < 1934 := by omega
  have htotal : x.val < 26161 := by omega
  change (aForm pub x).eval w = _
  simp [aForm, aInputL, hpublic, htotal, hi]

theorem root_private_input (x : Fin (2 ^ 15))
    (lo : 26131 ≤ x.val) (hi : x.val < 26161) :
    (aForms.input pub w) x = w ⟨x.val - 26131, by omega⟩ := by
  have hpublic : ¬ x.val < 1934 := by omega
  change (aForm pub x).eval w = _
  have hchild : ¬ x.val < 26131 := by omega
  simp [aForm, aInputL, hpublic, hchild, hi]

theorem padded_input (x : Fin (2 ^ 15)) (lo : 26161 ≤ x.val) :
    (aForms.input pub w) x = 0 := by
  have hpublic : ¬ x.val < 1934 := by omega
  have htotal : ¬ x.val < 26161 := by omega
  change (aForm pub x).eval w = _
  simp [aForm, hpublic, htotal]

theorem source_input_eq (x : Fin (2 ^ 15)) :
    (aForms.input pub w) x = sourceValue pub w x := by
  by_cases h₀ : x.val < 1934
  · rw [public_input pub w x h₀]
    simp [sourceValue, h₀]
  · by_cases h₁ : x.val < 26131
    · rw [child_input pub w x (by omega) h₁]
      simp [sourceValue, h₀, h₁]
    · by_cases h₂ : x.val < 26161
      · rw [root_private_input pub w x (by omega) h₂]
        simp [sourceValue, h₀, h₁, h₂]
      · rw [padded_input pub w x (by omega)]
        simp [sourceValue, h₀, h₁, h₂]

theorem source_pad_count : aSource.shPads = 390 := by decide +kernel

theorem source_depth : aSource.circuit.depth = 16 := by decide +kernel

def padCoordinate (i : Fin aSource.shPads) : Fin 24621 :=
  ⟨30 + i.val, by
    have hi : i.val < 390 := lt_of_lt_of_le i.isLt (le_of_eq source_pad_count)
    omega⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem input_claim_eval
    {F : Type} {β : Type} {ι : Type} {Pub : Type} [Field F] {d : ℕ}
    (S : GordieHowe.GKR.LayeredCircuit F d)
    (I : GordieHowe.GKR.SourceInput.InputForms F β Pub d)
    (cell : ι → β) (p : Pub)
    (fin : GordieHowe.GKR.SingleHand.Final F ι (2 ^ S.tail.inputDim))
    (v : β → F) :
    (GordieHowe.GKR.SingleHand.inputClaim S I cell p fin).eval v =
      (∑ y, fin.weights y * I.input p v (S.inputIndex y)) -
        fin.value.eval (v ∘ cell) := by
  simp only [GordieHowe.GKR.SingleHand.inputClaim, AffineForm.eval_sub,
    AffineForm.eval_sumFin, AffineForm.eval_smul, AffineForm.eval_rename]
  rfl

/-- The terminal GKR row evaluates on the exact public, child and root
input slots. The 390 pad coordinates are the generated source range
30..419, so this equation uses the same committed assignment as the
preceding sixteen GKR layer rows. -/
theorem terminal_row_eval
    (fin : GordieHowe.GKR.SingleHand.Final GoldilocksExt2
      (Fin aSource.shPads) (2 ^ aSource.tail.inputDim))
    (row : AffineForm GoldilocksExt2 (Fin 24621))
    (hrow : aInputRow pub fin = some row) :
    row.eval w =
      (∑ y, fin.weights y * sourceValue pub w (aSource.inputIndex y)) -
        fin.value.eval (w ∘ padCoordinate) := by
  have hp : aSource.shPads = 390 := source_pad_count
  simp only [aInputRow, hp, dite_true, Option.some.injEq] at hrow
  subst row
  rw [input_claim_eval]
  have hsum :
      (∑ y, fin.weights y * aForms.input pub w (aSource.inputIndex y)) =
        ∑ y, fin.weights y * sourceValue pub w (aSource.inputIndex y) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [source_input_eq pub w (aSource.inputIndex y)]
  rw [hsum]
  rfl

/-- The terminal hand read from the actual signed proof's A domain. -/
noncomputable def packetFinal (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta) :
    Option (GordieHowe.GKR.SingleHand.Final GoldilocksExt2
      (Fin aSource.shPads) (2 ^ aSource.tail.inputDim)) :=
  (aRows packet statement system).map Prod.snd

/-- The public A source ports read from the signed statement. -/
noncomputable def packetPublic (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta) :
    Option (Fin 1934 → GoldilocksExt2) :=
  (publics packet statement system).map Prod.fst

/-- The input row taken from the actual signed proof's A domain and
public statement, before its root batching weight is applied. -/
noncomputable def packetInputRow (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta) :
    Option (AffineForm GoldilocksExt2 (Fin 24621)) := do
  let fin ← packetFinal packet statement system
  let pub ← packetPublic packet statement system
  aInputRow pub fin

private theorem option_bind_two_some {α β γ : Type}
    (oa : Option α) (ob : Option β) (f : α → β → Option γ)
    (a : α) (b : β) (c : γ)
    (ha : oa = some a) (hb : ob = some b)
    (hc : (do let x ← oa; let y ← ob; f x y) = some c) :
    f a b = some c := by
  simpa [ha, hb] using hc

private theorem option_bind_two_components {α β γ : Type}
    (oa : Option α) (ob : Option β) (f : α → β → Option γ)
    (c : γ)
    (hc : (do let x ← oa; let y ← ob; f x y) = some c) :
    ∃ a b, oa = some a ∧ ob = some b ∧ f a b = some c := by
  cases oa with
  | none => simp at hc
  | some a =>
    cases ob with
    | none => simp at hc
    | some b =>
      refine ⟨a, b, rfl, rfl, ?_⟩
      simpa using hc

/-- A parsed terminal input row evaluates on the actual physical A source
ports. The projections are defined by the proof-byte and statement parsers. -/
theorem packet_input_row_eval (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta)
    (w : Fin 24621 → GoldilocksExt2)
    (fin : GordieHowe.GKR.SingleHand.Final GoldilocksExt2
      (Fin aSource.shPads) (2 ^ aSource.tail.inputDim))
    (pub : Fin 1934 → GoldilocksExt2)
    (row : AffineForm GoldilocksExt2 (Fin 24621))
    (hfin : packetFinal packet statement system = some fin)
    (hpub : packetPublic packet statement system = some pub)
    (hrow : packetInputRow packet statement system = some row) :
    row.eval w =
      (∑ y, fin.weights y * sourceValue pub w (aSource.inputIndex y)) -
        fin.value.eval (w ∘ padCoordinate) := by
  have hterminal : aInputRow pub fin = some row := by
    exact option_bind_two_some
      (packetFinal packet statement system)
      (packetPublic packet statement system)
      (fun fin pub => aInputRow pub fin) fin pub row hfin hpub hrow
  exact terminal_row_eval pub w fin row hterminal

/-- Every input row parsed from a signed packet has the physical source-port
semantics, with no separate parser-success premise. -/
theorem packet_input_row_eval_exists (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta)
    (w : Fin 24621 → GoldilocksExt2)
    (row : AffineForm GoldilocksExt2 (Fin 24621))
    (hrow : packetInputRow packet statement system = some row) :
    ∃ fin : GordieHowe.GKR.SingleHand.Final GoldilocksExt2
        (Fin aSource.shPads) (2 ^ aSource.tail.inputDim),
      ∃ pub : Fin 1934 → GoldilocksExt2,
        packetFinal packet statement system = some fin ∧
        packetPublic packet statement system = some pub ∧
        row.eval w =
          (∑ y, fin.weights y * sourceValue pub w (aSource.inputIndex y)) -
            fin.value.eval (w ∘ padCoordinate) := by
  obtain ⟨fin, pub, hfin, hpub, _⟩ :=
    option_bind_two_components
      (packetFinal packet statement system)
      (packetPublic packet statement system)
      (fun fin pub => aInputRow pub fin) row hrow
  exact ⟨fin, pub, hfin, hpub,
    packet_input_row_eval packet statement system w fin pub row hfin hpub hrow⟩

end GordieHowe.Folding.SignedPaymentOddSourcePorts
