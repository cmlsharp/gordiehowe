-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.GkrInput
public import GordieHowe.ProofSystem.Folding.SignedPaymentPhasePublic

@[expose] public section

/-!
# Signed H circuit's physical input ports

The generated binary GKR circuit has 58 public inputs, 243526 inputs from
the GF(2^16) child, 76944 inputs from the packed-bit child, and 65
root-owned private inputs. Its 320593 used slots are followed by zero
padding through the native 524288-slot input layer.
-/

namespace GordieHowe.Folding.SignedPaymentHSourcePorts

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

variable (pub : Fin 58 → GF2_128) (w : Fin 325780 → GF2_128)

/-- The value read at every native H source slot. -/
def sourceValue (x : Fin (2 ^ 19)) : GF2_128 :=
  if h : x.val < 58 then pub ⟨x.val, h⟩
  else if h : x.val < 243584 then w ⟨82254 + x.val - 58, by omega⟩
  else if h : x.val < 320528 then w ⟨617 + x.val - 243584, by omega⟩
  else if h : x.val < 320593 then w ⟨x.val - 320528, by omega⟩
  else 0

theorem public_input (x : Fin (2 ^ 19)) (hx : x.val < 58) :
    (hForms.input pub w) x = pub ⟨x.val, hx⟩ := by
  change (hForm pub x).eval w = _
  simp [hForm, hx]

theorem subfield_input (x : Fin (2 ^ 19))
    (lo : 58 ≤ x.val) (hi : x.val < 243584) :
    (hForms.input pub w) x = w ⟨82254 + x.val - 58, by omega⟩ := by
  have hpublic : ¬ x.val < 58 := by omega
  have htotal : x.val < 320593 := by omega
  change (hForm pub x).eval w = _
  simp [hForm, hInputL, hpublic, htotal, hi]

theorem bit_input (x : Fin (2 ^ 19))
    (lo : 243584 ≤ x.val) (hi : x.val < 320528) :
    (hForms.input pub w) x = w ⟨617 + x.val - 243584, by omega⟩ := by
  have hpublic : ¬ x.val < 58 := by omega
  have hchild : ¬ x.val < 243584 := by omega
  have htotal : x.val < 320593 := by omega
  change (hForm pub x).eval w = _
  simp [hForm, hInputL, hpublic, hchild, htotal, hi]

theorem root_private_input (x : Fin (2 ^ 19))
    (lo : 320528 ≤ x.val) (hi : x.val < 320593) :
    (hForms.input pub w) x = w ⟨x.val - 320528, by omega⟩ := by
  have hpublic : ¬ x.val < 58 := by omega
  have hchild : ¬ x.val < 243584 := by omega
  have hbit : ¬ x.val < 320528 := by omega
  change (hForm pub x).eval w = _
  simp [hForm, hInputL, hpublic, hchild, hbit, hi]

theorem padded_input (x : Fin (2 ^ 19)) (lo : 320593 ≤ x.val) :
    (hForms.input pub w) x = 0 := by
  have hpublic : ¬ x.val < 58 := by omega
  have htotal : ¬ x.val < 320593 := by omega
  change (hForm pub x).eval w = _
  simp [hForm, hpublic, htotal]

theorem source_input_eq (x : Fin (2 ^ 19)) :
    (hForms.input pub w) x = sourceValue pub w x := by
  by_cases h₀ : x.val < 58
  · rw [public_input pub w x h₀]
    simp [sourceValue, h₀]
  · by_cases h₁ : x.val < 243584
    · rw [subfield_input pub w x (by omega) h₁]
      simp [sourceValue, h₀, h₁]
    · by_cases h₂ : x.val < 320528
      · rw [bit_input pub w x (by omega) h₂]
        simp [sourceValue, h₀, h₁, h₂]
      · by_cases h₃ : x.val < 320593
        · rw [root_private_input pub w x (by omega) h₃]
          simp [sourceValue, h₀, h₁, h₂, h₃]
        · rw [padded_input pub w x (by omega)]
          simp [sourceValue, h₀, h₁, h₂, h₃]

theorem source_pad_count : hSource.shPads = 350 := by decide +kernel
theorem source_depth : hSource.circuit.depth = 15 := by decide +kernel

def padCoordinate (i : Fin hSource.shPads) : Fin 325780 :=
  ⟨65 + i.val, by
    have hi : i.val < 350 := lt_of_lt_of_le i.isLt (le_of_eq source_pad_count)
    omega⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The terminal input equation reads the exact physical H source ports
and the generated GKR pad range 65..414. -/
theorem terminal_row_eval
    (fin : GordieHowe.GKR.SingleHand.Final GF2_128
      (Fin hSource.shPads) (2 ^ hSource.tail.inputDim))
    (row : AffineForm GF2_128 (Fin 325780))
    (hrow : hInputRow pub fin = some row) :
    row.eval w =
      (∑ y, fin.weights y * sourceValue pub w (hSource.inputIndex y)) -
        fin.value.eval (w ∘ padCoordinate) := by
  have hp : hSource.shPads = 350 := source_pad_count
  simp only [hInputRow, hp, dite_true, Option.some.injEq] at hrow
  subst row
  simp only [GordieHowe.GKR.SingleHand.inputClaim, AffineForm.eval_sub,
    AffineForm.eval_sumFin, AffineForm.eval_smul, AffineForm.eval_rename]
  change (∑ y, fin.weights y * hForms.input pub w (hSource.inputIndex y)) -
      fin.value.eval (w ∘ padCoordinate) = _
  have hsum :
      (∑ y, fin.weights y * hForms.input pub w (hSource.inputIndex y)) =
        ∑ y, fin.weights y * sourceValue pub w (hSource.inputIndex y) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [source_input_eq pub w (hSource.inputIndex y)]
  rw [hsum]

/-- The final hand parsed from H's exact signed-proof section. -/
noncomputable def packetFinal (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta) :
    Option (GordieHowe.GKR.SingleHand.Final GF2_128
      (Fin hSource.shPads) (2 ^ hSource.tail.inputDim)) :=
  (hRows packet statement system).map Prod.snd

/-- H's 58 public source values parsed from the signed statement and
main phase transcript. -/
noncomputable def packetPublic (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta) :
    Option (Fin 58 → GF2_128) :=
  (publics packet statement system).map Prod.snd

noncomputable def packetInputRow (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta) :
    Option (AffineForm GF2_128 (Fin 325780)) := do
  let fin ← packetFinal packet statement system
  let pub ← packetPublic packet statement system
  hInputRow pub fin

/-- A successful physical H input-row parse fixes the terminal hand,
public vector, and the value of that row at every source slot. -/
theorem packet_input_row_eval_exists (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta)
    (w : Fin 325780 → GF2_128)
    (row : AffineForm GF2_128 (Fin 325780))
    (hrow : packetInputRow packet statement system = some row) :
    ∃ fin : GordieHowe.GKR.SingleHand.Final GF2_128
        (Fin hSource.shPads) (2 ^ hSource.tail.inputDim),
      ∃ pub : Fin 58 → GF2_128,
        packetFinal packet statement system = some fin ∧
        packetPublic packet statement system = some pub ∧
        row.eval w =
          (∑ y, fin.weights y * sourceValue pub w (hSource.inputIndex y)) -
            fin.value.eval (w ∘ padCoordinate) := by
  cases hf : packetFinal packet statement system with
  | none => simp [packetInputRow, hf] at hrow
  | some fin =>
    cases hp : packetPublic packet statement system with
    | none => simp [packetInputRow, hf, hp] at hrow
    | some pub =>
      have hi : hInputRow pub fin = some row := by
        simpa [packetInputRow, hf, hp] using hrow
      exact ⟨fin, pub, rfl, rfl, terminal_row_eval pub w fin row hi⟩

end GordieHowe.Folding.SignedPaymentHSourcePorts
