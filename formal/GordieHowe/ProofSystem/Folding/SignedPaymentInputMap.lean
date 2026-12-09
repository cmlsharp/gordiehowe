-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# Signed V2 circuit inputs in the native tree layout

These five affine runs are `TreeLayout::input_L` for the two compiled
circuits. Public inputs have no logical cell. A's first private run is its
relative-packed subfield child; H's first private run is its GF(2^16)
child, followed by the packed-bit stage. The final runs are root-owned
private inputs. The native report is generated from the same compiled
profile as `SignedV2Seed41.Program` and the GKR certificates.
-/

namespace GordieHowe.Folding.SignedPaymentInputMap

/-- A: 1934 public inputs, 24197 subfield coordinates, then 30 root-owned
private inputs. -/
def aInputL (i : Fin 26161) : Option (Fin 24621) :=
  if h : i.val < 1934 then none
  else if h' : i.val < 26131 then
    some ⟨424 + i.val - 1934, by omega⟩
  else some ⟨i.val - 26131, by omega⟩

/-- H: 58 public inputs, 243526 subfield coordinates, 76944 packed-bit
coordinates, then 65 root-owned private inputs. -/
def hInputL (i : Fin 320593) : Option (Fin 325780) :=
  if h : i.val < 58 then none
  else if h' : i.val < 243584 then
    some ⟨82254 + i.val - 58, by omega⟩
  else if h'' : i.val < 320528 then
    some ⟨617 + i.val - 243584, by omega⟩
  else some ⟨i.val - 320528, by omega⟩

theorem a_public_iff (i : Fin 26161) :
    aInputL i = none ↔ i.val < 1934 := by
  by_cases h : i.val < 1934
  · simp [aInputL, h]
  · have hs : aInputL i ≠ none := by
      simp [aInputL, h]
      split_ifs <;> simp_all
    simp [h, hs]

theorem h_public_iff (i : Fin 320593) :
    hInputL i = none ↔ i.val < 58 := by
  by_cases h : i.val < 58
  · simp [hInputL, h]
  · have hs : hInputL i ≠ none := by
      simp [hInputL, h]
      split_ifs <;> simp_all
    simp [h, hs]

theorem a_subfield_range (i : Fin 26161)
    (hlo : 1934 ≤ i.val) (hhi : i.val < 26131) :
    aInputL i = some ⟨424 + i.val - 1934, by omega⟩ := by
  simp [aInputL, Nat.not_lt.mpr hlo, hhi]

theorem h_bit_range (i : Fin 320593)
    (hlo : 243584 ≤ i.val) (hhi : i.val < 320528) :
    hInputL i = some ⟨617 + i.val - 243584, by omega⟩ := by
  have hpublic : ¬ i.val < 58 := by omega
  have hchild : ¬ i.val < 243584 := by omega
  simp [hInputL, hpublic, hchild, hhi]

example : aInputL ⟨1934, by decide⟩ = some ⟨424, by decide⟩ := by decide
example : aInputL ⟨26160, by decide⟩ = some ⟨29, by decide⟩ := by decide
example : hInputL ⟨243584, by decide⟩ = some ⟨617, by decide⟩ := by decide
example : hInputL ⟨320592, by decide⟩ = some ⟨64, by decide⟩ := by decide

end GordieHowe.Folding.SignedPaymentInputMap
