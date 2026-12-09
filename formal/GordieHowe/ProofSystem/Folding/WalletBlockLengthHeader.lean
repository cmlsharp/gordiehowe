-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationContext
public import GordieHowe.ProofSystem.Folding.WalletBlockRouting

@[expose] public section

/-!
# Binding the public length schedule for direct packet routing

In this wire profile the verifier receives one little-endian u64 per
wallet. A separate transcript label binds those lengths, the public
instance and both field roots before the common projection draw.
-/

namespace GordieHowe.Folding.WalletBlockLengthHeader

open QROM SPBCS WalletBlockReader

variable {B : ℕ}

def lengths (n : Fin B → Fin (2^64)) : List Byte :=
  List.ofFn ((Codec.chunks B 8).symm (fun j => lengthDigits 8 (n j).val))

@[simp] theorem size (n : Fin B → Fin (2^64)) : (lengths n).length = B*8 := List.length_ofFn

theorem lengths_injective : Function.Injective (lengths (B := B)) := by
  intro n n' he
  have h := (Codec.chunks B 8).symm.injective (List.ofFn_injective he)
  funext j
  exact Fin.ext (Enc.le64_inj (n j).isLt (n' j).isLt (congrArg List.ofFn (congrFun h j)))

def domain := TranscriptEncoding.labelBytes
  ("GH-issued-aggregation-public-lengths-v1".toUTF8.data.toList.map fun x => ⟨x.toNat,x.toNat_lt⟩)

def input (n : Fin B → Fin (2^64)) (x : AggregationContext.Block B) :=
  domain ++ (lengths n ++ AggregationContext.input x)

theorem binding {n n' : Fin B → Fin (2^64)} {x y : AggregationContext.Block B} (h : input n x = input n' y) :
    n = n' ∧ x = y := by
  obtain ⟨hn,hx⟩ := List.append_inj (List.append_cancel_left h) (show (lengths n).length = (lengths n').length by simp)
  exact ⟨lengths_injective hn,AggregationContext.input_injective B hx⟩

end GordieHowe.Folding.WalletBlockLengthHeader
