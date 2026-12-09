-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.ABatchDense
public import GordieHowe.ProofSystem.Folding.SignedPaymentPhasePublic
public import GordieHowe.Foundations.Algebra.ConvMatrix

@[expose] public section

/-!
# Signed A modular MAC affine rows

The two native `gather` operations insert the 6,144 logical cells
L1960..8103 and the 512 cells L1448..1959 into consecutive parts of the
6,656-bit input to `mac_conv(128,52)`. The compiled affine row then adds
the carried bit, a 128-bit target, and the bounded quotient. Its `mac_conv`
matrix uses taps 0, 1, 2, 7, as exported by the generated Program.
-/

namespace GordieHowe.Folding.SignedPaymentAMacAffine

open GordieHowe
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.SignedPaymentPhasePublic

def quotient (packet : Packet 32) (b : Fin 128) : GoldilocksExt2 :=
  let i := 16 + 2 * b.val
  let lo := (packet.messages[i]?.getD 0).val
  let hi := (packet.messages[i+1]?.getD 0).val
  (lo + 256 * hi : ℕ)

def keyBit (d : Draws) (c : Fin 52) (j : Fin 128) : ℕ :=
  if gf2_128Unpack (d.macKeys c) j then 1 else 0

def convolution (d : Draws) (b : Fin 128) (t : Fin 6656) : GoldilocksExt2 :=
  let c : Fin 52 := ⟨t.val / 128, by have := t.isLt; omega⟩
  let j : Fin 128 := ⟨t.val % 128, Nat.mod_lt _ (by decide)⟩
  ((GordieHowe.Conv.matrix ({0, 1, 2, 7} : Finset ℕ)
    (keyBit d c) b j : ℕ) : GoldilocksExt2)

def bitAt (x : GF2_128) (b : Fin 128) : GoldilocksExt2 :=
  if gf2_128Unpack x b then 1 else 0

/-- Native public part of row `mac.A[b]`; the affine equation has zero
right-hand side, so root accumulation uses its negative. -/
def publicPart (d : Draws)
    (m : GF2_128 × (Fin 128 → GoldilocksExt2))
    (packet : Packet 32) (b : Fin 128) : GoldilocksExt2 :=
  (26210 : GoldilocksExt2) * m.2 b + bitAt m.1 b + 2 * quotient packet b

def logicalTerm (d : Draws) (b : Fin 128) (i : Fin 24621) : GoldilocksExt2 :=
  if h : 1960 ≤ i.val ∧ i.val < 8104 then
    -convolution d b ⟨i.val - 1960, by omega⟩
  else if h : 1448 ≤ i.val ∧ i.val < 1960 then
    -convolution d b ⟨6144 + i.val - 1448, by omega⟩
  else if i.val = 9128 + b.val then -1
  else if i.val = 24493 + b.val then -(26210 : GoldilocksExt2)
  else 0

noncomputable def contribution (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) :
    Option (GoldilocksExt2 × (Fin 24621 → GoldilocksExt2)) := do
  let d ← draws packet statement system
  let m ← messages packet
  let root ← aRootWeights packet statement system
  pure (((List.finRange 128).map fun b =>
      -(root ⟨17 + b.val, by have := b.isLt; omega⟩ *
        publicPart d m packet b)).sum,
    fun i => ((List.finRange 128).map fun b =>
      root ⟨17 + b.val, by have := b.isLt; omega⟩ * logicalTerm d b i).sum)

theorem native_gather_partition : 6144 + 512 = 52 * 128 := by decide

end GordieHowe.Folding.SignedPaymentAMacAffine
