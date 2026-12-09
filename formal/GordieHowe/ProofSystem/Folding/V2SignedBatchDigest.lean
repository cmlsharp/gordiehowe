-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair

@[expose] public section

/-!
# Public digest shortcut for the signed V2 row-batching challenge

The two public SHA-256 digests replace the two long *batch prefix preimages*
only at this challenge draw. The same physical 32-byte wallet seed, native
Longfellow cSHAKE customization, fixed finite stream length, rejection
reader, and row-major `batchOf` are retained. A/H have 558/1650 field
coefficients; the digest and seed disclosure is 96 bytes instead of 35,328
raw coefficient bytes. An invalid field draw or stream exhaustion remains
`none` because this definition uses the original `Reader.sampleOf`.
-/

namespace GordieHowe.Folding.V2SignedBatchDigest

open GordieHowe.QROM GordieHowe.SPBCS
open GordieHowe.Folding.V2SignedOpeningPair
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletHash

def coefficientCount (g s : ℕ) : ℕ := (2+g)*(s+1)
def budget (g s : ℕ) : ℕ := 32 + extra + 4*coefficientCount g s*16

theorem signed_counts : coefficientCount 29 17 = 558 ∧
    coefficientCount 53 29 = 1650 := by decide

theorem signed_budgets : budget 29 17 = 242592 ∧
    budget 53 29 = 312480 := by decide

theorem disclosure_bytes : 2*32 + 32 = 96 ∧
    (558+1650)*16 = 35328 := by decide

/-- Exactly the native bounded reader on exactly the padded cSHAKE stream;
the digest is supplied instead of being recomputed from the prefix bytes. -/
noncomputable def rawFromDigest {K : Type} (rd : CReader K) (g s : ℕ)
    (seed : FiatShamirSalt 32) (digest : Digest 32) :
    Option (Fin (coefficientCount g s) → K) :=
  (Reader.pi (fun _ : Fin (coefficientCount g s) => rd.R (budget g s))).sampleOf
    (fsXof (m := budget g s) digest seed)

noncomputable def fromDigest {K : Type} (rd : CReader K) (g s : ℕ)
    (seed : FiatShamirSalt 32) (digest : Digest 32) :
    Option (V2OpeningEquations.Batch K g s) := do
  let v ← rawFromDigest rd g s seed digest
  return batchOf v

/-- Failure is precisely failure of the native reader on its fixed-length
stream. There is no wrap, extra squeeze, default coefficient, or suffix
acceptance beyond `budget g s` bytes. -/
theorem raw_failure_iff {K : Type} (rd : CReader K) (g s : ℕ)
    (seed : FiatShamirSalt 32) (digest : Digest 32) :
    rawFromDigest rd g s seed digest = none ↔
      (Reader.pi (fun _ : Fin (coefficientCount g s) => rd.R (budget g s))).run
        (List.ofFn (fsXof (m := budget g s) digest seed)) = none := by
  simp [rawFromDigest, Reader.sampleOf]

/-- Matching public digest and original prefix produce the identical native
coefficient array and batch rows. -/
theorem fromDigest_eq_drawBatch {K : Type} (rd : CReader K) (g s : ℕ)
    (seed : FiatShamirSalt 32) (pre : List Byte) (digest : Digest 32)
    (hd : digest = SHA256.digest pre) :
    fromDigest rd g s seed digest = drawBatch rd g s seed pre := by
  subst digest
  rfl

theorem fromDigest_eq_map_raw {K : Type} (rd : CReader K) (g s : ℕ)
    (seed : FiatShamirSalt 32) (digest : Digest 32) :
    fromDigest rd g s seed digest =
      (rawFromDigest rd g s seed digest).map batchOf := by
  cases h : rawFromDigest rd g s seed digest <;> simp [fromDigest, h, Option.map]

noncomputable def aRaw (seed : FiatShamirSalt 32) (digest : Digest 32) :
    Option (Fin 558 → GoldilocksExt2) :=
  rawFromDigest CReader.goldilocksExt2 29 17 seed digest

noncomputable def hRaw (seed : FiatShamirSalt 32) (digest : Digest 32) :
    Option (Fin 1650 → GF2_128) :=
  rawFromDigest CReader.gf2_128 53 29 seed digest

noncomputable def aBatch (seed : FiatShamirSalt 32) (digest : Digest 32) :
    Option (V2OpeningEquations.Batch GoldilocksExt2 29 17) :=
  fromDigest CReader.goldilocksExt2 29 17 seed digest

noncomputable def hBatch (seed : FiatShamirSalt 32) (digest : Digest 32) :
    Option (V2OpeningEquations.Batch GF2_128 53 29) :=
  fromDigest CReader.gf2_128 53 29 seed digest

theorem aBatch_of_raw (seed : FiatShamirSalt 32) (digest : Digest 32)
    (u : Fin 558 → GoldilocksExt2) (h : aRaw seed digest = some u) :
    aBatch seed digest = some (batchOf u) := by
  rw [show aBatch seed digest = (aRaw seed digest).map batchOf from
    fromDigest_eq_map_raw CReader.goldilocksExt2 29 17 seed digest]
  simp [h]

theorem hBatch_of_raw (seed : FiatShamirSalt 32) (digest : Digest 32)
    (u : Fin 1650 → GF2_128) (h : hRaw seed digest = some u) :
    hBatch seed digest = some (batchOf u) := by
  rw [show hBatch seed digest = (hRaw seed digest).map batchOf from
    fromDigest_eq_map_raw CReader.gf2_128 53 29 seed digest]
  simp [h]

theorem aBatch_eq (seed : FiatShamirSalt 32) (pre : List Byte) :
    aBatch seed (SHA256.digest pre) =
      drawBatch CReader.goldilocksExt2 29 17 seed pre :=
  fromDigest_eq_drawBatch _ _ _ _ _ _ rfl

theorem hBatch_eq (seed : FiatShamirSalt 32) (pre : List Byte) :
    hBatch seed (SHA256.digest pre) =
      drawBatch CReader.gf2_128 53 29 seed pre :=
  fromDigest_eq_drawBatch _ _ _ _ _ _ rfl

/-- `prefixes` slices the same original packet and statement as the native
verifier. Slots 2 and 3 are precisely the A/H row-batch prefix preimages. -/
def physicalDigests (packet : V2WalletWireSystem.Packet 32)
    (statement : ByteArray) (system : SystemMeta) :
    Option (Digest 32 × Digest 32) := do
  let ps ← prefixes packet statement system
  let aPre ← ps[2]?
  let hPre ← ps[3]?
  return (SHA256.digest aPre, SHA256.digest hPre)

noncomputable def fromPhysicalDigests (packet : V2WalletWireSystem.Packet 32)
    (statement : ByteArray) (system : SystemMeta) :
    Option (V2OpeningEquations.Batch GoldilocksExt2 29 17 ×
      V2OpeningEquations.Batch GF2_128 53 29) := do
  let (aDigest, hDigest) ← physicalDigests packet statement system
  let a ← aBatch packet.seed aDigest
  let h ← hBatch packet.seed hDigest
  return (a,h)

/-- This premise is computed from the physical signed packet by `prefixes`:
the two serialized main-transcript preimages at slots 2 and 3, with no
independently supplied digest or alternative prefix. -/
theorem physicalDigests_of_prefixes (packet : V2WalletWireSystem.Packet 32)
    (statement : ByteArray) (system : SystemMeta)
    (ps : List (List Byte)) (aPre hPre : List Byte)
    (hp : prefixes packet statement system = some ps)
    (ha : ps[2]? = some aPre) (hh : ps[3]? = some hPre) :
    physicalDigests packet statement system =
      some (SHA256.digest aPre, SHA256.digest hPre) := by
  simp [physicalDigests, hp, ha, hh]

end GordieHowe.Folding.V2SignedBatchDigest
