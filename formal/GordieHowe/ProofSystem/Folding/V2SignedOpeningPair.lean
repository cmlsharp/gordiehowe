-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.PairedWalletReplay
public import GordieHowe.ProofSystem.Folding.V2OpeningReplay
public import GordieHowe.ProofSystem.Folding.V2WalletGrids
public import GordieHowe.ProofSystem.Folding.V2WalletWireBranches
public import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript
public import GordieHowe.ProofSystem.Program.Transcript.FieldReaders

@[expose] public section

/-!
# Signed V2 opening pair, final domain join and physical seal

The remaining input to this verifier is a pair of deterministic arithmetic
reductions. Each receives the main transcript at the native fork and must
produce its target and coefficient operator. The two
earlier row-batching draws, grids, field readers, transcript roles, two
post-gamma openings, both completed branch hashes, and final seal are fixed
here. The same strict packet is the witness on both streams.
-/

namespace GordieHowe.Folding.V2SignedOpeningPair

open GordieHowe.QROM GordieHowe.SPBCS
open V2WalletWireSigned V2WalletWireSystem V2WalletWireOuter
open V2WalletWireNativeTranscript V2WalletHash V2OpeningEquations

abbrev Context := ByteArray × Packet 32

/-- Native default XOF budget is 32 digest bytes plus this remainder. Each
field array additionally grants four times its total canonical byte length. -/
def extra : ℕ := 206848

def rowIndex {g s : ℕ} (r : Fin (2+g)) (j : Fin (s+1)) :
    Fin ((2+g)*(s+1)) := finProdFinEquiv (r,j)

theorem rowIndex_val {g s : ℕ} (r : Fin (2+g)) (j : Fin (s+1)) :
    (rowIndex r j).val = r.val*(s+1)+j.val := by
  simp [rowIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- The batched polynomials are read coefficient-first inside each row,
ordered R, R-prime and the witness rows. There is one repetition. -/
def batchOf {K : Type} {g s : ℕ} (v : Fin ((2+g)*(s+1)) → K) : Batch K g s where
  r j := v (rowIndex (g := g) ⟨0, by omega⟩ j)
  rPrime j := v (rowIndex (g := g) ⟨1, by omega⟩ j)
  witness i j := v (rowIndex (Fin.natAdd 2 i) j)

noncomputable def drawBatch {K : Type} (rd : CReader K) (g s : ℕ)
    (seed : FiatShamirSalt 32) (pre : List Byte) : Option (Batch K g s) := do
  let count := (2+g)*(s+1)
  let budget := 32 + extra + 4*count*16
  let v ← (Reader.pi (fun _ : Fin count => rd.R budget)).sampleOf
    (fsXof (m := budget) (SHA256.digest pre) seed)
  return batchOf v

structure Reduced (K : Type) (g l κ : ℕ) where
  target : Fin l → K
  accumulate : (Fin l → K) → Fin g → Fin κ → K

abbrev Reduction (K : Type) (g l κ : ℕ) :=
  Context → ByteArray → List Byte → Option (Reduced K g l κ)

/-- A branch inherits the statement, native main hash input and physical
proof seed. Its row batching is sampled on the main transcript before H.
The root measurement (A) or Frobenius scalar write (H) closes the pre-gamma
point. Both paths enter gamma with zero previous grant. -/
noncomputable def prior {K : Type} {g l κ : ℕ} (s : ℕ) (sys : SystemMeta)
    (rd : CReader K) (side : V2WalletWireSigned.Domain) (early : ℕ)
    (reduce : Reduction K g l κ) (x : Context) (domain : ByteArray) :
    Option (V2OpeningReplay.Boundary K g l s κ 32) := do
  let ps ← prefixes x.2 x.1 sys
  let batchPre ← ps[early]?
  let main ← ps.getLast?
  let pre ← V2WalletWireBranches.preGamma x.2 main side
  let r ← reduce x domain main
  let batch ← drawBatch rd g s x.2.seed batchPre
  return ⟨⟨pre, x.2.seed⟩, none, batch, r.target, r.accumulate⟩

structure Reductions where
  A : Reduction GoldilocksExt2 29 3 463
  H : Reduction GF2_128 53 11 619

abbrev AState := V2OpeningReplay.State GoldilocksExt2 (componentLayout 16 aOuter aLayout) 29 3 463 3584 32
abbrev HState := V2OpeningReplay.State GF2_128 (componentLayout 16 hOuter hLayout) 53 11 619 9795 32

/-- The type fixes 49 distinct non-systematic openings, 29 witness rows,
three linear challenges and one checked subfield-prefix row. -/
noncomputable def aProgram (cap : ℕ) (sys : SystemMeta) (R : Reductions) :
    VerifierReplay.Program GoldilocksExt2 Unit ByteArray (Option AState) 2 :=
  PairedWalletReplay.onPacket (V2OpeningReplay.program (extra := extra)
    Codec.FieldBytes.goldilocksExt2 V2WalletWireFields.goldilocks2 aOuter aLayout
    V2WalletGrids.aGrid CReader.goldilocksExt2 (oracle (cap := cap))
    (prior 17 sys CReader.goldilocksExt2 .A 2 R.A) true 49 (by decide) 1
    (by decide)) (PairedWalletReplay.sectionView 0)

/-- The binary stream has 34 openings, 53 witness rows, eleven linear
challenges and one checked subfield-prefix row. -/
noncomputable def hProgram (cap : ℕ) (sys : SystemMeta) (R : Reductions) :
    VerifierReplay.Program GF2_128 Unit ByteArray (Option HState) 2 :=
  PairedWalletReplay.onPacket (V2OpeningReplay.program (extra := extra)
    Codec.FieldBytes.gf2_128 nativeBinaryReader hOuter hLayout V2WalletGrids.hGrid
    CReader.gf2_128 (oracle (cap := cap))
    (prior 29 sys CReader.gf2_128 .H 3 R.H) true 34 (by decide) 1
    (by decide)) (PairedWalletReplay.sectionView 1)

/-- There is at least one index draw in either profile. The join closes
that point with its own stream head before hashing the branch. This consumes
the E bytes and pre-E prefix from the same parser as the authenticated leaves. -/
def branchInput {K : Type} {fb g l κ n : ℕ} {L : V2WalletWire.Layout}
    (FB : Codec.FieldBytes K fb) (st : V2OpeningReplay.State K L g l κ n 32) :
    Option (List Byte) := do
  let I ← st.inputs
  let pre := V2ResponseSampler.pointInput FB I.challenges.beforeE (V2ResponseReplay.eResponse I.packet.responses)
  return pre ++ V2WalletWireNativeTranscript.closePoint I.challenges.beforeE.salt pre

/-- All 32 seal bytes are compared against the two computed branch digests,
in native A,H order and branch number zero. -/
def joint (sys : SystemMeta) (pub : PairedWalletReplay.Public Unit ByteArray)
    (a : Option AState) (h : Option HState) : Bool := (do
  let pkt ← readNativeSignedProof pub.2.2
  let ps ← prefixes pkt pub.2.1 sys
  let main ← ps.getLast?
  let ax ← a >>= branchInput Codec.FieldBytes.goldilocksExt2
  let hx ← h >>= branchInput Codec.FieldBytes.gf2_128
  return decide (SHA256.digest (sealInput main 0 [SHA256.digest ax, SHA256.digest hx]) = pkt.sealBytes)
  ).getD false

theorem joint_seal (sys : SystemMeta) (pub : PairedWalletReplay.Public Unit ByteArray)
    (a : Option AState) (h : Option HState) (accept : joint sys pub a h = true) :
    ∃ pkt ps main ax hx, readNativeSignedProof pub.2.2 = some pkt ∧
      prefixes pkt pub.2.1 sys = some ps ∧ ps.getLast? = some main ∧
      (a >>= branchInput Codec.FieldBytes.goldilocksExt2) = some ax ∧
      (h >>= branchInput Codec.FieldBytes.gf2_128) = some hx ∧
      SHA256.digest (sealInput main 0 [SHA256.digest ax, SHA256.digest hx]) = pkt.sealBytes := by
  cases hp : readNativeSignedProof pub.2.2 with
  | none => simp [joint, hp] at accept
  | some pkt =>
    cases hs : prefixes pkt pub.2.1 sys with
    | none => simp [joint, hp, hs] at accept
    | some ps =>
      cases hm : ps.getLast? with
      | none => simp [joint, hp, hs, hm] at accept
      | some main =>
        cases ha : a >>= branchInput Codec.FieldBytes.goldilocksExt2 with
        | none => simp [joint, hp, ha] at accept
        | some ax =>
          cases hh : h >>= branchInput Codec.FieldBytes.gf2_128 with
          | none => simp [joint, hp, ha, hh] at accept
          | some hx =>
            refine ⟨pkt, ps, main, ax, hx, rfl, hs, hm, rfl, rfl, ?_⟩
            simpa [joint, hp, hs, hm, ha, hh] using accept

variable (cap : ℕ) (sys : SystemMeta) (R : Reductions)
  (lanes : VerifierReplay.Layout 256 8) (xs : Fin 256 → ByteArray)
  (bytes : IssuedWalletProof.ProofBytes 256)

noncomputable abbrev outerA := LiftedReplay.program SwitchFields.oddEmbedding.toRingHom (aProgram cap sys R)
noncomputable abbrev outerH := LiftedReplay.program SwitchFields.binaryEmbedding.toRingHom (hProgram cap sys R)

open scoped Classical in
/-- If the concrete paired opening or its seal rejects, fixed tapes can pass
on at most 8 / 2^255 of the independent outer points. Pre-gamma reductions
are fixed before the packet or either outer challenge. -/
theorem rejected_count
    (a : Fin 256 → (outerA cap sys R).Tape) (h : Fin 256 → (outerH cap sys R).Tape)
    (rej : ¬ PairedWalletReplay.accepts (aProgram cap sys R) (hProgram cap sys R)
      (joint sys) (fun _ => ()) xs bytes) :
    (Finset.univ.filter (PairedWalletReplay.projected (outerA cap sys R) (outerH cap sys R)
      (PairedWalletReplay.joinSome (joint sys)) lanes (by decide) (fun _ => ()) xs bytes a h)).card
      * 2^255 ≤ 8 * (Fintype.card GoldilocksExt4 ^ 8 * Fintype.card GF2_256 ^ 8) :=
  (Nat.mul_le_mul_left _ (le_min SwitchFields.odd_challenge_card SwitchFields.binary_challenge_card)).trans
    (PairedWalletReplay.rejected_lifted_count _ _ _ lanes (by decide) _ xs bytes
      SwitchFields.oddEmbedding.toRingHom SwitchFields.binaryEmbedding.toRingHom a h rej)

end GordieHowe.Folding.V2SignedOpeningPair
