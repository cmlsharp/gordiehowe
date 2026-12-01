-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.BatchAt
public import GordieHowe.ProofSystem.Zerocheck.BatchedCodecs
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Codecs

public section

/-!
# The codec of a batch at its terminal

The codec (`FieldProof.Part.Codec`) of a batch's phase at each terminal: at the product terminal
the batch phase's codecs (`BatchedZerocheck.writes`) and readers (`BatchedZerocheck.readers`), at
the linear terminal the linear phase's (`Linear.writesLin`, `Linear.readersLin`). The dispatcher
on the terminal is `AffineBatch.codecAt`. Its bytes (`AffineBatch.writeBytes`), its load bound
(`AffineBatch.loadBound`) and its grant (none) are stated outside the dispatch, so that they are
read at a terminal that is a variable: the bytes of the skip message, a round's message and the
terminal claims as arrays, and `max (max n k) 3` field elements and one nonzero element.
-/

namespace GordieHowe.BatchedZerocheck

open GordieHowe.SPBCS

/-! ### The product terminal's readers grant nothing -/

/-- **The batch phase's rounds grant nothing** when the field reader grants nothing. -/
theorem roundReaders_ungranted {K : Type} [Field K] [Fintype K]
    {r : CReader K} (hr : r.grant = 0) (D : ℕ) :
    (k : ℕ) → (BatchedZerocheck.roundReaders r D k).Ungranted
  | 0 => SpecReaders.Ungranted.empty
  | k + 1 => SpecReaders.AllGranted.append (SpecReaders.Ungranted.oneP _)
      (SpecReaders.AllGranted.append (SpecReaders.AllGranted.one r hr)
        (roundReaders_ungranted hr D k))

/-- **A field batch's phase after `ρ` grants nothing** when the field reader grants nothing. -/
theorem tailReaders_ungranted {K : Type} [Field K] [Fintype K]
    {r : CReader K} (hr : r.grant = 0) (e D n k : ℕ) :
    (BatchedZerocheck.tailReaders r e D n k).Ungranted := by
  have hpi : (CReader.pi k r).grant = 0 := by rw [CReader.pi_grant, hr, mul_zero]
  exact SpecReaders.AllGranted.append (SpecReaders.Ungranted.oneP _)
    (SpecReaders.AllGranted.append (SpecReaders.AllGranted.one r hr)
      (SpecReaders.AllGranted.append (BatchedZerocheck.roundReaders_ungranted hr D n)
        (SpecReaders.AllGranted.append (SpecReaders.Ungranted.oneP _)
          (SpecReaders.AllGranted.append (SpecReaders.AllGranted.one _ hpi)
            SpecReaders.Ungranted.empty))))

/-- **A field batch's phase grants nothing** when the field reader grants nothing. -/
theorem readers_ungranted {K : Type} [Field K] [Fintype K]
    {r : CReader K} (hr : r.grant = 0) (e D n k : ℕ) :
    (BatchedZerocheck.readers r e D n k).Ungranted := by
  have hpi : (CReader.pi n r).grant = 0 := by rw [CReader.pi_grant, hr, mul_zero]
  exact SpecReaders.AllGranted.append (SpecReaders.AllGranted.one _ hpi)
    (BatchedZerocheck.tailReaders_ungranted hr e D n k)

/-- **A merged field batch's phase grants nothing** when the field reader grants nothing: `γ` and
`ρ` read by `r` and its tuple, then the moves after `ρ`. -/
theorem fusedReaders_ungranted {K : Type} [Field K] [Fintype K]
    {r : CReader K} (hr : r.grant = 0) (e D n k : ℕ) :
    (BatchedZerocheck.fusedReaders r e D n k).Ungranted := by
  have hp : (r.prod (CReader.pi n r)).grant = 0 := by
    change r.grant + (CReader.pi n r).grant = 0
    rw [CReader.pi_grant, hr, mul_zero, add_zero]
  exact SpecReaders.AllGranted.append (SpecReaders.AllGranted.one _ hp)
    (BatchedZerocheck.tailReaders_ungranted hr e D n k)

end GordieHowe.BatchedZerocheck

namespace GordieHowe.BatchedZerocheck.AffineBatch

open GordieHowe.RealizedProgram (BatchTerminal)
open GordieHowe.SPBCS FieldProof

variable {K Pub V : Type} [Field K] (B : AffineBatch K Pub V) {ι : Type} [Fintype ι] [Fintype K]
  [DecidableEq K]

/-- **The bytes of the batch's messages** at field width `fb`, at every terminal: arrays of the
skip message's `e`, a round's `D` and the terminal claims' `k` elements. -/
@[expose] def writeBytes (fb : ℕ) : ℕ := max (9 + B.e * fb) (max (9 + B.D * fb) (9 + B.k * fb))

/-- **The bound on the loads of the batch's readers**, at every terminal: `max (max n k) 3` field
elements, and the nonzero reader's. -/
@[expose] def loadBound (r : FieldReaders K) : Load :=
  (r.elem.load.nsmul (max (max B.n B.k) 3)).max r.nonzero.load

variable (Pub)

/-- **The codec of the batch's phase at the terminal `t`**: the product terminal's codecs and
readers (`writes`, `readers`), or the linear terminal's (`Linear.writesLin`, `Linear.readersLin`),
at the bytes `writeBytes`, the load bound `loadBound` and no grant. -/
@[expose] def codecAt (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V) : Part.Codec (B.ipAt Pub t ht pad Lv) where
  writeBytes := B.writeBytes
  writes {fb Bd} FB h := match t, ht, pad with
    | .products, _, _ => writes FB _ _ _ _ ((le_max_left _ _).trans h)
        (((le_max_left _ _).trans (le_max_right _ _)).trans h)
        (((le_max_right _ _).trans (le_max_right _ _)).trans h)
    | .linear _, ht, _ => Linear.writesLin _ FB _ _ _ _
        (by rw [B.extra_eq ht.degree]; exact (le_max_left _ _).trans h)
        (by
          have h2 := ((le_max_left _ _).trans (le_max_right _ _)).trans h
          rwa [ht.degree] at h2)
        (((le_max_right _ _).trans (le_max_right _ _)).trans h)
  readers _ r := match t, ht, pad with
    | .products, _, _ => readers r.elem _ _ _ _
    | .linear _, _, _ => Linear.readersLin r _ _ _ _
  loadBound := B.loadBound
  grant _ := 0
  readers_allLoads fb r := by
    cases t with
    | products => exact (readers_allLoads r.elem).mono fun _ h => h.trans (Load.le_max_left _ _)
    | linear _ =>
      exact (Linear.readersLin_allLoads r _ _ _ _).mono fun _ h => h.trans
        ⟨max_le_max (Nat.mul_le_mul_right _ (max_le_max le_rfl (by norm_num))) le_rfl, le_rfl⟩
  maxGrant_readers fb r hr := by
    cases t with
    | products => exact (readers_ungranted hr.elem _ _ _ _).maxGrant_eq
    | linear _ => exact (Linear.readersLin_ungranted hr _ _ _ _).maxGrant_eq

variable {Pub}

/-- **The batch's codec has the batch's bytes at every terminal.** -/
theorem writeBytes_codecAt (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V) :
    (B.codecAt Pub t ht pad Lv).writeBytes = B.writeBytes := rfl

/-- **The batch's codec has the batch's load bound at every terminal.** -/
theorem loadBound_codecAt (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V) :
    (B.codecAt Pub t ht pad Lv).loadBound = B.loadBound := rfl

/-- **The batch's codec grants nothing at every terminal.** -/
theorem grant_codecAt (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V) (fb : ℕ) :
    (B.codecAt Pub t ht pad Lv).grant fb = 0 := rfl

/-- **A property of the product terminal's readers holds of the codec's readers at the product
terminal.** -/
theorem readers_codecAt_of (fb : ℕ) (r : FieldReaders K)
    {Q : ∀ {n : ℕ} {P : IOP.ProtocolSpec n}, SpecReaders P → Prop}
    (hQ : Q (readers r.elem B.e B.D B.n B.k)) :
    ∀ (t : BatchTerminal) (ht : t.Fits B.D) (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι)
      (Lv : Level K ι V), t = .products → Q ((B.codecAt Pub t ht pad Lv).readers fb r)
  | .products, _, _, _, _ => hQ
  | .linear _, _, _, _, h => absurd h (by simp)

omit [Fintype K] [DecidableEq K] in
/-- **The batch's bytes are within `9 + Mx · fb`** when its skip message, a round's message and the
terminal claims have at most `Mx` elements. -/
theorem writeBytes_le {fb Mx : ℕ} (he : B.e ≤ Mx) (hD : B.D ≤ Mx) (hk : B.k ≤ Mx) :
    B.writeBytes fb ≤ 9 + Mx * fb := by
  have he' := Nat.mul_le_mul_right fb he
  have hD' := Nat.mul_le_mul_right fb hD
  have hk' := Nat.mul_le_mul_right fb hk
  exact max_le (by omega) (max_le (by omega) (by omega))

end GordieHowe.BatchedZerocheck.AffineBatch
