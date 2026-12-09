-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Quartic
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Codecs

@[expose] public section

/-!
# Native quartic terminal suffix

After the D=4 skip and round messages, `MaskedFieldSkip::rows_of` writes the
three masked middle coefficients as one array, draws a nonzero challenge,
writes the `k` terminal operands as one array, and draws the `k` opening
weights. This suffix is independent of whether the zerocheck point was drawn
once or by coordinates. The preceding D=4 rounds are modeled by
`EqFactoredDeg` and are not yet composed with this suffix.
-/

namespace GordieHowe.BatchedZerocheck.Quartic

open IOP IOP.ProtocolSpec
open GordieHowe.SPBCS FieldProof
open GordieHowe.RealizedProgram (BatchPoint)

def terminalPhase (K : Type) [Field K] (k : ℕ) : ProtocolSpec 4 :=
  one .P_to_V (Fin 3 → K) ++
    (one .V_to_P (FieldProof.NonzeroCh K) ++
      (one .P_to_V (Fin k → K) ++ one .V_to_P (Fin k → K)))

/-- Native D=4 writes: one array of three middle coefficients, then one
array of `k` terminal operands. Challenges have no write codec. -/
def terminalWrites {K : Type} [Field K] {fb B : ℕ}
    (FB : SPBCS.Codec.FieldBytes K fb) (k : ℕ)
    (h3 : 9 + 3 * fb ≤ B) (hk : 9 + k * fb ≤ B) :
    SpecWrites (terminalPhase K k) B :=
  SpecWrites.one (WriteCodec.fieldArray FB 3)
      ((WriteCodec.fieldArray_B FB 3).trans_le h3) ++
    (SpecWrites.oneV (M := NonzeroCh K) (B := B) ++
      (SpecWrites.one (WriteCodec.fieldArray FB k)
          ((WriteCodec.fieldArray_B FB k).trans_le hk) ++
        SpecWrites.oneV (M := Fin k → K) (B := B)))

/-- Native D=4 reads: rejection-sampled nonzero `r`, followed by `k`
ordinary field draws from the opening point. -/
def terminalReaders {K : Type} [Field K] [Fintype K]
    (r : FieldReaders K) (k : ℕ) : SpecReaders (terminalPhase K k) :=
  SpecReaders.oneP _ ++
    (SpecReaders.one (NonzeroCh K) r.nonzero ++
      (SpecReaders.oneP (Fin k → K) ++
        SpecReaders.one (Fin k → K) (CReader.pi k r.elem)))

abbrev FullTerminal (K : Type) [Field K] (k : ℕ) :=
  (terminalPhase K k).Transcript (Fin.last 4)

def terminalOf {K : Type} [Field K] {k : ℕ}
    (tr : FullTerminal K k) : TerminalTranscript K k where
  middle := oneValue tr.left
  challenge := oneValue tr.right.left
  terminal := oneValue tr.right.right.left
  opening := oneValue tr.right.right.right

theorem terminalOf_sound_or_bad {K : Type} [Field K] {k : ℕ}
    (R : Sumcheck.FieldSkip.MonoRelation K k 4) (claim : K)
    (x p : Fin k → K) (b : Fin 3 → K) (top : K)
    (tr : FullTerminal K k)
    (h : (terminalOf tr).Accepts R claim x p b top) :
    claim = R.eval x ∨
      Bad R claim x p (terminalOf tr).middle b top (terminalOf tr).challenge.val ∨
      GordieHowe.BatchedZerocheck.Linear.OpenBad
        (fun j => (terminalOf tr).terminal j -
          (terminalOf tr).challenge.val*p j - x j)
        (terminalOf tr).opening :=
  TerminalTranscript.accepts_sound_or_bad R claim x p b top (terminalOf tr) h


/-- The entire native selector-free D=4 message schedule, from the zerocheck
point through the terminal opening. The skip-domain width is `w`; its extra
message has `3(w-1)` entries, and each of the `n` rounds sends four
coefficients. `alt` puts each round's challenge after its coefficient array. -/
def phaseQuartic (K : Type) [Field K] (w n k : ℕ) (pt : BatchPoint) :
    ProtocolSpec (GordieHowe.BatchedZerocheck.Linear.pointLength n pt +
      (1 + (1 + (IOP.roundLength n + 4)))) :=
  GordieHowe.BatchedZerocheck.Linear.pointSpec K n pt ++
    (one .P_to_V (Fin (3 * (w - 1)) → K) ++
      (one .V_to_P K ++
        (HashCircuit.Skip.alt (Fin 4 → K) K n ++ terminalPhase K k)))

/-- Full native D=4 writes. Every sent block is a single field array; the
point and ordinary challenge moves have no write codec. -/
def phaseWrites {K : Type} [Field K] {fb B : ℕ}
    (FB : SPBCS.Codec.FieldBytes K fb) (w n k : ℕ) (pt : BatchPoint)
    (he : 9 + (3*(w-1))*fb ≤ B) (h4 : 9 + 4*fb ≤ B)
    (h3 : 9 + 3*fb ≤ B) (hk : 9 + k*fb ≤ B) :
    SpecWrites (phaseQuartic K w n k pt) B :=
  Linear.pointWrites (K := K) (B := B) n pt ++
    (SpecWrites.one (WriteCodec.fieldArray FB (3*(w-1)))
        ((WriteCodec.fieldArray_B FB _).trans_le he) ++
      (SpecWrites.oneV (M := K) (B := B) ++
        (GordieHowe.BatchedZerocheck.roundWrites FB 4 h4 n ++
          terminalWrites FB k h3 hk)))

/-- Full native D=4 challenge readers. The terminal challenge uses the
nonzero rejection reader; all other field draws use the ordinary reader. -/
def phaseReaders {K : Type} [Field K] [Fintype K]
    (r : FieldReaders K) (w n k : ℕ) (pt : BatchPoint) :
    SpecReaders (phaseQuartic K w n k pt) :=
  Linear.pointReaders r n pt ++
    (SpecReaders.oneP (Fin (3*(w-1)) → K) ++
      (SpecReaders.one K r.elem ++
        (GordieHowe.BatchedZerocheck.roundReaders r.elem 4 n ++
          terminalReaders r k)))

abbrev FullQuartic (K : Type) [Field K] (w n k : ℕ) (pt : BatchPoint) :=
  (phaseQuartic K w n k pt).Transcript
    (Fin.last (GordieHowe.BatchedZerocheck.Linear.pointLength n pt +
      (1 + (1 + (IOP.roundLength n + 4)))))

/-- The native terminal suffix is literally the last four moves of the full
D=4 phase; no terminal message is moved across the challenge. -/
def terminalSuffix {K : Type} [Field K] {w n k : ℕ} {pt : BatchPoint}
    (tr : FullQuartic K w n k pt) : FullTerminal K k :=
  tr.right.right.right.right

theorem terminalSuffix_sound_or_bad {K : Type} [Field K] {w n k : ℕ}
    {pt : BatchPoint} (R : Sumcheck.FieldSkip.MonoRelation K k 4)
    (claim : K) (x p : Fin k → K) (b : Fin 3 → K) (top : K)
    (tr : FullQuartic K w n k pt)
    (h : (terminalOf (terminalSuffix tr)).Accepts R claim x p b top) :
    claim = R.eval x ∨
      Bad R claim x p (terminalOf (terminalSuffix tr)).middle b top
        (terminalOf (terminalSuffix tr)).challenge.val ∨
      GordieHowe.BatchedZerocheck.Linear.OpenBad
        (fun j => (terminalOf (terminalSuffix tr)).terminal j -
          (terminalOf (terminalSuffix tr)).challenge.val*p j - x j)
        (terminalOf (terminalSuffix tr)).opening :=
  terminalOf_sound_or_bad R claim x p b top (terminalSuffix tr) h


end GordieHowe.BatchedZerocheck.Quartic
