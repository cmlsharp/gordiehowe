-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2ResponseSampler
public import GordieHowe.SPBCS.Sampler.Avoid

@[expose] public section

/-!
# V2 evaluation-opening Fiat–Shamir replay

The main transcript absorbs H in `receive_ldt`. The field branch reaches
`evaluation_challenges` after the application phases, forks, reductions
and packing. This file provides the separate H write and executes the
evaluation-opening challenge sequence on the branch. One shared point
serves gamma and alphal, with its granted bytes. Rho and each sumcheck
challenge have their own point with the default budget. A restricted first
challenge retries zero and returns the first nonzero draw plus one.
-/

namespace GordieHowe.Folding.V2EvaluationTranscript

open GordieHowe.QROM GordieHowe.SPBCS V2ResponseReplay V2ResponseSampler

variable {K : Type} [Field K] [DecidableEq K]
variable {k kN kS extra L fb block polyS nk N q : ℕ}

/-- Trim an oracle answer to the unextended stream available at a leaf draw. -/
def trim {grant : ℕ} (ro : Query k kN kS L → Out k (extra + grant)) :
    Query k kN kS L → Out k extra :=
  fun key => ⟨(ro key).digest, fun i => (ro key).rest (Fin.castAdd grant i)⟩

/-- Append a tagged prover write to the absorbed bytes. -/
def write (p : Prefix kS) (w : List Byte) : Prefix kS :=
  { p with absorbed := p.absorbed ++ w }

/-- Main-transcript operation immediately after the batching draw closed. -/
def writeH (FB : Codec.FieldBytes K fb) (p : Prefix kS) (r : Responses K block polyS nk) :
    Prefix kS := write p ((Codec.fieldArray FB (block + polyS)).ser r.1)

/-- Open a point, run its reader at its byte budget, and absorb exactly
the first k stream bytes on close, irrespective of how many bytes it read. -/
def closePoint {A : Type} (ro : Query k kN kS L → Out k extra) (p : Prefix kS)
    (budget : ℕ) (R : Reader A) : Option (A × Prefix kS) := do
  if p.absorbed.length > L || budget > k + extra then none else
    let key := (ro (.transcript (Bytes.ofList (L := L) p.absorbed))).digest
    let y := ro (.xof key p.salt)
    let a ← (R.limit budget).sampleOf y.stream
    return (a, write p ((Codec.absorb k).ser y.digest))

/-- The evaluation branch can enter with an already open point. Continue
at the byte cursor, respecting the total grant, and write back from byte
zero. Previous failure and a nonzero inherited grant must already have
been rejected by the call site. -/
def continuePoint {A : Type} (ro : Query k kN kS L → Out k extra) (p : Prefix kS)
    (cursor budget : ℕ) (R : Reader A) : Option (A × Prefix kS) := do
  if p.absorbed.length > L || budget > k+extra || cursor > budget then none else
    let key := (ro (.transcript (Bytes.ofList (L := L) p.absorbed))).digest
    let y := ro (.xof key p.salt)
    let (a, _) ← R.run (((List.ofFn y.stream).take budget).drop cursor)
    return (a, write p ((Codec.absorb k).ser y.digest))

/-- Encoding two scalars as one array is the native per-round write. -/
def pairAt (z : Fin (1 + 2 * nk + block) → K) (i : Fin nk) : Fin 2 → K :=
  fun t => z ⟨1 + 2 * i.val + t.val, by omega⟩

omit [Field K] [DecidableEq K] in
/-- The native sigma write and an abstract single tagged scalar provide
different inputs to the transcript hash for every field value. -/
theorem sigma_encoding_ne_scalar (FB : Codec.FieldBytes K fb) (x : K) :
    (Codec.fieldArray FB 1).ser (fun _ => x) ≠ (Codec.fieldElem FB).ser x := by
  intro h
  have hl := congrArg List.length h
  simp [Codec.fieldArray, Codec.fieldElem, Codec.mapPartial, Codec.framed] at hl

omit [Field K] [DecidableEq K] in
/-- The native pair write and the abstract concatenation of two tagged
scalars differ even though both serialize the same field elements. -/
theorem pair_encoding_ne_scalars (FB : Codec.FieldBytes K fb) (x : Fin 2 → K) :
    (Codec.fieldArray FB 2).ser x ≠
      (Codec.fieldElem FB).ser (x 0) ++ (Codec.fieldElem FB).ser (x 1) := by
  intro h
  have hl := congrArg List.length h
  simp [Codec.fieldArray, Codec.fieldElem, Codec.mapPartial, Codec.framed] at hl
  omega

/-- The restricted draw returns a value with a checked `x ≠ 1` witness. -/
def firstDraw (R : Reader K) (attempts : ℕ) : Reader {x : K // x ≠ 1} :=
  R.retry (fun d => if h : d = 0 then none else
    some ⟨d + 1, fun he => h (by simpa using he)⟩) attempts

def readRounds (FB : Codec.FieldBytes K fb) (rd : CReader K)
    (ro : Query k kN kS L → Out k extra) (budget : ℕ) :
    {n : ℕ} → (Fin n → Fin 2 → K) → Bool → Prefix kS →
    Option ((Fin n → K) × Prefix kS)
  | 0, _, _, p => some (Fin.elim0, p)
  | n+1, pairs, restricted, p => do
    let start := write p ((Codec.fieldArray FB 2).ser (pairs 0))
    let scalar := rd.R budget
    let (x, p') ← closePoint ro start budget
      (if restricted then (firstDraw scalar budget).map Subtype.val else scalar)
    let (xs, p'') ← readRounds FB rd ro budget (n := n) (fun i => pairs i.succ) false p'
    return (Fin.cons x xs, p'')

/-- Results of every successful draw between H and the final E write. -/
structure Challenges (K : Type) (g l n kS : ℕ) where
  gammaAlpha : Fin (g + l) → K
  rho : K
  point : Fin n → K
  beforeE : Prefix kS

/-- Execute the V2 opening transcript at the entry to evaluation_challenges.
When both constraint arrays are empty, C++ makes no draw. The next write
still closes an inherited open point, if present.
The extended oracle provides the maximum point length. Every read uses its
own budget; scalar rounds cannot spend the earlier constraint grant. -/
def throughRoundsAt (FB : Codec.FieldBytes K fb) (rd : CReader K)
    (g l : ℕ) (ro : Query k kN kS L → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool) (p : Prefix kS) (cursor : Option ℕ) (r : Responses K block polyS nk) :
    Option (Challenges K g l nk kS) := do
  let budget := k + extra
  let extended := budget + 4 * (g+l) * fb
  let empty (hz : g+l = 0) (i : Fin (g+l)) : K := False.elim (by have := i.isLt; omega)
  let (ga, afterGA) ← match cursor with
    | none => if hz : g + l = 0 then some (empty hz, p)
              else closePoint ro p extended (Reader.pi fun _ : Fin (g+l) => rd.R extended)
    | some spent => if spent > budget then none else
        continuePoint ro p spent extended (Reader.pi fun _ : Fin (g+l) => rd.R extended)
  let sigma := write afterGA ((Codec.fieldArray FB 1).ser fun _ => r.2 0)
  let (rho, afterRho) ← closePoint ro sigma budget (rd.R budget)
  let (point, beforeE) ← readRounds FB rd ro budget (pairAt r.2) restricted afterRho
  return ⟨ga, rho, point, beforeE⟩

/-- Specialization to a branch whose previous point is already closed. -/
def throughRounds (FB : Codec.FieldBytes K fb) (rd : CReader K)
    (g l : ℕ) (ro : Query k kN kS L → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool) (p : Prefix kS) (r : Responses K block polyS nk) :
    Option (Challenges K g l nk kS) := throughRoundsAt FB rd g l ro restricted p none r

/-- Reconstruct the prefix to the column sampler using the same issued
Z that supplies E. The caller supplies the closed branch state through all
operations preceding gamma, including the earlier main-transcript H write. -/
def priorToE (FB : Codec.FieldBytes K fb) (layout : Slice block polyS nk)
    (rd : CReader K) (g l : ℕ) (ro : Query k kN kS L → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool) (priorToGamma : Claims K q → ByteArray → Option (Prefix kS))
    (c : Claims K q) (bytes : ByteArray) : Option (Prefix kS) := do
  let p ← priorToGamma c bytes
  let r ← parse FB layout bytes
  let ch ← throughRounds FB rd g l ro restricted p r
  return ch.beforeE

/-- Every accepted preparation uses exactly one parsed response record for
sigma, the round-pair and E sequence, and both interpolations. -/
theorem prepare_iff (FB : Codec.FieldBytes K fb) (layout : Slice block polyS nk)
    (rd : CReader K) (g l : ℕ) (ro : Query k kN kS L → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool) (priorToGamma : Claims K q → ByteArray → Option (Prefix kS))
    (hq : q ≤ N - block) (c : Claims K q) (bytes : ByteArray)
    (r : Responses K block polyS nk) (ix : Fin q ↪ Fin (N-block)) :
    prepare FB layout (trim ro) (priorToE FB layout rd g l ro restricted priorToGamma)
      hq c bytes = some (r, ix) ↔
    parse FB layout bytes = some r ∧ ∃ p ch,
      priorToGamma c bytes = some p ∧ throughRounds FB rd g l ro restricted p r = some ch ∧
      draw FB (trim ro) ch.beforeE (eResponse r) hq = some ix := by
  cases hread : parse FB layout bytes with
  | none => simp [prepare, hread]
  | some r' =>
    cases hinit : priorToGamma c bytes with
    | none => simp [prepare, priorToE, hread, hinit]
    | some p =>
      cases hround : throughRounds FB rd g l ro restricted p r' with
      | none =>
        by_cases hr : r' = r
        · subst r
          simp [prepare, priorToE, hread, hinit, hround]
        · simp [prepare, priorToE, hread, hinit, hround, hr]
      | some ch =>
        by_cases hr : r' = r
        · subst r
          cases hd : draw FB (trim ro) ch.beforeE (eResponse r') hq <;>
            simp [prepare, priorToE, hread, hinit, hround, hd]
        · cases hd : draw FB (trim ro) ch.beforeE (eResponse r') hq <;>
            simp [prepare, priorToE, hread, hinit, hround, hd, hr]

end GordieHowe.Folding.V2EvaluationTranscript
