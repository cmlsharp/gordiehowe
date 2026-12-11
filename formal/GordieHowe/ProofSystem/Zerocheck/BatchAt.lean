-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProofForms
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.AffineBatchLin
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Charges
public import GordieHowe.ProofSystem.FieldProof.Part
public import GordieHowe.ProofSystem.Zerocheck.MergedAffineBatchFused
public import GordieHowe.ProofSystem.FieldProof.NonzeroChallenge

@[expose] public section

/-!
# A batch on affine operands at a terminal

A covered batch (`AffineBatch`) runs under one of two terminals (`BatchTerminal`): the product
terminal (`AffineBatch.ip`) or, for a batch of degree two, the linear terminal with nonzero
terminal challenges (`AffineBatch.ipLin`). A batch fits a terminal when its degree does
(`BatchTerminal.Fits`).

At each terminal the batch is a part of a domain's proof (`FieldProof.Part`): `AffineBatch.part`
at the product terminal (the batch on the logical assignment and the pads' products, its errors
charged their sum), `AffineBatch.partLin` at the linear terminal (the batch on the logical
assignment, its errors charged `chargesLin`). The pads at a terminal are `PadIdxAt t`. The
choice of the terminal is made here once, generic over the batch: the masked reduction
(`ipAt`), the part (`partAt`), the simulator (`simAt`), the honest prover (`honestAt`), its
commitment by the cells (`commitsAt`) and the sizes (`sizeAt`), each by the terminal.
-/

namespace GordieHowe.BatchedZerocheck

open IOP IOP.PartCharges FieldProof
open GordieHowe.RealizedProgram (BatchTerminal BatchPoint)
open scoped NNReal

/-- **The pads of a batch at the terminal `t`** of degree `D`, width `w`, `n` rounds, `k` operands
and product cells `C`: the masked skip's (`PadIdx`) at the product terminal, the linear
terminal's (`PadIdxLin`). -/
def PadIdxAt : BatchTerminal → (D w n k : ℕ) → Type → Type
  | .products, D, w, n, k, C => PadIdx ((D - 1) * (w - 1)) D n k C
  | .linear _, _, w, n, k, _ => PadIdxLin w n k

instance (t : BatchTerminal) (D w n k : ℕ) (C : Type) [Fintype C] :
    Fintype (PadIdxAt t D w n k C) := by
  cases t <;> unfold PadIdxAt <;> infer_instance

instance (t : BatchTerminal) (D w n k : ℕ) (C : Type) [Encodable C] :
    Encodable (PadIdxAt t D w n k C) := by
  cases t <;> unfold PadIdxAt <;> infer_instance

instance (t : BatchTerminal) (D w n k : ℕ) (C : Type) [DecidableEq C] :
    DecidableEq (PadIdxAt t D w n k C) := by
  cases t <;> unfold PadIdxAt <;> infer_instance

/-- **The product triples of a batch's phase at the terminal `t`** with `m` pad products: `m` at
the product terminal, none at the linear terminal. -/
def quadsAt : BatchTerminal → ℕ → ℕ
  | .products, m => m
  | .linear _, _ => 0

/-- A batch's phase has at most its pad products as product triples at every terminal. -/
theorem quadsAt_le (t : BatchTerminal) (m : ℕ) : quadsAt t m ≤ m := by
  cases t
  · exact le_rfl
  · exact Nat.zero_le _

/-- **The phase error of a batch at the product terminal** of degree `D`, width `w` and `n`
rounds (`AffineBatch.error_sum`): `n/|K|`, `D(w − 1)/|K|`, `(D + 1)n/|K|` and `1/|K|`. -/
noncomputable def phaseError (K : Type) [Fintype K] (D w n : ℕ) : ℝ≥0 :=
  (n : ℝ≥0) / Fintype.card K + ((D * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K +
    ((D + 1 : ℕ) : ℝ≥0) * n / Fintype.card K + 1 / Fintype.card K

/-- **The charges of a batch at the terminal `t`** of degree `D`, width `w` and `n` rounds: its
phase error for the largest error and for the sum at the product terminal (`phaseError`), the
linear terminal's at its point form with nonzero terminal challenges (`Linear.chargesLin`). The
batch's part at the terminal has these charges at every terminal (`AffineBatch.charges_partAt`). -/
noncomputable def chargesAt (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    BatchTerminal → (D w n : ℕ) → PartCharges ℝ≥0
  | .products, D, w, n => pair (phaseError K D w n) (phaseError K D w n)
  | .linear pt, _, w, n => Linear.chargesLin K (NonzeroCh K) w n pt

namespace AffineBatch

variable {K Pub V : Type} [Field K]

variable (B : AffineBatch K Pub V)

variable {ι : Type} [Fintype ι] [Fintype K] [DecidableEq K]

/-! ### The part at each terminal -/

/-- **The batch at the product terminal as a part**: the batch on the logical assignment and the
pads' products (`Sat`), the errors `error`, charged their sum (`phaseError`, `error_sum`) for the
largest error and for the sum. -/
noncomputable def part (e : B.Pad → ι) (Lv : Level K ι V) : Part (B.ip Pub e Lv) Lv.view where
  sat := B.Sat e Lv
  error := B.error
  sound := B.sound e Lv
  charges := pair (phaseError K B.D B.w B.n) (phaseError K B.D B.w B.n)
  bounds := by
    rw [phaseError, ← B.error_sum]
    exact bounds_pair_sum B.error

variable {B} in
variable (hD : B.D = 2) {Ch : Type} [Fintype Ch] [DecidableEq Ch] [Inhabited Ch] (ec : Ch ↪ K)
  (pt : BatchPoint) in
/-- **The batch at the linear terminal as a part**, its zerocheck point in the form `pt`: the
batch on the logical assignment, the errors `errorLin`, the charges `chargesLin`. -/
noncomputable def partLin (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) :
    Part (B.ipLin Pub hD ec pt e Lv) Lv.view where
  sat p x := B.Holds p (Lv.view x)
  error := Linear.errorLin K Ch B.w B.n B.k pt
  sound := B.soundLin hD ec pt e Lv
  charges := Linear.chargesLin K Ch B.w B.n pt
  bounds := Linear.bounds_errorLin K Ch B.w B.n B.k pt

/-! ### The dispatchers on the terminal -/

variable (Pub)

/-- **The batch's masked reduction at the terminal `t`** it fits, with the pad cells `pad`: the
product terminal's (`ip`), or the linear terminal's at its point form with nonzero terminal
challenges (`ipLin`). -/
def ipAt : (t : BatchTerminal) → t.Fits B.D → (PadIdxAt t B.D B.w B.n B.k B.Cell → ι) →
    Level K ι V → MaskedReduction K ι Pub (ι → K) id V 1
  | .products, _, pad, Lv => B.ip Pub pad Lv
  | .linear pt, ht, pad, Lv => B.ipLin Pub ht.degree (nonzeroEmb K) pt pad Lv

/-- **The batch's simulator at the terminal `t`** (`sim`, `simLin`).

Running time: that of `sim` or `simLin`, linear in the batch's transcript. This running time is
argued here, not proved in Lean. -/
def simAt : (t : BatchTerminal) → (ht : t.Fits B.D) →
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) → (Lv : Level K ι V) →
      (B.ipAt Pub t ht pad Lv).Sim
  | .products, _, pad, Lv => B.sim Pub pad Lv
  | .linear pt, ht, pad, Lv => B.simLin Pub ht.degree (nonzeroEmb K) pt pad Lv

/-- **The honest batch at the terminal `t`**, on assignments where the batch holds (`honest`,
`honestLin` with nonzero terminal challenges), simulated by `simAt`. -/
noncomputable def honestAt : (t : BatchTerminal) → (ht : t.Fits B.D) →
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) → (Lv : Level K ι V) →
      (B.ipAt Pub t ht pad Lv).Honest Lv.view (V → K) (fun p z => B.Holds p z)
        (B.simAt Pub t ht pad Lv)
  | .products, _, pad, Lv => B.honest Pub pad Lv
  | .linear pt, ht, pad, Lv =>
      B.honestLin Pub ht.degree (nonzeroEmb K) pt (nonzeroEmb_ne_zero K) pad Lv

variable {Pub}

/-- **The batch at the terminal `t` as a part** (`part`, `partLin` with nonzero terminal
challenges). -/
noncomputable def partAt : (t : BatchTerminal) → (ht : t.Fits B.D) →
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) → (Lv : Level K ι V) →
      Part (B.ipAt Pub t ht pad Lv) Lv.view
  | .products, _, pad, Lv => B.part pad Lv
  | .linear pt, ht, pad, Lv => partLin ht.degree (nonzeroEmb K) pt pad Lv

/-- **The batch's charges at any terminal are the terminal's on its numbers** (`chargesAt`). -/
theorem charges_partAt : ∀ (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V),
    (B.partAt t ht pad Lv).charges = chargesAt K t B.D B.w B.n
  | .products, _, _, _ => rfl
  | .linear _, _, _, _ => rfl

/-- **The batch's relation at any terminal gives the batch** on the logical assignment
(`Sat.holds` at the product terminal). -/
theorem partAt_holds : ∀ (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V) {p : Pub} {x : ι → K},
    (B.partAt t ht pad Lv).sat p x → B.Holds p (Lv.view x)
  | .products, _, _, _, _, _, h => h.holds
  | .linear _, _, _, _, _, _, h => h

/-- **The batch's claims at any terminal read only what its operands' forms and the level's
cells read** (`readsOnly_ip`, `readsOnly_ipLin`). -/
theorem readsOnly_ipAt [DecidableEq V] [DecidableEq ι] : ∀ (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V) {T : V → Prop},
    (∀ p t j, (B.form p t j).ReadsOnly T) → (∀ i, T (Lv.cell i)) →
      (B.ipAt Pub t ht pad Lv).ReadsOnly fun _ => T
  | .products, _, _, _, _, h, hT => B.readsOnly_ip _ _ _ h hT
  | .linear _, ht, _, _, _, h, hT => B.readsOnly_ipLin ht.degree _ _ _ _ h hT

/-- **How the cells commit the honest batch at the terminal `t`**: the pad cells hold the honest
pad values (`padValue`, `padValueLin`), and the operands of the logical assignment are the honest
assignment's (`commits_of`, `commitsLin_of`). -/
def commitsAt (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V) :
    Part.Commits (B.honestAt Pub t ht pad Lv) pad where
  padValue := match t, ht, pad with
    | .products, _, _ => B.padValue
    | .linear _, ht, _ => B.padValueLin ht.degree
  reads p z x := B.map.ops p (Lv.view x) = B.map.ops p z
  commits p z π x hz hp := by
    cases t with
    | products => exact B.commits_of pad Lv p z π x hz hp
    | linear pt =>
      exact B.commitsLin_of Pub ht.degree (nonzeroEmb K) pt (nonzeroEmb_ne_zero K) pad Lv p z π
        x hz hp

/-- **The sizes of the batch at the terminal `t`**: `movesAt t n` moves, one linear row and
`quadsAt t m` product triples. -/
def sizeAt (t : BatchTerminal) (ht : t.Fits B.D)
    (pad : PadIdxAt t B.D B.w B.n B.k B.Cell → ι) (Lv : Level K ι V) :
    Part.Size (B.ipAt Pub t ht pad Lv) where
  moves := movesAt t B.n
  n_eq := by
    cases t with
    | products =>
      change 1 + (1 + (1 + (IOP.roundLength B.n + (1 + (1 + 0))))) = 2 * B.n + 5
      rw [IOP.roundLength_eq]
      omega
    | linear _ => exact Linear.lengthLin_eq _ _
  lin := 1
  card_lin := by
    cases t
    · exact Fintype.card_unit
    · exact Fintype.card_unit
  quads := quadsAt t B.m
  card_quads := by
    cases t
    · exact B.card_cell
    · exact Fintype.card_empty

end AffineBatch

namespace MergedAffineBatch

variable {K Pub V : Type} [Field K] (B : MergedAffineBatch K Pub V) {ι : Type} [Fintype ι]
  [Fintype K] [DecidableEq K]

/-- **The merged batch with `(γ, ρ)` in one verifier message as a part** (`fusedIp`): the merged
batch on the logical assignment and the pads' products (`Sat`), the errors `fusedError`, charged
their sum for the largest error and for the sum. A merged batch has only the product terminal. -/
noncomputable def fusedPart (e : B.Pad → ι) (Lv : Level K ι V) :
    Part (B.fusedIp Pub e Lv) Lv.view where
  sat := B.Sat e Lv
  error := B.fusedError
  sound := B.fusedSound e Lv
  charges := pair (∑ i, B.fusedError i) (∑ i, B.fusedError i)
  bounds := bounds_pair_sum B.fusedError

/-- **How the cells commit the honest merged batch with `(γ, ρ)` in one verifier message**: the pad
cells hold the honest pad values (`padValue`), and the operands of the logical assignment are the
honest assignment's (`fusedCommits_of`). -/
def fusedCommits (e : B.Pad → ι) (Lv : Level K ι V) : Part.Commits (B.fusedHonest Pub e Lv) e where
  padValue := B.padValue
  reads p z x := B.map.ops p (Lv.view x) = B.map.ops p z
  commits p z π x hz hp := B.fusedCommits_of e Lv p z π x hz hp

end MergedAffineBatch

end GordieHowe.BatchedZerocheck
