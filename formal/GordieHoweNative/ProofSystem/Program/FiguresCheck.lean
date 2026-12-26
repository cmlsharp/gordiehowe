-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.ProofSystem.Program.ForkNums
public import GordieHoweNative.ProofSystem.Program.Figures
public import GordieHoweNative.ProofSystem.Program.OpeningFigures
public import GordieHoweNative.ProofSystem.GKR.SingleHand.Charges
public import GordieHoweNative.Language.ProofForms
public import GordieHoweNative.ProofSystem.Zerocheck.LinearTerminal.Charges
public import GordieHoweNative.ProofSystem.Zerocheck.CoordSumcheckCharges
public import GordieHoweNative.ProofSystem.RingSwitching.Frobenius.Charges
public import GordieHoweNative.Language.FieldNums
public import GordieHoweNative.Language.Realizations.Realized
public import GordieHoweNative.Language.RealizedProgram.Source

/-!
# GordieHowe: the figures' check on numbers

The figures' facts of a program (`RuntimeInputs.FiguresFacts`, Mathlib-side: the readers' test, the
domains' size bounds, the messages' bound, `ProgramFigures.Check` and the loads on the default
stream) read the ready data, the codecs and the readers only through numbers: every domain's
numbers (`ForkReader.DomainNums`), its tableau's (`TableauNums`), its field's element bytes, reader
load and grant, and the fields' sizes (`FieldNums`). Here they are tests on those numbers
(`FigCheck`); the equalities with the Mathlib-side figures are in
`GordieHowe/ProofSystem/Program/FiguresCheck.lean`.
-/

public section

namespace GordieHowe.RealizedProgram

open Export

namespace FigCheck

/-! ## Loads and the Chernoff test -/

/-- A load as numbers: draws and bytes per draw (`SPBCS.Load`). -/
abbrev LoadN := Nat × Nat

/-- `Load.nsmul`. -/
@[expose] def nsmulL (n : Nat) (L : LoadN) : LoadN := (n * L.1, L.2)

/-- `Load.max`. -/
@[expose] def maxL (L L' : LoadN) : LoadN := (max L.1 L'.1, max L.2 L'.2)

/-- `Load.add`. -/
@[expose] def addL (L L' : LoadN) : LoadN := (L.1 + L'.1, max L.2 L'.2)

/-- **The Chernoff test `2^-E` of a load on `N`-byte streams at the point `a / c`**
(`ChernoffOk`). -/
@[expose] def chernoffB (a c E N : Nat) (L : LoadN) : Bool :=
  decide (0 < c) && decide (c ≤ a) && decide (a ^ L.2 < 2 * c ^ L.2) &&
    decide (a ^ (L.2 * L.1) * c ^ (N + 1) * 2 ^ (E + 1) ≤ (2 * c ^ L.2 - a ^ L.2) ^ L.1 *
      a ^ (N + 1)) &&
    decide (L.1 * 2 ^ (E + 1) ≤ 2 ^ N)

/-- **The Chernoff test `2^-E` of every run of at most `M` runs of a load, each run on `N`-byte
streams extended by `g` bytes, at the point `a / c`** (`ChernoffRunOk`). -/
@[expose] def chernoffRunB (a c E N g M : Nat) (L : LoadN) : Bool :=
  chernoffB a c E N (nsmulL 0 L) &&
    decide (a ^ (L.2 * L.1) * c ^ g ≤ (2 * c ^ L.2 - a ^ L.2) ^ L.1 * a ^ g) &&
    decide (M * L.1 * 2 ^ (E + 1) ≤ 2 ^ N)

/-- The bits of `n` (`Nat.size`). -/
@[expose] def sizeN (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- The bytes of `n` (`Rejection.byteLen`). -/
@[expose] def byteLenN (n : Nat) : Nat := (sizeN n + 7) / 8

/-- The stream bytes the extended stream adds (`fsExtraBytes`). -/
@[expose] def extraBytes : Nat := 206848

/-- The largest rounds of a configuration (`Configurations.maxRounds`). -/
@[expose] def maxRoundsN : Nat := 20795

/-- `Export.hashBytes`. -/
@[expose] def hashBytesN (name : String) : Option Nat :=
  if name = "SHA-256" then some 32 else if name = "SHA-384" then some 48 else none

/-! ## The samplers -/

/-- `samplerOk`. -/
@[expose] def samplerOkB (rd : LoadN) (c : Nat) : Sampler → Bool
  | .full => true
  | .node _ => false
  | .fieldMinusTables (.range T) => decide (2 * (rd.1 + 1) * 3 ^ rd.1 * T ≤ c)
  | .fieldMinusTables (.packedRows _) => true
  | .fieldMinusTables (.union _ _) => true

/-- `samplerLoad`. -/
@[expose] def samplerLoadN (rd : LoadN) : Sampler → LoadN
  | .fieldMinusTables (.range _) => (rd.1 + 2, 2 * rd.2)
  | _ => rd

/-! ## Fractions -/

/-- `fracSum`. -/
@[expose] def fracSumN : List (Nat × Nat) → Nat × Nat
  | [] => (0, 1)
  | p :: L => (p.1 * (fracSumN L).2 + (fracSumN L).1 * p.2, p.2 * (fracSumN L).2)

/-- `dyadicCeil`. -/
@[expose] def dyadicCeilN (e : Nat) (p : Nat × Nat) : Nat := (p.1 * 2 ^ e + p.2 - 1) / p.2

/-! ## The program's challenges and phases -/

variable (ir : RealizedProgram)

/-- The challenges of phase `k + 1` (`chalList`). -/
@[expose] def chalsOf (k : Nat) : List Nat :=
  (List.range ir.challenges.length).filter fun j => (ir.challenge j).phase == k + 1

/-- `IsSourceChal`. -/
@[expose] def isSourceChal (j : Nat) : Bool :=
  decide (j < ir.challenges.length) && decide (1 ≤ (ir.challenge j).phase) &&
    decide ((ir.challenge j).phase ≤ ir.phases) && ir.chalIsSource j

/-- **The terms of phase `k + 1`'s figure** (`phaseTerms`) on fields of `cf f` elements: per
challenge, its source term and its realization terms, divided by `2^w` for the phase's grind bits
`w` (`phaseBits`). -/
@[expose] def phaseTermsN (cf : Nat → Nat) (src : Nat → Nat × Nat) (k : Nat) : List (Nat × Nat) :=
  ((chalsOf ir k).flatMap fun j =>
    (if isSourceChal ir j then [src j] else []) ++
      [(((ir.realErrorTerms j).map Prod.fst).sum, cf (ir.chalField j) - ir.tmaxOf j)]).map
    fun p => (p.1, p.2 * 2 ^ ir.phaseBits k)

/-- **The load of phase `k + 1`'s challenge round's reader** (`phaseLoad`) from its challenges'
largest load `L`: `L` once per challenge of the phase, and one draw of the test bytes
(`grindTestBytes`, `⌈w/8⌉`) per grind of the phase. -/
@[expose] def phaseLoadN (L : LoadN) (k : Nat) : LoadN :=
  (ir.phaseGrindList k).foldl (fun L g => addL (1, (g.bits + 7) / 8) L)
    (nsmulL (chalsOf ir k).length L)

/-- **Every phase's figure within `num / 2^e`, and well-formed ground phases**
(`PhaseErrorsOk`). -/
@[expose] def phaseErrorsB (cf : Nat → Nat) (src : Nat → Nat × Nat) (num e : Nat) : Bool :=
  (List.range ir.phases).all (fun k =>
    (phaseTermsN ir cf src k).all (fun p => decide (0 < p.2)) &&
      decide ((fracSumN (phaseTermsN ir cf src k)).1 * 2 ^ e ≤
        num * (fracSumN (phaseTermsN ir cf src k)).2)) && decide ir.GrindsOk

/-- **The largest load of a challenge** (`stdChalLoad`) at the fields' reader loads `rdl`. -/
@[expose] def chalLoadN (rdl : Nat → LoadN) : LoadN :=
  ((List.range ir.challenges.length).map fun j =>
      nsmulL (ir.challenge j).size (samplerLoadN (rdl (ir.chalField j)) (ir.challenge j).sampler)).foldr
    maxL (0, 0)

/-- **The readers' test** (`ReadersOk`) at the fields' reader loads and sizes. -/
@[expose] def readersB (rdl : Nat → LoadN) (cf : Nat → Nat) : Bool :=
  (List.range ir.challenges.length).all fun j =>
    samplerOkB (rdl (ir.chalField j)) (cf (ir.chalField j)) (ir.challenge j).sampler

/-- **The bytes of phase `k + 1`'s message** (`msgB`) at the fields' element bytes `fb`. -/
@[expose] def msgN [r : PReader] (fb : Nat → Nat) (k : Nat) : Nat :=
  9 + ((List.range r.nValues).map fun v =>
    if decide (PReader.IsLate ir v) && (r.value v).phase - 1 == k then
      9 + (r.value v).size * fb (ir.valueField v)
    else 0).sum +
  (ir.rangeMessages.map fun m =>
    if decide (1 ≤ m.phase ∧ m.phase ≤ ir.phases) && m.phase - 1 == k then 9 + m.size * m.bytes
    else 0).sum

/-! ## A domain's figures -/

/-- **A domain's numbers for the figures**: its forked proof's (`ForkReader.DomainNums`) and grants
(`ForkGrants`), its opening test's (`OpeningFig`), its field's element bytes, reader load and grant and size, its largest array and read,
and its reads besides its first combination. -/
structure DomainFig where
  N : ForkReader.DomainNums
  fig : OpeningFig
  fb : Nat
  load : LoadN
  grant : Nat
  grants : ForkGrants
  q : Nat
  Mx : Nat
  Lmax : Nat
  Lr : Nat

/-- **The column point's load** (`OpeningFig.columnLoad`): Ligero's queried leaves' draws of the
leaves' bytes; the evaluation test's draw of the column point's test bytes, then its opened
columns' draws (`PolyTest.Eval.columnLoad`). -/
@[expose] def columnLoadN : OpeningFig → LoadN
  | .ligero t => ((OpeningFig.ligero t).queries, byteLenN (OpeningFig.ligero t).leaves)
  | .eval n => (1 + n.t * 1, max n.testBytes (byteLenN n.N))

namespace DomainFig

variable (x : DomainFig)

/-- `forkRoundsAt`: every covered batch's moves at its terminal (`BatchedZerocheck.movesAt`;
a merged batch's `2 n + 5`; `8` more on bits), every circuit's GKR moves' bound at the domain's
GKR form (`GkrForm.movesWithin`), the join's, the Frobenius response's moves (`frobRows`) and the
opening test's proof phase. -/
@[expose] def rounds : Nat :=
  (x.N.batches.map fun b =>
      (if b.merged then 2 * b.rounds + 5
        else BatchedZerocheck.movesAt b.terminal b.degree b.rounds) +
        (if b.bits then 8 else 0)).sum +
    (x.N.circuits.map fun c => x.N.gkr.movesWithin c.1 c.2).sum +
    (2 * x.N.degrees.length + x.N.frobRows + x.fig.nProof)

/-- The branches: one per covered batch, then GKR (`nBranch`). -/
@[expose] def branches : Nat := x.N.batches.length + 1

/-- `ForkNumbers.leafBytes`. -/
@[expose] def leafBytes : Nat := x.fig.leafBytesWithin x.fb x.Lmax

/-- **A covered batch's phase error's numerator** (`batchNum`, `mergedNum`, `+ 8` on bits). -/
@[expose] def batchNumN (b : ForkReader.BatchNums) : Nat :=
  b.rounds + b.degree * (b.width - 1) + (b.degree + 1) * b.rounds + 1 +
    (if b.merged then b.parts - 1 else 0) + (if b.bits then 2 * 4 else 0)

/-- `batchesNum`: every merged batch's numerator, every other batch's at its terminal
(`BatchTerminal.num`). -/
@[expose] def batchesNum : Nat :=
  (x.N.batches.map fun b => if b.merged then batchNumN b else b.terminal.num (batchNumN b)).sum

/-- `gkrWidth`. -/
@[expose] def gkrWidth : Nat := (x.N.circuits.map (·.1)).foldr max 0

/-- `GKR.CircuitBudget.shapeBudget` of a circuit's width bound and layers. -/
@[expose] def shapeBudgetN (c : Nat × Nat) : Nat := 2 * c.1 + (2 + 5 * c.1) * c.2 + 1

open GordieHowe.IOP in
/-- **GKR's fractions at the form `g` at the circuits' shape bounds** (`gkrShapeFracs`): at the
two-hand GKR a round's `max 3 (2 · gkrWidth)` and the shape budgets over `q`; at the single-hand
GKR each circuit's at its layers, each of input dimension its width bound
(`GKR.SingleHand.fracsOfShape`, nonzero terminal challenges). -/
@[expose] def gkrFracs : GkrForm → PartCharges Frac
  | .twoHand => .pair ⟨max 3 (2 * x.gkrWidth), x.q⟩ ⟨(x.N.circuits.map shapeBudgetN).sum, x.q⟩
  | .singleHand => .join (x.N.circuits.map fun c =>
      GKR.SingleHand.fracsOfShape x.q (x.q - 1) c.1 c.2)

open GordieHowe.IOP in
/-- **A covered batch's fractions at the linear terminal** with its zerocheck point in the form
`pt` (`cbFracs`; `sbFracs` on bits, with the bit rounds' `coordSumcheckFracs`), the terminal
challenges nonzero. -/
@[expose] def batchLinFracs (b : ForkReader.BatchNums) (pt : BatchPoint) : PartCharges Frac :=
  bif b.bits then
    (BatchedZerocheck.Linear.fracsLin x.q (x.q - 1) b.degree b.width b.rounds pt).append
      (FieldProof.MaskedReduction.coordSumcheckFracs x.q 4)
  else BatchedZerocheck.Linear.fracsLin x.q (x.q - 1) b.degree b.width b.rounds pt

open GordieHowe.IOP in
/-- **The covered batches' fractions** (`batchFracsOf`): the batches charged together, then each
unmerged covered batch's own entries at its terminal (`BatchTerminal.shareFracs`). -/
@[expose] def batchFracs : List (PartCharges Frac) :=
  .pair ⟨x.batchesNum, x.q⟩ ⟨x.batchesNum, x.q⟩ ::
    x.N.batches.flatMap fun b => bif b.merged then [] else b.terminal.shareFracs (x.batchLinFracs b)

open GordieHowe.IOP in
/-- **The parts' fractions** (`FieldReady.partFracsAt` at GKR's fractions at the circuits' shape
bounds at the domain's GKR form): the opening test's commit rounds' fraction and proof phase's at
the arm's prefix cells (`OpeningFig.commitFrac`, `OpeningFig.proofFracs`, `DomainNums.npArm`), the
covered batches' (`batchFracs`), GKR's (`gkrFracs` at `N.gkr`), the combinations, and the
Frobenius response's where the domain has it (`Frobenius.fracs`). -/
@[expose] def partFracs : List (PartCharges Frac) :=
  [.diag [x.fig.commitFrac x.q], x.fig.proofFracs x.q x.N.npArm] ++ x.batchFracs ++
    [x.gkrFracs x.N.gkr, .pair ⟨x.N.degrees.length, x.q⟩ ⟨x.N.degrees.length, x.q⟩] ++
    bif x.N.frob then [Frobenius.fracs x.q] else []

/-- **The round charges as fractions** (`FieldReady.chargeFracs`): the parts' for the largest
error. -/
@[expose] def chargeFracs : List IOP.Frac := IOP.PartCharges.maxOf x.partFracs

/-- **The summed round charges as fractions** (`FieldReady.sumFracs`): the parts' for the summed
errors. -/
@[expose] def sumFracs : List IOP.Frac := IOP.PartCharges.sumOf x.partFracs

/-- **The round charges within `num / 2^e`** (`FieldRoundsOk`): Ligero's numbers at the mask
test, every fraction of `chargeFracs` within `num / 2^e`. -/
@[expose] def fieldRoundsB (num e : Nat) : Bool :=
  x.fig.split && x.chargeFracs.all fun f => decide (f.num * 2 ^ e ≤ num * f.den)

/-- **The domain's load figure at `L` reads** (`FieldReady.loadFig`): `L` field elements, the
column point's load (`columnLoadN`), the first round's reader (`OpeningFig.firstLoad`), and
the nonzero reader's where some reader reads it (`DomainNums.readsNonzero`), one draw and one byte
more than the field reader's (`FieldProof.nonzeroReader_load`). -/
@[expose] def loadFig (L : Nat) : LoadN :=
  maxL (maxL (maxL (nsmulL L x.load) (columnLoadN x.fig))
    (x.fig.firstLoad x.load)) (bif x.N.readsNonzero then (x.load.1 + 1, x.load.2 + 1) else (0, 0))

/-- `restGood` at the Chernoff point `a / c`, the exponent `E` and the digest length `k`. -/
@[expose] def restGoodB (a c E k : Nat) : Bool :=
  chernoffB a c E (k + extraBytes) (x.loadFig x.Lr)

/-- `stageGood`, including the first combination's stream grant. -/
@[expose] def stageGoodB (a c E k : Nat) : Bool :=
  chernoffB a c E (k + extraBytes + x.grants.stage 0) (nsmulL x.N.claims x.load)

/-- `branchGood`: every GKR weights point, up to the weights at the domain's GKR width
(`GkrForm.weightsWithin`), on its stream extended by four bytes per field element byte. -/
@[expose] def branchGoodB (a c E k : Nat) : Bool :=
  chernoffRunB a c E (k + extraBytes) (4 * x.fb) (x.N.gkr.weightsWithin x.gkrWidth) x.load

/-- `DefaultLoadsOk` at one domain. -/
@[expose] def defaultGoodB (a c E k : Nat) : Bool :=
  chernoffB a c E (k + extraBytes) (x.loadFig x.Lmax) &&
    decide (x.N.gkr.weightsWithin x.gkrWidth ≤ x.Lmax)

end DomainFig

/-! ## The program's figures -/

variable (ds : List DomainFig)

/-- `forkRoundsTotal`. -/
@[expose] def roundsTotal : Nat := 1 + (2 * ds.length + 2 * ir.phases) + (ds.map (·.rounds)).sum

/-- `figLeaves`. -/
@[expose] def leaves : Nat := (ds.map (·.fig.leaves)).foldr max 0

/-- `figQueries`. -/
@[expose] def queries : Nat := (ds.map (·.fig.queries)).sum

/-- `figKq`. -/
@[expose] def kqN : Nat :=
  2 * roundsTotal ir ds + (ds.map (·.branches)).sum + queries ds * (1 + Nat.log2 (2 * leaves ds))

/-- `figPos`. -/
@[expose] def posN : Nat := (ds.map (·.fig.leaves)).sum

/-- **The largest round error**, in units of `2^-e`, rounded up. -/
@[expose] def errorMaxN (cf : Nat → Nat) (src : Nat → Nat × Nat) (e : Nat) : Nat :=
  max ((ds.map fun x => (x.chargeFracs.foldr
      (fun f m => max (dyadicCeilN e (f.num, f.den)) m) 0)).foldr max 0)
    (((List.range ir.phases).map fun k =>
      dyadicCeilN e (fracSumN (phaseTermsN ir cf src k))).foldr max 0)

/-- **The summed round errors**, in units of `2^-e`, each term rounded up (`figErrorSum`): every
domain's summed round charges and every phase's error. -/
@[expose] def errorSumN (cf : Nat → Nat) (src : Nat → Nat × Nat) (e : Nat) : Nat :=
  (ds.map fun x => (x.sumFracs.map fun f => dyadicCeilN e (f.num, f.den)).sum).sum +
    ((List.range ir.phases).map fun k => dyadicCeilN e (fracSumN (phaseTermsN ir cf src k))).sum

/-- **The chain inputs of the grinding points** (`ProofSystem.fieldGrindSum` at `256^nb − 1`):
every ground phase's and every ground column point's nonce candidates past the first. -/
@[expose] def grindKeysN : Nat :=
  (ir.phaseGrinds.map fun g => 256 ^ g.nonceBytes - 1).sum +
    (ds.filterMap fun x => x.fig.columnGrind.map fun n => 256 ^ n.nb - 1).sum

/-- **The figures computed from the program's data and the figure choices `c`**, at the domains
`ds`, the plan's hash `hash` and the fields' sizes `cf`: the rounds (`roundsTotal`), the chain
inputs (the rounds and `grindKeysN`), leaves,
queried leaves, verifier queries (`kqN`), positions, the hash's digest length, the
largest round error (`errorMaxN` at the choices' source errors and exponent), the choices'
exponents and Chernoff point, whether every
domain's loads pass on the default stream (`DomainFig.defaultGoodB`, the decision that opens the
default-stream facts), and the program's seal form. A sealed program adds the seal leaf's round
(`SealForm.rounds`) and its
verifier queries (`SealForm.queries` at one tree per domain). -/
@[expose] def figuresOf (hash : String) (cf : Nat → Nat) (c : FigureChoices) : ProgramFigures where
  rounds := roundsTotal ir ds + ir.sealing.rounds
  keys := roundsTotal ir ds + ir.sealing.rounds + grindKeysN ir ds
  N := leaves ds
  nq := queries ds
  kq := kqN ir ds + ir.sealing.queries ds.length
  pos := posN ds
  k := (hashBytesN hash).getD 0
  errorMax := errorMaxN ir ds cf c.src c.errorExp
  errorExp := c.errorExp
  chernoff := c.chernoff
  zNum := c.zNum
  zDen := c.zDen
  defaultLoads :=
    ds.all fun x => x.defaultGoodB c.zNum c.zDen c.chernoff ((hashBytesN hash).getD 0)
  sealing := ir.sealing

/-- **The figures' check** (`ProgramFigures.Check`, `FitsOk`, the messages' bound and
`ReadersOk`) on the numbers: the domains `ds`, the plan's hash `hash`, the fields' reader
loads `rdl`, sizes `cf` and element widths in bytes `fb`, the figures `G` and the figure choices
`c`. The figures are the computed ones (`figuresOf`), so their flag `defaultLoads` is the
default-stream decision, which the check records and does not require; the choices name one
source error per challenge. The grants are unrestricted: the transcript's largest grant is
`fieldForkGrant` at them (`RuntimeInputs.grantMax`). The field readers grant none by the registry
(`ProgramData.fieldReader_grant_zero`), so the check does not test it. The rounds and the verifier's
queries are the program's sealing form's (`figuresOf`), as `ProgramFigures.Check` states them. -/
@[expose] def figuresB [PReader] (hash : String) (rdl : Nat → LoadN) (cf : Nat → Nat)
    (fb : Nat → Nat) (G : ProgramFigures) (c : FigureChoices) : Bool :=
  readersB ir rdl cf &&
  ds.all (fun x => x.N.fitsB x.fig x.fb x.Mx x.Lmax) &&
  (List.range ir.phases).all (fun k => decide (msgN ir fb k ≤ 2 ^ 20)) &&
  decide (G = figuresOf ir ds hash cf c) &&
  c.sourceErrors.length == ir.challenges.length &&
  decide (G.kq ≤ 2 ^ 16) && hashBytesN hash == some G.k &&
  decide (0 < G.k) && decide (G.k ≤ 2 ^ 10) &&
  decide (ds.length ≤ 2 ^ 8) && ds.all (fun x => decide (x.branches ≤ 2 ^ 8)) &&
  ds.all (fun x => decide (x.leafBytes ≤ 2 ^ 40)) && decide (roundsTotal ir ds ≤ maxRoundsN) &&
  ds.all (fun x => x.N.restB x.fig x.Lr) &&
  ds.all (fun x => x.restGoodB G.zNum G.zDen G.chernoff G.k) &&
  ds.all (fun x => x.stageGoodB G.zNum G.zDen G.chernoff G.k) &&
  ds.all (fun x => x.branchGoodB G.zNum G.zDen G.chernoff G.k) &&
  (List.range ir.phases).all (fun k =>
    chernoffB G.zNum G.zDen G.chernoff (G.k + extraBytes) (phaseLoadN ir (chalLoadN ir rdl) k)) &&
  ds.all (fun x => x.fieldRoundsB G.errorMax G.errorExp) &&
  phaseErrorsB ir cf c.src G.errorMax G.errorExp

end FigCheck

end GordieHowe.RealizedProgram
