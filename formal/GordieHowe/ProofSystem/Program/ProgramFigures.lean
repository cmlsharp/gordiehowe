-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.ForkFigures
public import GordieHowe.ProofSystem.Program.Errors
public import GordieHoweNative.ProofSystem.Program.Figures

@[expose] public section

/-!
# GordieHowe: the figures of a program, as functions of its ready data, and their check

A configuration on spBCS states its figures (rounds, leaves, queries, verifier queries,
positions, the digest length, the largest round error and the Chernoff exponent of the loads) as
numerals. Each figure is a function of the program's ready data (`GordieHowe.RealizedProgram.FieldReady`:
the plan's Ligero numbers, the program's circuits and batches and the fields' packing facts),
stated once here; one decidable check per program (`GordieHowe.RealizedProgram.ProgramFigures.Check`),
the part `figuresPartB` of the program's check, ties the numerals to the functions, and its
consequences are the facts a configuration reads (the program's generated `Certified`).

* **The domains' round charges** (`FieldRoundsOk`, `FieldRoundsLeOf.of_ok`): every round charge
  of a domain as a fraction of naturals within `num / 2^e`, the fractions those of its parts with
  GKR's at its circuits' shape bounds (`FieldReady.partFracsAt`, `gkrShapeFracs`).
* **The Chernoff test as numbers** (`ChernoffOk`, `ChernoffOk.passes`).
* **The figures** (`figRounds`, `figLeaves`, `figQueries`, `figKq`, `figPos`).
* **The check** (`ProgramFigures.Check`) and its consequences: the composite's figures
  (`Check.figures`, `Check.figuresWith`), the domains' round charges (`Check.fieldRoundsLe`), the
  phases' errors (`Check.phaseError_le`), the transcript's facts (`Check.transcript_bounds`,
  `Check.transcriptWith_bounds`) and its loads at their grants (`Check.loadsGranted`,
  `Check.loadsGrantedWith`), or on the default stream at any grants (`DefaultLoadsOk`,
  `Check.loads`, `Check.loadsWith`).
-/

namespace GordieHowe.RealizedProgram

open Export ProofSystem.PhaseLayout IOP GordieHowe.QROM GordieHowe.SPBCS SPBCS.Configurations
open scoped NNReal

/-! ## The fields' sizes -/

/-- **The size of field `f` by its specification**: `characteristic ^ degree`, the Lean field's
size under the interpretation's model (`FieldInterp.Model.card`). -/
def Interp.specCard (I : Interp) (f : ℕ) : ℕ :=
  (I f).spec.characteristic ^ (I f).spec.degree

/-! ## The round charges of one domain as fractions -/

section Domain

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams} (R : ir.FieldReady I d P)

/-- **The round charges of domain `d` as fractions** on a field of `q` elements: its parts'
fractions for the largest error (`FieldReady.partFracsAt` at GKR's fractions at its form at its
circuits' shape bounds, `gkrShapeFracs`, which read no circuit source, at whether it has the
Frobenius response). -/
def FieldReady.chargeFracs (q : ℕ) : List Frac :=
  PartCharges.maxOf
    (R.partFracsAt (ir.gkrShapeFracs d q R.forms.gkr) q
    (frobB R.forms.commitment R.Pk.p R.forms.chain))

/-- **The summed round charges of domain `d` as fractions** on a field of `q` elements: its parts'
fractions for the summed errors (`FieldReady.partFracsAt` as in `FieldReady.chargeFracs`). -/
def FieldReady.sumFracs (q : ℕ) : List Frac :=
  PartCharges.sumOf
    (R.partFracsAt (ir.gkrShapeFracs d q R.forms.gkr) q
    (frobB R.forms.commitment R.Pk.p R.forms.chain))

/-- **Every round charge of domain `d` within `num / 2^e`, as numbers**, on a field of `q`
elements: Ligero's numbers at the mask test (`OpeningFig.split`) and every fraction of
`FieldReady.chargeFracs` within `num / 2^e`. -/
structure FieldRoundsOk (q num e : ℕ) : Prop where
  /-- Ligero's numbers are at the mask test. -/
  split : R.cert.fig.split = true
  /-- Every fraction for the largest error is within `num / 2^e`. -/
  fracs : ∀ f ∈ R.chargeFracs q, f.num * 2 ^ e ≤ num * f.den

/-- `FieldRoundsOk` as one conjunction, for its decision. -/
theorem fieldRoundsOk_iff (q num e : ℕ) :
    FieldRoundsOk R q num e ↔ R.cert.fig.split = true ∧
      ∀ f ∈ R.chargeFracs q, f.num * 2 ^ e ≤ num * f.den :=
  ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

instance FieldRoundsOk.decidable (q num e : ℕ) : Decidable (FieldRoundsOk R q num e) :=
  decidable_of_iff _ (fieldRoundsOk_iff R q num e).symm

variable {R} in
/-- **The round charges of domain `d` from their fractions**: on a field of `q` elements, the
checks `FieldRoundsOk` give every charge within `num / 2^e` at every circuit source with the
circuits' shapes `T` (`FieldRoundsLeOf.of_fracs`, `FieldReady.partFracsOf_sublist`). -/
theorem FieldRoundsLeOf.of_ok (cs : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c)
    (T : ir.CircuitsEnforce I cs) {q num e : ℕ} (hK : Fintype.card (I (ir.domainField d)).K = q)
    (h : FieldRoundsOk R q num e) (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) :
    ir.FieldRoundsLeOf cs R b hb ((num : ℝ≥0) / 2 ^ e) := by
  subst hb
  exact FieldRoundsLeOf.of_fracs cs R hK h.split _ rfl fun f hf =>
    h.fracs f ((PartCharges.maxOf_sublist (R.partFracsOf_sublist cs T q _)).subset hf)

end Domain

/-! ## The Chernoff test as numbers -/

/-- **The Chernoff test `2^-E` of a load `⟨D, b⟩` on `N`-byte streams at the point `a / c`, as
numbers** (the hypotheses of `passesChernoff_of_nat_at`). -/
def ChernoffOk (a c E N : ℕ) (L : Load) : Prop :=
  0 < c ∧ c ≤ a ∧ a ^ L.bytes < 2 * c ^ L.bytes ∧
    a ^ (L.bytes * L.draws) * c ^ (N + 1) * 2 ^ (E + 1) ≤
      (2 * c ^ L.bytes - a ^ L.bytes) ^ L.draws * a ^ (N + 1) ∧
    L.draws * 2 ^ (E + 1) ≤ 2 ^ N

instance (a c E N : ℕ) (L : Load) : Decidable (ChernoffOk a c E N L) := by
  unfold ChernoffOk
  infer_instance

/-- **A load passing the numeric Chernoff test passes it** (`passesChernoff_of_nat_at`). -/
theorem ChernoffOk.passes {a c E N : ℕ} {L : Load} (h : ChernoffOk a c E N L) :
    PassesChernoff ((a : ℝ) / c) ((1 / 2) ^ E) N L :=
  passesChernoff_of_nat_at E (b := L.bytes) (D := L.draws) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **The Chernoff test `2^-E` of a load `⟨D, b⟩` repeated `m ≤ M` times on `N + m·g`-byte
streams, at the point `a / c`, as numbers**: the test of no draw on `N`-byte streams, one run's `D`
draws of `b` bytes cost at most what its `g` bytes give
(`a^(b D) c^g ≤ (2 c^b − a^b)^D a^g`), and `M` runs' draws within the attempt bound `N`
(`ChernoffRunOk.chernoffOk`). -/
def ChernoffRunOk (a c E N g M : ℕ) (L : Load) : Prop :=
  ChernoffOk a c E N (L.nsmul 0) ∧
    a ^ (L.bytes * L.draws) * c ^ g ≤ (2 * c ^ L.bytes - a ^ L.bytes) ^ L.draws * a ^ g ∧
    M * L.draws * 2 ^ (E + 1) ≤ 2 ^ N

instance (a c E N g M : ℕ) (L : Load) : Decidable (ChernoffRunOk a c E N g M L) := by
  unfold ChernoffRunOk
  infer_instance

/-- **Every run count up to `M` passes the numeric Chernoff test** on its extended stream: the
per-run ratio `a^(b D) c^g / ((2 c^b − a^b)^D a^g)` is at most one and the zero-draw test
passes. -/
theorem ChernoffRunOk.chernoffOk {a c E N g M : ℕ} {L : Load} (h : ChernoffRunOk a c E N g M L)
    {m : ℕ} (hm : m ≤ M) : ChernoffOk a c E (N + m * g) (L.nsmul m) := by
  obtain ⟨⟨h1, h2, h3, h4, -⟩, hr, h5⟩ := h
  simp only [Load.nsmul, zero_mul, mul_zero, pow_zero, one_mul] at h1 h2 h3 h4
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [Load.nsmul]
    have hl : a ^ (L.bytes * (m * L.draws)) * c ^ (N + m * g + 1) * 2 ^ (E + 1) =
        (a ^ (L.bytes * L.draws) * c ^ g) ^ m * (c ^ (N + 1) * 2 ^ (E + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring
    have hr' : (2 * c ^ L.bytes - a ^ L.bytes) ^ (m * L.draws) * a ^ (N + m * g + 1) =
        ((2 * c ^ L.bytes - a ^ L.bytes) ^ L.draws * a ^ g) ^ m * a ^ (N + 1) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring
    rw [hl, hr']
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hr m) h4
  · simp only [Load.nsmul]
    calc m * L.draws * 2 ^ (E + 1) ≤ M * L.draws * 2 ^ (E + 1) := by gcongr
      _ ≤ 2 ^ N := h5
      _ ≤ 2 ^ (N + m * g) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)

/-! ## The largest load of the challenges' readers -/

section ChalLoad

variable {ir : RealizedProgram} {I : Interp}

variable (ir) in
/-- **The largest load of the challenges' readers** at the fields' reader loads `rdl`: the largest
draws and the largest bytes of every challenge's sampler load (`samplerLoad`) repeated `size`
times. -/
def stdChalLoad (rdl : ℕ → Load) : Load :=
  ⟨Finset.univ.sup fun j : Fin ir.challenges.length =>
      ((samplerLoad (rdl (ir.chalField j)) (ir.challenge j).sampler).nsmul (ir.challenge j).size).draws,
    Finset.univ.sup fun j : Fin ir.challenges.length =>
      ((samplerLoad (rdl (ir.chalField j)) (ir.challenge j).sampler).nsmul (ir.challenge j).size).bytes⟩

/-- **Every challenge's draws are within `stdChalLoad`** at the readers `stdReaders`
(`chalLoad_stdReaders_le`). -/
theorem chalLoad_stdReaders_le_std (rd : ∀ f, CReader (I f).K) {cf : ℕ → ℕ}
    (hcard : ∀ f, Fintype.card (I f).K = cf f) (h : ir.ReadersOk (fun f => (rd f).load) cf)
    (k : Fin ir.phases) (j : ir.ChalAt k) :
    ir.chalLoad (stdReaders rd hcard h) j.1 ≤ ir.stdChalLoad fun f => (rd f).load :=
  chalLoad_stdReaders_le rd hcard h (fun j =>
    ⟨Finset.le_sup (f := fun j : Fin ir.challenges.length =>
        ((samplerLoad (rd (ir.chalField j)).load (ir.challenge j).sampler).nsmul
          (ir.challenge j).size).draws) (Finset.mem_univ j),
      Finset.le_sup (f := fun j : Fin ir.challenges.length =>
        ((samplerLoad (rd (ir.chalField j)).load (ir.challenge j).sampler).nsmul
          (ir.challenge j).size).bytes) (Finset.mem_univ j)⟩) k j

variable (ir) in
/-- **The load of phase `k + 1`'s challenge round's reader** (`FigCheck.phaseLoadN`) from its
challenges' largest load `L`: `L` once per challenge of the phase (`appReaders_allLoads`), and one
draw of the test bytes (`IOP.grindTestBytes`, `⌈w/8⌉`) per grind of the phase (`phaseGrindList`).
The C++ grinds the phase's challenge round, the test bytes read before the challenges
(`lib/random/transcript.h:157-184`, `:400-408`). -/
def phaseLoad (L : Load) (k : Fin ir.phases) : Load :=
  (ir.phaseGrindList k).foldl (fun L g => Load.add ⟨1, IOP.grindTestBytes g.bits⟩ L)
    (L.nsmul (ir.chalList k).length)

/-- **A run of grinds' test draws is at least its start, with each grind's draw added.** -/
theorem le_foldl_grind (l : List Export.PhaseGrind) (L : Load) :
    L ≤ l.foldl (fun L g => Load.add ⟨1, IOP.grindTestBytes g.bits⟩ L) L ∧
      ∀ g ∈ l, Load.add ⟨1, IOP.grindTestBytes g.bits⟩ L ≤
        l.foldl (fun L g => Load.add ⟨1, IOP.grindTestBytes g.bits⟩ L) L := by
  have hle : ∀ (x L : Load), L ≤ Load.add x L := fun x L =>
    ⟨Nat.le_add_left _ _, le_max_right _ _⟩
  have hmono : ∀ (x : Load) {L L' : Load}, L ≤ L' → Load.add x L ≤ Load.add x L' :=
    fun x _ _ h => ⟨Nat.add_le_add_left h.draws _, max_le_max le_rfl h.bytes⟩
  induction l generalizing L with
  | nil => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := ih (Load.add ⟨1, IOP.grindTestBytes g.bits⟩ L)
    refine ⟨(hle _ L).trans h1, fun g' hg' => ?_⟩
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact h1
    · exact (hmono _ (hle _ L)).trans (h2 g' hg')

/-- **The phase's challenges' load is within the phase's load.** -/
theorem nsmul_le_phaseLoad (L : Load) (k : Fin ir.phases) :
    L.nsmul (ir.chalList k).length ≤ ir.phaseLoad L k :=
  (le_foldl_grind _ _).1

/-- **At a grind of the phase, the phase's challenges' load after one draw of its test bytes is
within the phase's load.** -/
theorem add_le_phaseLoad (L : Load) (k : Fin ir.phases) {g : Export.PhaseGrind}
    (hg : g ∈ ir.phaseGrindList k) :
    Load.add ⟨1, IOP.grindTestBytes g.bits⟩ (L.nsmul (ir.chalList k).length) ≤
      ir.phaseLoad L k :=
  (le_foldl_grind _ _).2 g hg

/-- **A ground phase's challenge round reads its test bytes and then the phase's challenges**:
the phases' readers' load at the challenge round `2 (p - 1)` of a ground phase `p`, after one draw
of its test bytes, is within the phase's load (`phaseLoad`, `PhaseLayout.readers`), when the
ground phases are well formed (`GrindsOk`). -/
theorem add_appReaders_le_phaseLoad (hg : ir.GrindsOk) (rd : SamplerReaders I ir) (L : Load)
    (hL : ∀ k (j : ir.ChalAt k), ir.chalLoad rd j.1 ≤ L) {p : Export.PhaseGrind}
    (hp : p ∈ ir.phaseGrinds) (j : (ir.layout I).spec.ChallengeIdx)
    (hj : (j.1 : ℕ) = 2 * (p.phase - 1)) :
    Load.add ⟨1, IOP.grindTestBytes p.bits⟩ ((ir.appReaders rd (fun _ => L) hL) j).load ≤
      ir.phaseLoad L (roundPhase j.1) := by
  have h1 := (hg.2 p hp).1
  have hk : ((roundPhase j.1 : Fin ir.phases) : ℕ) + 1 = p.phase := by
    simp only [roundPhase]
    omega
  have hmem : p ∈ ir.phaseGrindList (roundPhase j.1) :=
    List.mem_filter.2 ⟨hp, beq_iff_eq.2 hk.symm⟩
  rw [appReaders, ProofSystem.PhaseLayout.readers, CReader.cast_load]
  exact add_le_phaseLoad L _ hmem

end ChalLoad

/-! ## The figures of the composite -/

section Figures

variable {ir : RealizedProgram} {I : Interp} {P : ProofParams}
  (R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P)

/-- **The rounds of the composite** (`forkRoundsTotal`): the commitment round, two commit rounds
per domain, two rounds per phase, and every domain's branches and join at the circuits' shapes. -/
def figRounds : ℕ := forkRoundsTotal R

/-- **The chain inputs of the grinding points** (`ProofSystem.fieldGrindSum` at `256^nb − 1`):
every ground phase's and every ground column point's nonce candidates past the first. -/
def figGrindKeys : ℕ := ProofSystem.fieldGrindSum R fun _ nb => 256 ^ nb - 1

/-- **The leaves of the largest tree**: the largest leaf count of the domains' opening tests
(`OpeningFig.leaves`: Ligero's code length `N`, the evaluation test's `N`). -/
def figLeaves : ℕ := Finset.univ.sup fun d : Fin ir.domains.length => (R d).cert.fig.leaves

/-- **The queried leaves**: the domains' opened columns (`OpeningFig.queries`). -/
def figQueries : ℕ := ∑ d, (R d).cert.fig.queries

/-- **The verifier's queries on accepting runs**: two per round, one per branch and
`1 + log₂ (2N)` per queried leaf (`Configuration.GrantedFacts.kq_ge`). -/
def figKq : ℕ :=
  2 * figRounds R + ∑ d : Fin ir.domains.length, ir.nBranch d (R d).Pk +
    figQueries R * (1 + Nat.log 2 (2 * figLeaves R))

/-- **The positions**: the leaves of all trees. -/
def figPos : ℕ := ∑ d, (R d).cert.fig.leaves

/-- **The figures at their functions satisfy `FiguresOk`.** -/
theorem figuresOk_fig :
    FiguresOk R (figRounds R) (figLeaves R) (figQueries R) (figKq R) (figPos R) :=
  ⟨le_rfl, fun d => Finset.le_sup (f := fun d : Fin ir.domains.length => (R d).cert.fig.leaves)
    (Finset.mem_univ d), le_rfl, le_rfl, rfl⟩

/-- **The figures with the seal's rounds and queries added satisfy `FiguresOk`**: the seal adds
`s.rounds` rounds and `s.queries m` verifier queries, at least two per added round
(`SealForm.two_mul_rounds_le_queries`). -/
theorem figuresOk_fig_add (s : SealForm) (m : ℕ) :
    FiguresOk R (figRounds R + s.rounds) (figLeaves R) (figQueries R) (figKq R + s.queries m)
      (figPos R) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := figuresOk_fig R
  have hs := s.two_mul_rounds_le_queries m
  refine ⟨h1.trans (Nat.le_add_right _ _), h2, h3, ?_, h5⟩
  unfold figKq at h4 ⊢
  omega

end Figures

/-! ## The largest round error -/

section ErrorMax

variable {ir : RealizedProgram} {I : Interp} {P : ProofParams}

/-- **A fraction `a / b` in units of `2^-e`, rounded up**: `⌈a · 2^e / b⌉`. -/
def dyadicCeil (e : ℕ) (p : ℕ × ℕ) : ℕ := (p.1 * 2 ^ e + p.2 - 1) / p.2

/-- **The largest round error in units of `2^-e`, rounded up**: the largest `dyadicCeil e` of every
domain's round charges (`FieldReady.chargeFracs`, on fields of their specifications' sizes) and of
every phase's error (`fracSum` of `phaseTerms`, the source challenges at `src`). -/
def figErrorMax (R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P)
    (src : ℕ → ℕ × ℕ) (e : ℕ) : ℕ :=
  max (Finset.univ.sup fun d : Fin ir.domains.length =>
      ((R d).chargeFracs (I.specCard (ir.domainField d))).foldr
        (fun f m => max (dyadicCeil e (f.num, f.den)) m) 0)
    (Finset.univ.sup fun k : Fin ir.phases => dyadicCeil e (fracSum (ir.phaseTerms I.specCard src k)))

/-- **A fraction is at most its dyadic ceiling**, as numbers: `a · 2^e ≤ ⌈a · 2^e / b⌉ · b` when
`b` is positive or `a` is zero. -/
theorem mul_two_pow_le_dyadicCeil_mul {a b e : ℕ} (h : 0 < b ∨ a = 0) :
    a * 2 ^ e ≤ dyadicCeil e (a, b) * b := by
  rcases h with hb | rfl
  · unfold dyadicCeil
    have h1 := Nat.div_add_mod (a * 2 ^ e + b - 1) b
    have h2 := Nat.mod_lt (a * 2 ^ e + b - 1) hb
    rw [mul_comm (_ / b)]
    generalize b * ((a * 2 ^ e + b - 1) / b) = M at h1 ⊢
    generalize a * 2 ^ e = A at h1 h2 ⊢
    omega
  · simp

/-- **The summed round errors in units of `2^-e`, rounded up term by term**: every domain's summed
round charges (`FieldReady.sumFracs`, on fields of their specifications' sizes) and every phase's
error (`fracSum` of `phaseTerms`, the source challenges at `src`), each rounded up. -/
def figErrorSum (R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P)
    (src : ℕ → ℕ × ℕ) (e : ℕ) : ℕ :=
  ∑ d : Fin ir.domains.length,
      (((R d).sumFracs (I.specCard (ir.domainField d))).map fun f => dyadicCeil e (f.num, f.den)).sum +
    ∑ k : Fin ir.phases, dyadicCeil e (fracSum (ir.phaseTerms I.specCard src k))

end ErrorMax

section SumDomain

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams} {R : ir.FieldReady I d P}

/-- **A fraction is at most its dyadic ceiling**: `num / den ≤ ⌈num · 2^e / den⌉ / 2^e`. -/
theorem _root_.GordieHowe.IOP.Frac.val_le_dyadicCeil (f : Frac) (e : ℕ) :
    f.val ≤ (dyadicCeil e (f.num, f.den) : ℝ≥0) / 2 ^ e := by
  rcases Nat.eq_zero_or_pos f.den with h0 | h0
  · rw [Frac.val, h0, Nat.cast_zero, div_zero]
    exact zero_le
  · exact Frac.val_le_dyadic (mul_two_pow_le_dyadicCeil_mul (.inl h0))

variable (R) in
/-- **The summed round charges of domain `d` within their fractions' dyadic ceilings**: on a field
of `q` elements, Ligero's numbers at the mask test, the bound `fieldSumBoundOf` on the summed round
errors is at most the sum of the dyadic ceilings (`dyadicCeil`) of the fractions of
`FieldReady.partFracsOf` for the summed errors (`FieldReady.partChargesOf_eq`). -/
theorem fieldSumBoundOf_le (cs : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) {q : ℕ}
    (hK : Fintype.card (I (ir.domainField d)).K = q) (hs : R.cert.fig.split = true) (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) (e : ℕ) :
    ir.fieldSumBoundOf I cs R b hb ≤
      (((PartCharges.sumOf (R.partFracsOf cs q b)).map fun f => dyadicCeil e (f.num, f.den)).sum :
        ℝ≥0) / 2 ^ e := by
  rw [fieldSumBoundOf, R.partChargesOf_eq cs hK hs b hb, PartCharges.sumOf_map]
  generalize PartCharges.sumOf (R.partFracsOf cs q b) = l
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (f.val_le_dyadicCeil e) ih

end SumDomain

/-! ## The figures of a program and their check -/

namespace ProgramFigures

variable {ir : RealizedProgram} {I : Interp} {P : ProofParams}
  {R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P}

/-- **The check of a program's figures** `F` at the numbers of its domains `Nm` (codecs, largest
arrays and reads, grants), the source challenges' error fractions `src`, the samplers' readers
`rd` with the challenges' largest load `chal`, the rest reads `Lr` of every domain besides its first
combination, and the transcript's largest grant `mg`:

* the figures are the functions of the ready data (`figRounds`, …, `figPos`), the rounds and the
  verifier's queries with the seal's added (`SealForm.rounds`, `SealForm.queries`), the digest
  length
  the plan's hash's (`Export.hashBytes`), the verifier's queries at most `2^16`, the digest length
  between `1` and `2^10`;
* the transcript's bounds (`ForkNumbers.BoundsOk`) and its largest grant;
* every load passes the Chernoff test `2^-chernoff` at the point `zNum / zDen` on its stream: every
  domain's reads at `Lr`, its first combination at its grant, the phases' challenges;
* every domain's round charges and every phase's error within `errorMax / 2^errorExp`, on fields
  of their specifications' sizes (`Interp.specCard`), and `errorMax` the largest of them rounded
  up (`figErrorMax`). -/
structure Check (F : ProgramFigures) (Nm : ForkNumbers R) (src : ℕ → ℕ × ℕ)
    (rd : SamplerReaders I ir) (chal : Load) (hL : ∀ k (j : ir.ChalAt k), ir.chalLoad rd j.1 ≤ chal)
    (Lr : Fin ir.domains.length → ℕ) (mg : ℕ) : Prop where
  /-- The rounds, the seal leaf's included (`SealForm.rounds`). -/
  rounds_eq : F.rounds = figRounds R + ir.sealing.rounds
  /-- The chain inputs: the rounds and the grinding points' (`figGrindKeys`). -/
  keys_eq : F.keys = F.rounds + figGrindKeys R
  /-- The leaves. -/
  leaves_eq : F.N = figLeaves R
  /-- The queried leaves. -/
  queries_eq : F.nq = figQueries R
  /-- The verifier's queries, the seal's included (`SealForm.queries` at one tree per domain). -/
  kq_eq : F.kq = figKq R + ir.sealing.queries ir.domains.length
  /-- The positions. -/
  pos_eq : F.pos = figPos R
  /-- At most `2^16` verifier queries. -/
  kq_le : F.kq ≤ 2 ^ 16
  /-- The digest length is the plan's hash's (`Export.hashBytes`). -/
  k_eq : Export.hashBytes P.hash = some F.k
  /-- The digest length is positive. -/
  k_pos : 0 < F.k
  /-- The digest length is at most `2^10`. -/
  k_le : F.k ≤ 2 ^ 10
  /-- The transcript's bounds. -/
  bounds : Nm.BoundsOk
  /-- The transcript's largest grant. -/
  grant : mg = ProofSystem.fieldForkGrant R Nm.grants (ir.appReaders rd (fun _ => chal) hL)
  /-- The rest reads of every domain. -/
  rest : ∀ d : Fin ir.domains.length, ForkRestNumbers (R d)
    (fun i => ir.gkrPadBound d i (R d).forms.gkr) (ir.circL d) (Lr d)
  /-- Every domain's reads at `Lr` pass on the default stream. -/
  restGood : ∀ d, ChernoffOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes) ((R d).loadFig (Lr d))
  /-- Every domain's first combination passes on its stream with its grant. -/
  stageGood : ∀ d : Fin ir.domains.length,
    ChernoffOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes + (Nm.grants d).stage 0)
      ((R d).cod.rd.load.nsmul (ir.claimCount (d := (d : ℕ)) (Pk := (R d).Pk)))
  /-- Every domain's GKR weights points pass on their streams with their grants, up to the
  weights at the domain's GKR width. -/
  branchGood : ∀ d : Fin ir.domains.length,
    ChernoffRunOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes) (4 * (R d).cod.fb)
      ((R d).forms.gkr.weightsWithin (ir.gkrWidth d)) (R d).cod.rd.load
  /-- The phases' challenge rounds pass on the default stream (`phaseLoad`). -/
  phaseGood : ∀ k : Fin ir.phases, ChernoffOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes)
    (ir.phaseLoad chal k)
  /-- Every domain's round charges. -/
  errors : ∀ d : Fin ir.domains.length,
    FieldRoundsOk (R d) (I.specCard (ir.domainField d)) F.errorMax F.errorExp
  /-- Every phase's error. -/
  phases : ir.PhaseErrorsOk I.specCard src F.errorMax F.errorExp
  /-- The bound is the largest round error rounded up. -/
  errorMax_eq : F.errorMax = figErrorMax R src F.errorExp

variable {F : ProgramFigures} {Nm : ForkNumbers R} {src : ℕ → ℕ × ℕ} {rd : SamplerReaders I ir}
  {chal : Load} {hL : ∀ k (j : ir.ChalAt k), ir.chalLoad rd j.1 ≤ chal}
  {Lr : Fin ir.domains.length → ℕ} {mg : ℕ}

variable (F Nm src rd chal hL Lr mg) in
/-- `Check` as one conjunction, for its decision. -/
theorem check_iff : Check F Nm src rd chal hL Lr mg ↔
    F.rounds = figRounds R + ir.sealing.rounds ∧ F.keys = F.rounds + figGrindKeys R ∧
      F.N = figLeaves R ∧ F.nq = figQueries R ∧
      F.kq = figKq R + ir.sealing.queries ir.domains.length ∧
      F.pos = figPos R ∧ F.kq ≤ 2 ^ 16 ∧
      Export.hashBytes P.hash = some F.k ∧ 0 < F.k ∧ F.k ≤ 2 ^ 10 ∧
      Nm.BoundsOk ∧
      mg = ProofSystem.fieldForkGrant R Nm.grants (ir.appReaders rd (fun _ => chal) hL) ∧
      (∀ d : Fin ir.domains.length, ForkRestNumbers (R d)
    (fun i => ir.gkrPadBound d i (R d).forms.gkr) (ir.circL d) (Lr d)) ∧
      (∀ d, ChernoffOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes) ((R d).loadFig (Lr d))) ∧
      (∀ d : Fin ir.domains.length,
        ChernoffOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes + (Nm.grants d).stage 0)
          ((R d).cod.rd.load.nsmul (ir.claimCount (d := (d : ℕ)) (Pk := (R d).Pk)))) ∧
      (∀ d : Fin ir.domains.length,
        ChernoffRunOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes) (4 * (R d).cod.fb)
          ((R d).forms.gkr.weightsWithin (ir.gkrWidth d)) (R d).cod.rd.load) ∧
      (∀ k : Fin ir.phases, ChernoffOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes)
        (ir.phaseLoad chal k)) ∧
      (∀ d : Fin ir.domains.length,
        FieldRoundsOk (R d) (I.specCard (ir.domainField d)) F.errorMax F.errorExp) ∧
      ir.PhaseErrorsOk I.specCard src F.errorMax F.errorExp ∧
      F.errorMax = figErrorMax R src F.errorExp :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15,
      h.16, h.17, h.18, h.19, h.20⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
        h20⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩⟩

variable (F Nm src rd chal hL Lr mg) in
/-- **The decision of a program's figures' check**, the one instance every program's generated
module decides. -/
instance Check.decidable : Decidable (Check F Nm src rd chal hL Lr mg) :=
  decidable_of_iff _ (check_iff F Nm src rd chal hL Lr mg).symm

/-- **Every domain's reads at its largest read pass the Chernoff test on the default stream**, as
numbers: the check of a program whose figures' default-stream decision holds
(`ProgramFigures.defaultLoads`), whose loads then pass at `k + fsExtraBytes` at any grants
(`Check.loads`); the GKR weights points at the domain's GKR width are within the largest read. -/
def DefaultLoadsOk (F : ProgramFigures) (Nm : ForkNumbers R) : Prop :=
  ∀ d, ChernoffOk F.zNum F.zDen F.chernoff (F.k + fsExtraBytes) ((R d).loadFig (Nm.Lmax d)) ∧
    (R d).forms.gkr.weightsWithin (ir.gkrWidth d) ≤ Nm.Lmax d

/-- The decision of `DefaultLoadsOk`. -/
instance DefaultLoadsOk.decidable (F : ProgramFigures) (Nm : ForkNumbers R) :
    Decidable (DefaultLoadsOk F Nm) := by
  unfold DefaultLoadsOk
  infer_instance

/-! ### The consequences of the check -/

/-- **The figures at their functions.** -/
theorem Check.figuresOk (h : Check F Nm src rd chal hL Lr mg) :
    FiguresOk R F.rounds F.N F.nq F.kq F.pos := by
  rw [h.rounds_eq, h.leaves_eq, h.queries_eq, h.kq_eq, h.pos_eq]
  exact figuresOk_fig_add R ir.sealing ir.domains.length

/-- **Every domain's round charges are within `errorMax / 2^errorExp`** (`FieldRoundsLeOf.of_ok`)
on fields of their specifications' sizes, at every circuit source with the circuits' shapes
(`CircuitsEnforce`). -/
theorem Check.fieldRoundsLe (h : Check F Nm src rd chal hL Lr mg)
    (hcard : ∀ f, Fintype.card (I f).K = I.specCard f)
    {cs : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c} (T : ir.CircuitsEnforce I cs)
    (d : Fin ir.domains.length) :
    ir.FieldRoundsLeOf cs (R d) _ rfl ((F.errorMax : ℝ≥0) / 2 ^ F.errorExp) :=
  FieldRoundsLeOf.of_ok cs T (hcard _) (h.errors d) _ rfl

/-- **Every phase's error over `2^w`, `w` its grind bits, is within `errorMax / 2^errorExp`**
(`phaseError_le_of`) when every source challenge's error `ε₀ j` is within its source bound
(`sourceBound`). -/
theorem Check.phaseError_le (h : Check F Nm src rd chal hL Lr mg)
    (hcard : ∀ f, Fintype.card (I f).K = I.specCard f) (ε₀ : ℕ → ℝ≥0)
    (hsrc : ∀ j, ir.IsSourceChal j → ε₀ j ≤ sourceBound src j) (k : Fin ir.phases) :
    ir.phaseError I (ir.roundError I ε₀) k * (2 ^ ir.phaseBits k)⁻¹ ≤
      (F.errorMax : ℝ≥0) / 2 ^ F.errorExp :=
  phaseError_le_of ε₀ hcard hsrc h.phases k

/-- **Phase `k + 1`'s error over `2^w`, `w` its grind bits, is within its own dyadic ceiling**: the phase's terms rounded up as
one fraction at `errorExp` (`phaseError_le_at`), when every source challenge's error `ε₀ j` is
within its source bound (`sourceBound`). -/
theorem Check.phaseError_le_ceil (h : Check F Nm src rd chal hL Lr mg)
    (hcard : ∀ f, Fintype.card (I f).K = I.specCard f) (ε₀ : ℕ → ℝ≥0)
    (hsrc : ∀ j, ir.IsSourceChal j → ε₀ j ≤ sourceBound src j) (k : Fin ir.phases) :
    ir.phaseError I (ir.roundError I ε₀) k * (2 ^ ir.phaseBits k)⁻¹ ≤
      (dyadicCeil F.errorExp (fracSum (ir.phaseTerms I.specCard src k)) : ℝ≥0) / 2 ^ F.errorExp :=
  phaseError_le_at ε₀ hcard hsrc k (h.phases.phases k).1
    (mul_two_pow_le_dyadicCeil_mul (.inl (fracSum_eq _ (h.phases.phases k).1).1))

/-- **Every domain's summed round charges within their dyadic ceilings** (`fieldSumBoundOf_le`,
`FieldReady.partFracsOf_sublist`), at every circuit source with the circuits' shapes
(`CircuitsEnforce`). -/
theorem Check.fieldSumBound_le (h : Check F Nm src rd chal hL Lr mg)
    (hcard : ∀ f, Fintype.card (I f).K = I.specCard f)
    {cs : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c} (T : ir.CircuitsEnforce I cs)
    (d : Fin ir.domains.length) :
    ir.fieldSumBoundOf I cs (R d) _ rfl ≤ ((((R d).sumFracs
      (I.specCard (ir.domainField d))).map fun f =>
      dyadicCeil F.errorExp (f.num, f.den)).sum : ℝ≥0) / 2 ^ F.errorExp := by
  refine (fieldSumBoundOf_le (R d) cs (hcard _) (h.errors d).split _ rfl F.errorExp).trans ?_
  gcongr
  exact ((PartCharges.sumOf_sublist ((R d).partFracsOf_sublist cs T _ _)).map _).sum_le_sum
    fun _ _ => Nat.zero_le _

namespace Check

variable {P : ProofParams} {B : ir.ProofSystem P I} {R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P}
  {W : Type} {rel : Set (ir.Valuation I × W)}
  {Lw : Lowering (ir.layout I) (Constraint.guard (ir.stmtOk I) (Constraint.ofRel rel))
    (GordieHowe.Domain.lowered (B.withFieldProofs R).domains)}
  {Stmt : Type} {f : Stmt → ir.Valuation I}
  {F : ProgramFigures} {Nm : ForkNumbers R} {src : ℕ → ℕ × ℕ} {rd : SamplerReaders I ir}
  {chal : Load} {hL : ∀ k (j : ir.ChalAt k), ir.chalLoad rd j.1 ≤ chal}
  {Lr : Fin ir.domains.length → ℕ} {mg : ℕ}

/-- **The figures of the composite read through `f`** (`ProofSystem.fieldIop_figures`). -/
theorem figures (h : Check F Nm src rd chal hL Lr mg) :
    (B.fieldIop R Lw f).Figures F.rounds F.N F.nq F.kq F.pos :=
  B.fieldIop_figures Lw f h.figuresOk

/-- **The figures of the composite read through `f` and checked by `chk`**
(`ProofSystem.fieldIopWith_figures`). -/
theorem figuresWith (h : Check F Nm src rd chal hL Lr mg) (chk : Stmt → Bool) :
    (B.fieldIopWith R Lw f chk).Figures F.rounds F.N F.nq F.kq F.pos :=
  B.fieldIopWith_figures Lw f chk h.figuresOk

/-- **At a sealed program the figures' rounds count the seal leaf's round** besides the
composite's read through `f` (`ProofSystem.fieldIop_rounds_le`, `rounds_eq`). -/
theorem rounds_sealed (h : Check F Nm src rd chal hL Lr mg) (hs : ir.sealing = .sealed) :
    ∑ q : (B.fieldIop R Lw f).shape.term.Leaf, (B.fieldIop R Lw f).rounds q.label + 1 ≤
      F.rounds := by
  rw [h.rounds_eq, hs]
  exact Nat.add_le_add_right (B.fieldIop_rounds_le Lw f) 1

/-- **At a sealed program the figures' verifier queries cover the sealed verifier's**: two per
round, the seal leaf's included, one final query per tree and per branch, and `1 + log₂ (2N)`
per queried leaf (`ProofSystem.fieldIop_kq_ge`, `rounds_eq`, `kq_eq`). -/
theorem kq_ge_sealed (h : Check F Nm src rd chal hL Lr mg) (hs : ir.sealing = .sealed) :
    2 * F.rounds + ((B.fieldIop R Lw f).m + ∑ d, (B.fieldIop R Lw f).shape.nb d) +
      F.nq * (1 + Nat.log 2 (2 * F.N)) ≤ F.kq := by
  have hk := B.fieldIop_kq_ge Lw f (r := figRounds R) (nq := F.nq) (N := F.N) (kq := figKq R)
    (by rw [h.queries_eq, h.leaves_eq, figKq])
  have hm : (B.fieldIop R Lw f).m = ir.domains.length := rfl
  have hr : SealForm.sealed.rounds = 1 := rfl
  have hq : SealForm.sealed.queries ir.domains.length = ir.domains.length + 2 := rfl
  rw [h.rounds_eq, h.kq_eq, hs, hr, hq]
  omega

/-- **At a sealed program the figures' rounds count the seal leaf's round** (`rounds_sealed`,
with a statement check). -/
theorem rounds_sealedWith (h : Check F Nm src rd chal hL Lr mg) (hs : ir.sealing = .sealed)
    (chk : Stmt → Bool) :
    ∑ q : (B.fieldIopWith R Lw f chk).shape.term.Leaf, (B.fieldIopWith R Lw f chk).rounds q.label +
      1 ≤ F.rounds := by
  rw [h.rounds_eq, hs]
  exact Nat.add_le_add_right (B.fieldIopWith_rounds_le Lw f chk) 1

/-- **At a sealed program the figures' verifier queries cover the sealed verifier's**
(`kq_ge_sealed`, with a statement check). -/
theorem kq_ge_sealedWith (h : Check F Nm src rd chal hL Lr mg) (hs : ir.sealing = .sealed)
    (chk : Stmt → Bool) :
    2 * F.rounds + ((B.fieldIopWith R Lw f chk).m + ∑ d, (B.fieldIopWith R Lw f chk).shape.nb d) +
      F.nq * (1 + Nat.log 2 (2 * F.N)) ≤ F.kq := by
  have hk := B.fieldIopWith_kq_ge Lw f chk (r := figRounds R) (nq := F.nq) (N := F.N)
    (kq := figKq R) (by rw [h.queries_eq, h.leaves_eq, figKq])
  have hm : (B.fieldIopWith R Lw f chk).m = ir.domains.length := rfl
  have hr : SealForm.sealed.rounds = 1 := rfl
  have hq : SealForm.sealed.queries ir.domains.length = ir.domains.length + 2 := rfl
  rw [h.rounds_eq, h.kq_eq, hs, hr, hq]
  omega

/-- **The facts the setting is built from** for the transcript at the numbers `Nm`, `k`-byte
digests and the phases' readers at `rd` (`ProofSystem.fieldForkTranscript_bounds`): the
statement's writes, the label and the branch names given. -/
theorem transcript_bounds (h : Check F Nm src rd chal hL Lr mg) {label : List Byte}
    {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)}
    (hpre : ∀ x, (stmt.ser x).length ≤ 2 ^ 20) (hlabel : label.length ≤ 2 ^ 10)
    (hname : ∀ a, (name a).length ≤ 2 ^ 10) :
    (B.fieldForkTranscript R Lw f (Nm.fits B.enforce) label F.k stmt name appWrites
      (ir.appReaders rd (fun _ => chal) hL) mg).Bounds :=
  B.fieldForkTranscript_bounds Lw f Nm hpre hlabel h.k_le h.k_pos hname h.bounds h.grant h.phases.grinds

/-- **The facts the setting is built from** for the transcript of the composite checked by `chk`
(as `transcript_bounds`, `ProofSystem.fieldForkTranscriptWith_bounds`). -/
theorem transcriptWith_bounds (h : Check F Nm src rd chal hL Lr mg) (chk : Stmt → Bool)
    {label : List Byte} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m,
      Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)}
    (hpre : ∀ x, (stmt.ser x).length ≤ 2 ^ 20) (hlabel : label.length ≤ 2 ^ 10)
    (hname : ∀ a, (name a).length ≤ 2 ^ 10) :
    (B.fieldForkTranscriptWith R Lw f (Nm.fits B.enforce) chk label F.k stmt name
      appWrites (ir.appReaders rd (fun _ => chal) hL) mg).Bounds :=
  B.fieldForkTranscriptWith_bounds Lw f Nm chk hpre hlabel h.k_le h.k_pos hname h.bounds h.grant h.phases.grinds

/-- The Chernoff test `2^-chernoff` at the point `zNum / zDen` at a round's own stream length,
`k + fsExtraBytes` plus its grant. -/
abbrev GoodAt (F : ProgramFigures) (g : ℕ) (L : Load) : Prop :=
  PassesChernoff ((F.zNum : ℝ) / F.zDen) ((1 / 2) ^ F.chernoff) (F.k + fsExtraBytes + g) L

/-- Larger grants keep the test. -/
theorem goodAt_mono (F : ProgramFigures) (g : ℕ) (L : Load) (h : GoodAt F 0 L) : GoodAt F g L :=
  h.anti (by omega)

/-- The rest reads of every domain (`forkRestSizesLe_ofOk`). -/
theorem restSizes (h : Check F Nm src rd chal hL Lr mg) (d : Fin ir.domains.length) :
    ForkRestSizesLe B.src (R d) (Lr d) :=
  forkRestSizesLe_ofOk B.enforce (h.rest d)

/-- Every domain's reads at `Lr` pass on the default stream. -/
theorem restGoodAt (h : Check F Nm src rd chal hL Lr mg) (d : Fin ir.domains.length) (L : Load)
    (hle : L ≤ (R d).loadFig (Lr d)) : GoodAt F 0 L :=
  ((h.restGood d).passes.anti (by omega)).of_le hle

/-- Every domain's first combination passes on its stream with its grant. -/
theorem stageGoodAt (h : Check F Nm src rd chal hL Lr mg) (d : Fin ir.domains.length) (n : ℕ)
    (hn : n ≤ ir.claimCount (d := (d : ℕ)) (Pk := (R d).Pk)) :
    GoodAt F ((CReader.pi n (R d).cod.rd).extend ((Nm.fits B.enforce d).grants.stage 0)).grant
      ((R d).cod.rd.load.nsmul n) := by
  rw [CReader.extend_grant, CReader.pi_grant, h.bounds.2.2.2.2 d, Nat.mul_zero, Nat.zero_add]
  refine (h.stageGood d).passes.of_le ?_
  simp only [Load.nsmul, Load.le_iff]
  exact ⟨Nat.mul_le_mul_right _ hn, le_rfl⟩

/-- **Every GKR weights point of `m` elements passes on its stream at every grant from
`elemsGrant m`** (`ChernoffRunOk.chernoffOk`), up to the weights at the domain's GKR width. -/
theorem weightsGoodAt (h : Check F Nm src rd chal hL Lr mg) (d : Fin ir.domains.length) {m : ℕ}
    (hm : m ≤ (R d).forms.gkr.weightsWithin (ir.gkrWidth d)) {g : ℕ} {L : Load}
    (hg : FieldProof.OpeningTest.elemsGrant m (R d).cod.fb ≤ g)
    (hL : L ≤ (R d).cod.rd.load.nsmul m) : GoodAt F g L := by
  refine (((h.branchGood d).chernoffOk hm).passes.anti ?_).of_le hL
  have he : FieldProof.OpeningTest.elemsGrant m (R d).cod.fb = m * (4 * (R d).cod.fb) := by
    rw [FieldProof.OpeningTest.elemsGrant]
    ring
  omega

/-- The phases' readers pass on the default stream. -/
theorem appGood (h : Check F Nm src rd chal hL Lr mg) :
    (ir.appReaders rd (fun _ => chal) hL).AllGranted (GoodAt F) :=
  SpecReaders.AllGranted.of_allLoads (goodAt_mono F)
    (ir.appReaders_allLoads rd (fun _ => chal) hL fun k =>
      (h.phaseGood k).passes.of_le (nsmul_le_phaseLoad chal k))

/-- **Every ground phase's challenge round passes on the default stream** with its test bytes
(`add_appReaders_le_phaseLoad`). -/
theorem phaseGrindGood (h : Check F Nm src rd chal hL Lr mg) :
    ∀ p ∈ ir.phaseGrinds, ∀ j : (ir.layout I).spec.ChallengeIdx, (j.1 : ℕ) = 2 * (p.phase - 1) →
      PassesChernoff ((F.zNum : ℝ) / F.zDen) ((1 / 2) ^ F.chernoff) (F.k + fsExtraBytes)
        (Load.add ⟨1, IOP.grindTestBytes p.bits⟩ ((ir.appReaders rd (fun _ => chal) hL) j).load) :=
  fun _ hp j hj =>
  (h.phaseGood _).passes.of_le (add_appReaders_le_phaseLoad h.phases.grinds rd chal hL hp j hj)

/-- **Every round's load passes the Chernoff test `2^-chernoff` at its own stream length**
(`ProofSystem.fieldForkLoadsGranted`). -/
theorem loadsGranted (h : Check F Nm src rd chal hL Lr mg) {label : List Byte} {k : ℕ}
    {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)} :
    ∀ j, ((B.fieldForkTranscript R Lw f (Nm.fits B.enforce) label k stmt name appWrites
      (ir.appReaders rd (fun _ => chal) hL) mg).readers j).AllGranted (GoodAt F) :=
  B.fieldForkLoadsGranted R Lw f (Nm.fits B.enforce) (goodAt_mono F) (h.restSizes)
    (h.restGoodAt) (fun d m hm g L hg hL => h.weightsGoodAt d hm hg hL)
    (fun d n hn => h.stageGoodAt d n hn) h.appGood h.phaseGrindGood

/-- **Every round's load of the transcript checked by `chk` passes the Chernoff test
`2^-chernoff` at its own stream length** (`ProofSystem.fieldForkLoadsGrantedWith`). -/
theorem loadsGrantedWith (h : Check F Nm src rd chal hL Lr mg) (chk : Stmt → Bool)
    {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m,
      Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)} :
    ∀ j, ((B.fieldForkTranscriptWith R Lw f (Nm.fits B.enforce) chk label k stmt name
      appWrites (ir.appReaders rd (fun _ => chal) hL) mg).readers j).AllGranted (GoodAt F) :=
  B.fieldForkLoadsGrantedWith R Lw f (Nm.fits B.enforce) (goodAt_mono F)
    (h.restSizes)
    (h.restGoodAt) (fun d m hm g L hg hL => h.weightsGoodAt d hm hg hL)
    (fun d n hn => h.stageGoodAt d n hn) h.appGood h.phaseGrindGood

/-- **Every round's load passes the Chernoff test `2^-chernoff` on the default stream**, the
transcript's `k + fsExtraBytes` at `k`-byte digests (`ProofSystem.fieldForkLoads`), every domain's
reads within its largest read (`DefaultLoadsOk`). -/
theorem loads (h : Check F Nm src rd chal hL Lr mg) (hu : DefaultLoadsOk F Nm) {label : List Byte}
    {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)} :
    ∀ j, ((B.fieldForkTranscript R Lw f (Nm.fits B.enforce) label F.k stmt name appWrites
      (ir.appReaders rd (fun _ => chal) hL) mg).readers j).AllLoads
      (PassesChernoff ((F.zNum : ℝ) / F.zDen) ((1 / 2) ^ F.chernoff)
        ((B.fieldForkTranscript R Lw f (Nm.fits B.enforce) label F.k stmt name appWrites
          (ir.appReaders rd (fun _ => chal) hL) mg).k + fsExtraBytes)) :=
  B.fieldForkLoads R Lw f (Nm.fits B.enforce)
    (fun d _ hle => (hu d).1.passes.of_le hle)
    (fun d i => (weightsAt_le_gkrWidth B.enforce i).trans (hu d).2)
    (ir.appReaders_allLoads rd (fun _ => chal) hL fun k =>
      (h.phaseGood k).passes.of_le (nsmul_le_phaseLoad chal k))
    h.phaseGrindGood

/-- **Every round's load of the transcript checked by `chk` passes the Chernoff test
`2^-chernoff` on the default stream** (`ProofSystem.fieldForkLoadsWith`). -/
theorem loadsWith (h : Check F Nm src rd chal hL Lr mg) (hu : DefaultLoadsOk F Nm)
    (chk : Stmt → Bool) {label : List Byte} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m,
      Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)} :
    ∀ j, ((B.fieldForkTranscriptWith R Lw f (Nm.fits B.enforce) chk label F.k stmt name
      appWrites (ir.appReaders rd (fun _ => chal) hL) mg).readers j).AllLoads
      (PassesChernoff ((F.zNum : ℝ) / F.zDen) ((1 / 2) ^ F.chernoff)
        ((B.fieldForkTranscriptWith R Lw f (Nm.fits B.enforce) chk label F.k stmt name
          appWrites (ir.appReaders rd (fun _ => chal) hL) mg).k + fsExtraBytes)) :=
  B.fieldForkLoadsWith R Lw f (Nm.fits B.enforce)
    (fun d _ hle => (hu d).1.passes.of_le hle)
    (fun d i => (weightsAt_le_gkrWidth B.enforce i).trans (hu d).2)
    (ir.appReaders_allLoads rd (fun _ => chal) hL fun k =>
      (h.phaseGood k).passes.of_le (nsmul_le_phaseLoad chal k))
    h.phaseGrindGood

end Check

end ProgramFigures

end GordieHowe.RealizedProgram
