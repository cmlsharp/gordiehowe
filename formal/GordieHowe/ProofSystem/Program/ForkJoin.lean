-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.AppPhase
public import GordieHowe.ProofSystem.FieldProof.Fork
public import GordieHowe.Model.IOP.CausalSound
public import GordieHowe.Model.IOP.CausalGrindError
public import GordieHowe.Model.IOP.GrindPoints
public import GordieHowe.ProofSystem.Program.ForkJoinShape

@[expose] public section

/-!
# Multi-circuit IOPs with forked domains: the series–parallel composite and its soundness

A multi-circuit IOP whose circuit proofs are forked (`GordieHowe.FieldProof.BranchShape`, `GordieHowe/ProofSystem/FieldProof/Fork.lean`)
runs as the series–parallel composite of the proof system's series–parallel term
(`GordieHowe/ProofSystem/Program/ForkJoinShape.lean`):

    seq prefix (par over d of (seq (par over b of branch d b) (join d)))

* the prefix (`Shape.Idx.pre`): the commitment round with every domain's oracle message, the
  domains' commit rounds in order, then the application phase (`GordieHowe.RealizedProgram.ProofSystem.PhaseStep.committedSpec`);
* branch `b` of domain `d` (`.br d b`): the domain's branch protocol, on the statement the prefix
  fixes (`domainStmt`: the domain's public input from the application phase, its oracle message and
  its commit rounds);
* the join part of domain `d` (`.jn d`): the domain's join protocol, on the domain's statement and
  its branches' full transcripts.

The composite verifier (`verifier`) accepts when the application phase's check passes and every
domain's verdict accepts. **Causal round-by-round knowledge soundness** (`causal_rbr`): at the
extractor that reads the circuits' witnesses from the prefix's commit phase and applies the
application phase's `extract` (`extractor`), every challenge keeps its own error (`error`): the
commit rounds' and the application phase's at the prefix, each branch's reduction errors at its
rounds, each join's at its rounds. The prefix is a claim-producing phase (`prefixPhase`: the
application phase's state after the commit phase, `GordieHowe.RealizedProgram.ProofSystem.PhaseStep.committedState`, whose condition
switches on at a challenge round of the application phase); each branch a claim reduction
(`CausalRBR.ofClaimReduction`); each join a claim-proving phase (`CausalRBR.ofClaimProof`); the
domain's fixed claim travels with the branches' claims (`CausalRBR.and_stmt`); the application
phase's check enters at the sequence (`CausalRBR.seq_guard`). When the application phase has no
challenge round, its condition is the relation on the extracted witness, and the extractor gives
that witness at every challenge of the domains (every join draws one,
`GordieHowe.FieldProof.BranchShape.joinNonemptyIdx`), so no state needs to switch.
-/

namespace GordieHowe

open IOP IOP.ProtocolSpec IOP.SPTerm
open scoped NNReal

namespace RealizedProgram.ProofSystem

/-- **The series–parallel shape of forked circuit proofs** `circuit`: the domains, each with its
branches. -/
abbrev forkShape {m : ℕ} {Pub Wit : Fin m → Type}
    (circuit : ∀ d, FieldProof.BranchShape (Pub d) (Wit d)) : IOP.Shape where
  nd := m
  nb d := (circuit d).nb
  nb_pos d := (circuit d).nb_pos

/-- **The number of rounds of each component** of forked circuit proofs `circuit` with an
application phase of `nApp` rounds: the prefix's (the commitment round, the domains' commit rounds,
the application phase), each branch's and each join's. Defined by `Shape.Idx.casesOn` rather than
by equations, so that two composites with the same components have definitionally equal rounds at
a variable component (an equation compiler definition does not unfold there). -/
def forkRounds {m : ℕ} {Pub Wit : Fin m → Type}
    (circuit : ∀ d, FieldProof.BranchShape (Pub d) (Wit d)) (nApp : ℕ)
    (j : (forkShape circuit).Idx) : ℕ :=
  IOP.Shape.Idx.casesOn (motive := fun _ => ℕ) j
    (1 + (lenN m (fun d => (circuit d).nc) + nApp))
    (fun d b => (circuit d).bn b) fun d => (circuit d).jn

end RealizedProgram.ProofSystem

/-- **A multi-circuit IOP with forked domains** (module docstring): `m ≥ 1` domains, each a forked
circuit proof of its relation `holds d` with the reading of its oracle message, and the application
phase. -/
structure RealizedProgram.ProofSystem.IOP (Stmt W : Type) (rel : Set (Stmt × W)) where
  /-- The number of domains. -/
  m : ℕ
  /-- There is a domain. -/
  [neZero : NeZero m]
  /-- The domains' public inputs. -/
  Pub : Fin m → Type
  /-- The domains' witnesses. -/
  Wit : Fin m → Type
  /-- The domains' relations. -/
  holds : ∀ d, Pub d → Wit d → Prop
  /-- The domains' forked circuit proofs. -/
  circuit : ∀ d, FieldProof.BranchShape (Pub d) (Wit d)
  /-- How each domain's verdict reads its oracle message. -/
  oracle : ∀ d, (circuit d).Oracle
  /-- The application phase. -/
  app : PhaseStep Stmt W rel Pub Wit holds
  /-- **The ground points of the components** (`GrindPoint`; none, the default, without
  grinding): phase points in the prefix, column points in the joins. The roles are their
  `GrindRoles.ofPoints` (`grind`). -/
  points : List ((RealizedProgram.ProofSystem.forkShape circuit).Idx × GrindPoint) := []

attribute [instance] RealizedProgram.ProofSystem.IOP.neZero

namespace RealizedProgram.ProofSystem.IOP

variable {Stmt W : Type} {rel : Set (Stmt × W)} (C : IOP Stmt W rel)

/-! ### The commit phase of all domains -/

/-- The domains' oracle messages, one family in the commitment round. -/
abbrev Com : Type := ∀ d, (C.circuit d).Com

/-- The number of commit rounds: the domains' in order. -/
abbrev nc : ℕ := lenN C.m fun d => (C.circuit d).nc

/-- The commit rounds: the domains' in order. -/
abbrev commitRounds : ProtocolSpec C.nc := appendN C.m fun d => (C.circuit d).commitRounds

/-- The domains' witnesses extracted from the commit phase, domain by domain. -/
def ext (O : C.Com) (r : C.commitRounds.Transcript (Fin.last C.nc)) (d : Fin C.m) : C.Wit d :=
  (C.circuit d).ext (O d) (Transcript.part C.m r d)

/-! ### The series–parallel composite -/

/-- **The series–parallel shape**: the domains, each with its branches (`forkShape`). -/
abbrev shape : IOP.Shape := forkShape C.circuit

/-- The number of rounds of each component (`forkRounds`). -/
abbrev rounds : C.shape.Idx → ℕ := forkRounds C.circuit C.app.n

/-- **The components without grinding**: the prefix (commit phase and application phase), the
branches and the join parts (by `Shape.Idx.casesOn`, as `forkRounds`). -/
def base (j : C.shape.Idx) : ProtocolSpec (C.rounds j) :=
  Shape.Idx.casesOn (motive := fun j => ProtocolSpec (C.rounds j)) j
    (C.app.committedSpec C.Com C.commitRounds) (fun d b => (C.circuit d).branch b)
    fun d => (C.circuit d).join

/-- The components' challenge sets are finite. Defined by `Shape.Idx.casesOn`, as `rounds`, so
that two composites with the same components have definitionally equal instances at a variable
component. -/
instance instFintypeBase (j : C.shape.Idx) : ∀ i, Fintype ((C.base j).Challenge i) :=
  Shape.Idx.casesOn (motive := fun j => ∀ i, Fintype ((C.base j).Challenge i)) j
    (inferInstance : ∀ i, Fintype ((C.app.committedSpec C.Com C.commitRounds).Challenge i))
    (fun d b => (C.circuit d).branchFintype b) fun d => (C.circuit d).joinFintype

/-- The components' challenges have decidable equality (by `Shape.Idx.casesOn`, as
`instFintypeBase`). -/
instance instDecEqBase (j : C.shape.Idx) : ∀ i, DecidableEq ((C.base j).Challenge i) :=
  Shape.Idx.casesOn (motive := fun j => ∀ i, DecidableEq ((C.base j).Challenge i)) j
    (inferInstance : ∀ i, DecidableEq ((C.app.committedSpec C.Com C.commitRounds).Challenge i))
    (fun d b => (C.circuit d).branchDecEq b) fun d => (C.circuit d).joinDecEq

/-- The components' default challenges (by `Shape.Idx.casesOn`, as `instFintypeBase`). -/
instance instInhabitedBase (j : C.shape.Idx) : ∀ i, Inhabited ((C.base j).Challenge i) :=
  Shape.Idx.casesOn (motive := fun j => ∀ i, Inhabited ((C.base j).Challenge i)) j
    (inferInstance : ∀ i, Inhabited ((C.app.committedSpec C.Com C.commitRounds).Challenge i))
    (fun d b => (C.circuit d).branchInhabited b) fun d => (C.circuit d).joinInhabited

/-- **The grinding roles of the components** (`GrindRoles.ofPoints` at `points`): phase points
in the prefix (a ground phase's challenge round, with its nonce on the prover round before it; the
prover grinds before the phase's challenge point, `lib/gordiehowe/system.h:2508-2519`), column
points in the joins (the evaluation test's column round, with its nonce on the response round
before it, `lib/gordiehowe/domain.h:758-763`). Well formed by construction
(`GrindRoles.ofPoints_wf`); all `off` without points (`GrindRoles.ofPoints_nil`). -/
def grind : GrindRoles C.rounds := GrindRoles.ofPoints C.base C.points

/-- **The point of ground phase `k`** (from `1`) at `bits` bits and `nonceBytes` nonce bytes: the
phase's challenge round `1 + nc + 2 (k − 1)` of the prefix (the commitment round, the commit
rounds, then two rounds per phase; the C++ grinds before the phase's challenge point,
`lib/gordiehowe/system.h:2508-2519`). -/
def phasePoint (k bits nonceBytes : ℕ) : C.shape.Idx × GrindPoint :=
  (.pre, ⟨1 + C.nc + 2 * (k - 1), bits, nonceBytes⟩)

/-- **The column point of domain `d`** at `bits` bits and `nonceBytes` nonce bytes: the join's last
round, the evaluation test's column query, with the nonce on the response round before it
(`lib/gordiehowe/domain.h:758-763`). -/
def columnPoint (d : Fin C.m) (bits nonceBytes : ℕ) : C.shape.Idx × GrindPoint :=
  (.jn d, ⟨C.rounds (.jn d) - 1, bits, nonceBytes⟩)

/-- **The composite at the grinding points `pts`**: `C` with `points := pts`. -/
def withPoints (pts : List (C.shape.Idx × GrindPoint)) : IOP Stmt W rel :=
  { C with points := pts }

/-- **The components** (with grinding at the roles `C.grind`, `withGrindingP`; T1,
`CausalRBRKnowledgeSoundStmt.withGrinding`). At the default roles it is `base`, by definition. -/
abbrev P : (j : C.shape.Idx) → ProtocolSpec (C.rounds j) := withGrindingP C.base C.grind

/-- The series–parallel term. -/
abbrev term : SPTerm C.shape.Idx := C.shape.term

/-- The prefix's term. -/
abbrev preTerm : SPTerm C.shape.Idx := leaf .pre

/-- The prefix's leaf in its term. -/
abbrev preHere : C.preTerm.Leaf := Leaf.here (IOP.Shape.Idx.pre (S := C.shape))

/-- The statements after the prefix: the statement and the prefix's full transcript. -/
abbrev PostStmt : Type := SeqStmt Stmt C.base C.preTerm

/-- **The context after the prefix**: the statement and the prefix's transcript. -/
def context (y : C.PostStmt) : C.app.CommittedContext C.Com C.commitRounds :=
  ⟨y.1, y.2 C.preHere⟩

/-- **Domain `d`'s statement** after the prefix: its public input from the application phase, its
oracle message and its commit rounds. -/
def domainStmt (d : Fin C.m) (y : C.PostStmt) : (C.circuit d).Stmt :=
  ⟨C.app.pub d (C.context y).stmt (C.context y).app, (C.context y).com d,
    Transcript.part C.m (C.context y).rounds d⟩

/-- Domain `d`'s branches as a term. -/
abbrev branchTerm (d : Fin C.m) : SPTerm C.shape.Idx :=
  parN ((C.circuit d).nb) fun b => leaf (.br d b)

/-- Domain `d`'s term: its branches side by side, then its join part. -/
abbrev domainTerm (d : Fin C.m) : SPTerm C.shape.Idx :=
  seq (C.branchTerm d) (leaf (.jn d))

/-- **The branches' full transcripts** in a composite transcript of domain `d`'s branches. -/
def branchTrs (d : Fin C.m) (f : FullTr C.base (C.branchTerm d)) : (C.circuit d).BranchTrs :=
  fun b => (f.partN .par _ b) (Leaf.here (IOP.Shape.Idx.br (S := C.shape) d b))

/-- **The join's statement** of domain `d`: the domain's statement and its branches' full
transcripts. -/
def joinStmt (d : Fin C.m) (z : SeqStmt C.PostStmt C.base (C.branchTerm d)) :
    (C.circuit d).JoinStmt :=
  ⟨C.domainStmt d z.1, C.branchTrs d z.2⟩

/-- Domain `d`'s verdict on the prefix and its part of the composite transcript. -/
def domainV (d : Fin C.m) (y : C.PostStmt) (f : FullTr C.base (C.domainTerm d)) : Bool :=
  (C.circuit d).V (C.domainStmt d y).pub (C.domainStmt d y).com (C.domainStmt d y).rounds
    (C.branchTrs d f.left) (f.right (Leaf.here (IOP.Shape.Idx.jn (S := C.shape) d)))

/-- **The composite verifier**: every domain's verdict on its statement, its branches'
transcripts and its join's transcript, and the application phase's check. -/
def baseVerifier (x : Stmt) (f : FullTr C.base C.term) : Bool :=
  verifierN .par C.m C.domainV (x, f.left) f.right && C.app.ok x (C.context (x, f.left)).app

/-- **The composite verifier** (with grinding at the roles `C.grind`, `withGrindingV`): every
grinding check passes and `baseVerifier` accepts the transcript without grinding. -/
def verifier : Stmt → FullTr C.P C.term → Bool := withGrindingV C.baseVerifier C.grind

/-! ### Soundness -/

/-- **Soundness of a multi-circuit IOP with forked domains**: every domain's forked soundness and
the application phase's errors with their event bound. -/
structure Sound where
  /-- The domains' soundness. -/
  circuit : ∀ d, (C.circuit d).Sound (C.holds d)
  /-- The application phase's errors. -/
  εapp : C.app.spec.ChallengeIdx → ℝ≥0
  /-- The application phase's events are bounded by its errors. -/
  eventBound : C.app.EventBound εapp

variable {C} (S : C.Sound)

/-- The commit phase's bad events: some domain's (`BadState.orN`). -/
def Sound.commit : BadState C.commitRounds C.Com (ProtocolSpec.errN C.m fun d => (S.circuit d).εc) :=
  BadState.orN C.m fun d => (S.circuit d).commit.comap fun O => O d

/-- **The prefix's errors**: the commit rounds' and the application phase's. -/
def Sound.preError : (C.base .pre).ChallengeIdx → ℝ≥0 :=
  C.app.committedError C.commitRounds (ProtocolSpec.errN C.m fun d => (S.circuit d).εc) S.εapp

variable (C) in
/-- **The round errors of the composite** at the domains' soundness `circ` and the application
phase's errors `εapp`: the commit rounds' and the application phase's at the prefix, each
branch's and each join's at theirs (`Sound.error` at a soundness record). They read no event,
so they need no event bound. -/
def roundError (circ : ∀ d, (C.circuit d).Sound (C.holds d))
    (εapp : C.app.spec.ChallengeIdx → ℝ≥0) : ChIdx C.base C.term → ℝ≥0 :=
  errNode
    (errLeaf (P := C.base) (j := .pre)
      (C.app.committedError C.commitRounds (ProtocolSpec.errN C.m fun d => (circ d).εc) εapp))
    (IOP.errN .par C.m fun d =>
      errNode (IOP.errN .par (C.circuit d).nb fun b => errLeaf (P := C.base) (j := .br d b) ((circ d).εb b))
        (errLeaf (P := C.base) (j := .jn d) (circ d).εj))

section Extraction

variable [Inhabited W]

/-- **The prefix's extractor**: the application phase's (`PhaseStep.extractor`), reading the
domains' witnesses from the commit phase with `ext`.

Running time: one call of every domain's `ext` and one of `extract`.
This running time is argued here, not proved in Lean. -/
def preExtractor : Extractor (C.base .pre) Stmt W := C.app.extractor C.ext

/-- The claim the prefix produces: a bad commit phase, or a challenge round of the application phase
and its condition at the witnesses read from the commit phase. Not required to be efficient. -/
def Sound.preClaim (S : C.Sound) (x : Stmt) (tr : (C.base .pre).Transcript (Fin.last (C.rounds .pre))) : Prop :=
  PhaseStep.CommittedContext.Bad S.commit (⟨x, tr⟩ : C.app.CommittedContext C.Com C.commitRounds) ∨
    (Nonempty C.app.spec.ChallengeIdx ∧ C.app.committedCond C.ext ⟨x, tr⟩)

open Classical in
/-- **The prefix as a claim-producing phase**: the application phase's state after the commit
phase (`PhaseStep.committedState`), its extractor, and the claim `preClaim`. -/
def Sound.prefixPhase : ClaimPhase (C.base .pre) Stmt W rel S.preError where
  E := C.preExtractor
  claim := S.preClaim
  S := C.app.committedState C.ext S.commit
  empty := C.app.committedState_zero C.ext S.commit
  next := C.app.committedState_next C.ext S.commit
  full x tr h := (C.app.committedState_last_iff C.ext S.commit ⟨x, tr⟩).mpr h
  rbr x i tr := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun c hc =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
      (C.app.committedState_flip_card C.ext S.commit S.eventBound x i tr)
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hc
    exact ⟨.inr h1, h2⟩

/-- **The extractor of the composite**: the prefix's extractor at the prefix's challenges; at every
other challenge, the prefix's extractor on the full prefix transcript.

Running time: one call of `preExtractor` (its paragraph) on the challenge's causal past, read from
its prefix part; polynomial. This running time is argued here, not proved in Lean. -/
def baseExtractor : CausalExtractor C.base C.term Stmt W :=
  (CausalExtractor.ofLeaf C.preExtractor).seq
    (CausalExtractor.ofStmt fun y => C.preExtractor (Fin.last _) y.1 (y.2 C.preHere))

/-- **The state function of the composite**: the prefix's state at the prefix, each branch's
reduction state on its domain's statement, each join's state on its statement. Not required to be
efficient. -/
def Sound.baseStateFn : CausalStateFn C.base C.term Stmt :=
  (CausalStateFn.ofLeaf (P := C.base) (j := .pre) (C.app.committedState C.ext S.commit)).seq
    (CausalStateFn.nodeN .par C.m fun d =>
      (CausalStateFn.nodeN .par (C.circuit d).nb fun b =>
        CausalStateFn.ofLeaf (P := C.base) (j := .br d b) fun k y tr => ((S.circuit d).red b).S k (C.domainStmt d y) tr).seq
      (CausalStateFn.ofLeaf (P := C.base) (j := .jn d) fun k z tr => (S.circuit d).proof.S k (C.joinStmt d z) tr))

/-- **The errors of the composite**: the prefix's at its challenges, each branch's and each join's
at theirs. -/
def Sound.baseError : ChIdx C.base C.term → ℝ≥0 :=
  errNode (errLeaf (P := C.base) (j := .pre) S.preError)
    (IOP.errN .par C.m fun d =>
      errNode (IOP.errN .par (C.circuit d).nb fun b => errLeaf (P := C.base) (j := .br d b) ((S.circuit d).εb b))
        (errLeaf (P := C.base) (j := .jn d) (S.circuit d).εj))

/-- **A bound on every round's error** (each round on its own): the domains' commit rounds, the
application phase's, every branch's and every join's. -/
theorem Sound.baseError_le {δ : ℝ≥0} (hcommit : ∀ d j, (S.circuit d).εc j ≤ δ) (happ : ∀ j, S.εapp j ≤ δ)
    (hbranch : ∀ d b j, (S.circuit d).εb b j ≤ δ) (hjoin : ∀ d j, (S.circuit d).εj j ≤ δ) :
    ∀ c, S.baseError c ≤ δ :=
  errNode_le (errLeaf_le (C.app.committedError_le (ProtocolSpec.errN_le fun d j => hcommit d j) happ))
    (IOP.errN_le .par C.m fun d => errNode_le (IOP.errN_le .par (C.circuit d).nb fun b =>
      errLeaf_le (hbranch d b)) (errLeaf_le (hjoin d)))

omit [Inhabited W] in
/-- **The errors of the composite sum to** the domains' commit rounds', the application phase's,
every branch's and every join's sums. -/
theorem Sound.sum_baseError :
    ∑ c, S.baseError c = (∑ d, ∑ j, (S.circuit d).εc j + ∑ j, S.εapp j) +
      ∑ d, ((∑ b, ∑ j, (S.circuit d).εb b j) + ∑ j, (S.circuit d).εj j) := by
  have hpre : ∑ i, S.preError i = ∑ d, ∑ j, (S.circuit d).εc j + ∑ j, S.εapp j := by
    have := PhaseStep.sum_committedError (A := C.app) (Com := C.Com) (R := C.commitRounds)
      (ProtocolSpec.errN C.m fun d => (S.circuit d).εc) S.εapp
    rw [ProtocolSpec.sum_errN] at this
    exact this
  rw [Sound.baseError, sum_errNode, sum_errLeaf, hpre, IOP.sum_errN]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum_errNode, IOP.sum_errN]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => sum_errLeaf (P := C.base) (j := .br d b) _
  · exact sum_errLeaf (P := C.base) (j := .jn d) _

omit [Inhabited W] in
/-- **A bound on every domain's summed errors bounds the composite's summed errors** with the
application phase's (`Sound.sum_error`). -/
theorem Sound.sum_baseError_le {β : Fin C.m → ℝ≥0}
    (h : ∀ d, ∑ j, (S.circuit d).εc j +
      ((∑ b, ∑ j, (S.circuit d).εb b j) + ∑ j, (S.circuit d).εj j) ≤ β d) :
    ∑ c, S.baseError c ≤ ∑ d, β d + ∑ j, S.εapp j := by
  rw [S.sum_baseError, add_comm (∑ d, _) (∑ j, S.εapp j), add_assoc, ← Finset.sum_add_distrib,
    add_comm]
  exact add_le_add (Finset.sum_le_sum fun d _ => h d) le_rfl

/-- **Domain `d` reduces its branches' input claims and its fixed claim to its verdict.** -/
theorem Sound.domain_rbr (d : Fin C.m) :
    CausalRBR (Set.onStmt (a := C.preTerm) rel)
      (CausalExtractor.ofStmt fun y => C.preExtractor (Fin.last _) y.1 (y.2 C.preHere))
      ((CausalStateFn.nodeN .par (C.circuit d).nb fun b =>
        CausalStateFn.ofLeaf (P := C.base) (j := .br d b) fun k y tr => ((S.circuit d).red b).S k (C.domainStmt d y) tr).seq
        (CausalStateFn.ofLeaf (P := C.base) (j := .jn d) fun k z tr => (S.circuit d).proof.S k (C.joinStmt d z) tr))
      (errNode (IOP.errN .par (C.circuit d).nb fun b => errLeaf (P := C.base) (j := .br d b) ((S.circuit d).εb b))
        (errLeaf (P := C.base) (j := .jn d) (S.circuit d).εj))
      (fun y => (∀ b, ((S.circuit d).red b).claim (C.domainStmt d y)) ∧
        (S.circuit d).fixed (C.domainStmt d y))
      fun y f => C.domainV d y f = true := by
  have hbr := (CausalRBR.nodeN (rel := Set.onStmt (a := C.preTerm) rel) .par (C.circuit d).nb
    (E := fun _ => CausalExtractor.ofStmt fun y => C.preExtractor (Fin.last _) y.1 (y.2 C.preHere))
    fun b => CausalRBR.ofClaimReduction (P := C.base) (j := .br d b) ((S.circuit d).red b) (C.domainStmt d) _ _).and_stmt
    fun y => (S.circuit d).fixed (C.domainStmt d y)
  have hjn := CausalRBR.ofClaimProof (P := C.base) (j := .jn d) ((S.circuit d).proof.comap (C.joinStmt d))
    (Set.onStmt (a := C.branchTerm d) (Set.onStmt (a := C.preTerm) rel))
    (CausalExtractor.ofStmt fun z => C.preExtractor (Fin.last _) z.1.1 (z.1.2 C.preHere))
  refine (((hbr.seq hjn fun y f h => ?_).mono (fun _ h => h) fun y f hV => ?_).congr_extractor
    fun c y past => ?_)
  · obtain ⟨hout, hfix⟩ := (S.circuit d).join_claim _ h
    exact ⟨(claimOutN_iff .par _ _ y f).mpr fun b => hout b, hfix⟩
  · change (S.circuit d).proof.V (C.joinStmt d (y, f.left)) (f.right (Leaf.here (IOP.Shape.Idx.jn (S := C.shape) d))) = true
    exact ((S.circuit d).V_eq _ _).trans hV
  · rcases ChIdx.left_or_right c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact CausalExtractor.nodeN_ofStmt .par _ _ c y _
    · rfl

/-- **Causal round-by-round knowledge soundness of a multi-circuit IOP with forked domains**
(module docstring): at the composite verifier, the extractor `extractor`, the state function
`stateFn` and the errors `error`. -/
theorem Sound.base_causal_rbr :
    CausalRBRKnowledgeSound rel C.baseVerifier C.baseExtractor S.baseStateFn S.baseError := by
  have hpre := CausalRBR.ofClaimPhase S.prefixPhase
  have hdom := CausalRBR.nodeN (rel := Set.onStmt (a := C.preTerm) rel) .par C.m
    (E := fun _ => CausalExtractor.ofStmt fun y => C.preExtractor (Fin.last _) y.1 (y.2 C.preHere))
    fun d => S.domain_rbr d
  refine ((hpre.seq_guard hdom (fun x f => C.app.ok x (C.context (x, f)).app = true)
    fun x f g hall hok => ?_).mono (fun _ h => h) fun x f hV => ?_).congr_extractor
      fun c x past => ?_
  · classical
    by_cases hh : AllHold C.holds (fun d => C.app.pub d x (C.context (x, f)).app)
        (C.ext (C.context (x, f)).com (C.context (x, f)).rounds)
    · have hc : C.app.committedCond C.ext (C.context (x, f)) :=
        C.app.committedCond_of_claim C.ext ⟨hok, hh⟩
      by_cases hne : Nonempty C.app.spec.ChallengeIdx
      · exact .inl (.inr ⟨hne, hc⟩)
      · obtain ⟨j⟩ := (C.circuit ⟨0, Nat.pos_of_neZero C.m⟩).joinNonemptyIdx
        refine .inr ⟨ChIdx.inN .par C.m ⟨0, Nat.pos_of_neZero C.m⟩ (ChIdx.right
          ⟨Leaf.here (IOP.Shape.Idx.jn (S := C.shape) ⟨0, Nat.pos_of_neZero C.m⟩), j⟩), ?_⟩
        rw [CausalExtractor.nodeN_ofStmt]
        change (x, C.app.extractor C.ext (Fin.last _) (C.context (x, f)).stmt
          (C.context (x, f)).transcript) ∈ rel
        rw [PhaseStep.extractor_last]
        exact C.app.mem_of_cond hne hc
    · obtain ⟨d, hd⟩ := not_forall.mp hh
      have hb := ((S.circuit d).claim_imp _ (hall d).1 (hall d).2).resolve_right hd
      exact .inl (.inl (S.commit.full _ _ (BadState.bad_orN_of C.m _ _ _ d hb)))
  · have hV : (verifierN .par C.m C.domainV (x, f.left) f.right &&
        C.app.ok x (C.context (x, f.left)).app) = true := hV
    rw [Bool.and_eq_true] at hV
    exact ⟨verifierN_eq_true .par C.m _ _ _ hV.1, hV.2⟩
  · rcases ChIdx.left_or_right c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rfl
    · exact CausalExtractor.nodeN_ofStmt .par _ _ c _ _

/-- **The extractor of the composite** (with grinding at the roles `C.grind`): `baseExtractor`
on the causal past without grinding (`CausalExtractor.dropGrinding`).

Running time: one drop per message of the causal past and one call of `baseExtractor` (its
paragraph); polynomial. This running time is argued here, not proved in Lean. -/
def extractor : CausalExtractor C.P C.term Stmt W := C.baseExtractor.dropGrinding C.grind

/-- **The state function of the composite** (with grinding at the roles `C.grind`,
`CausalStateFn.withGrinding`; T1). Not required to be efficient. -/
def Sound.stateFn : CausalStateFn C.P C.term Stmt := S.baseStateFn.withGrinding C.grind

/-- **The errors of the composite** (with grinding at the roles `C.grind`; T1,
`CausalRBRKnowledgeSoundStmt.withGrinding`): each challenge's error `baseError` times its round's
pass probability (`errWithGrinding`). -/
def Sound.error : ChIdx C.P C.term → ℝ≥0 := errWithGrinding C.grind S.baseError

/-- **Causal round-by-round knowledge soundness of a multi-circuit IOP with forked domains**
(module docstring), with grinding at the roles `C.grind` (T1,
`CausalRBRKnowledgeSoundStmt.withGrinding`, from `Sound.base_causal_rbr`): at the composite
verifier, the extractor `extractor`, the state function `stateFn` and the errors `error`. -/
theorem Sound.causal_rbr :
    CausalRBRKnowledgeSound rel C.verifier C.extractor S.stateFn S.error :=
  CausalRBRKnowledgeSound.withGrinding S.base_causal_rbr C.grind

omit [Inhabited W] in
/-- **Each error is at most its error without grinding** (`errWithGrinding_le`). -/
theorem Sound.error_le_baseError (c : ChIdx C.P C.term) : S.error c ≤ S.baseError c.dropGrinding :=
  errWithGrinding_le C.grind S.baseError c

/-- **The soundness data at grinding points `pts`**: the same data (`IOP.withPoints`; the points
change only the roles, not the components). -/
def Sound.withPoints (pts : List (C.shape.Idx × GrindPoint)) : (C.withPoints pts).Sound where
  circuit := S.circuit
  εapp := S.εapp
  eventBound := S.eventBound

variable (C) in
/-- **The pass probability of challenge `i` of component `j`** at the roles `C.grind`
(`GrindRound.passProb`): `2^-bits` at a ground point, `1` elsewhere. -/
abbrev pass (j : C.shape.Idx) (i : (C.base j).ChallengeIdx) : ℝ≥0 :=
  (C.grind j i.1).passProb

omit [Inhabited W] in
/-- **An application phase's challenge follows a prover round of the prefix** when it follows one
in the phase, or it is the phase's first round and the commit rounds end with a prover round or
are none (then the commitment round precedes it). -/
theorem afterProver_phaseIdx (hc : C.nc = 0 ∨ C.commitRounds.EndsProver)
    {j : C.app.spec.ChallengeIdx} (hj : (j.1 : ℕ) = 0 ∨ C.app.spec.AfterProver j.1) :
    (C.base .pre).AfterProver (C.app.phaseIdx (Com := C.Com) C.commitRounds j).1 := by
  rcases hj with h0 | ha
  · rcases hc with hnc | he
    · exact AfterProver.natAdd_zero (P₁ := commitSpec C.Com) (i := Fin.natAdd C.nc j.1)
        ⟨Nat.one_pos, rfl⟩ (show C.nc + (j.1 : ℕ) = 0 by omega)
    · exact AfterProver.natAdd (AfterProver.natAdd_zero he h0)
  · exact AfterProver.natAdd (AfterProver.natAdd ha)

omit [Inhabited W] in
/-- **The round of a component's one point at it passes with probability at most `2^-bits`**
(`ProtocolSpec.passProb_pointRoles_le`): the point `(j, g)` is the composite's only point of
component `j` at its round, the round is a challenge round after a prover round. -/
theorem pass_le_point {j : C.shape.Idx} {g : GrindPoint} (hmem : (j, g) ∈ C.points)
    (huniq : ∀ p ∈ C.points, p.1 = j → p.2.round = g.round → p.2 = g)
    {i : (C.base j).ChallengeIdx} (hi : (i.1 : ℕ) = g.round)
    (ha : (C.base j).AfterProver i.1) : C.pass j i ≤ (2 ^ g.bits)⁻¹ :=
  passProb_pointRoles_le (List.mem_filterMap.2 ⟨(j, g), hmem, by simp⟩)
    (fun g' hg' hr => by
      obtain ⟨p, hp, hpg⟩ := List.mem_filterMap.1 hg'
      split_ifs at hpg with hpj
      cases hpg
      exact huniq p hp hpj hr) hi i.2 ha

omit [Inhabited W] in
/-- **The errors with grinding sum to** the prefix's, every branch's and every join's errors, each
times its round's pass probability (`errWithGrinding_errNode`, `sum_errWithGrinding_errLeaf`). -/
theorem Sound.sum_error :
    ∑ c, S.error c = ∑ i, S.preError i * C.pass .pre i +
      ∑ d, ((∑ b, ∑ j, (S.circuit d).εb b j * C.pass (.br d b) j) +
        ∑ j, (S.circuit d).εj j * C.pass (.jn d) j) := by
  rw [Sound.error, Sound.baseError, errWithGrinding_errNode, sum_errNode,
    sum_errWithGrinding_errLeaf, errWithGrinding_errN, IOP.sum_errN]
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  rw [errWithGrinding_errNode, sum_errNode, errWithGrinding_errN, IOP.sum_errN]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ =>
      sum_errWithGrinding_errLeaf (P := C.base) (j := .br d b) C.grind _)
    (sum_errWithGrinding_errLeaf (P := C.base) (j := .jn d) C.grind _)

omit [Inhabited W] in
/-- **The prefix's errors with grinding sum to at most** the commit rounds' and the application
phase's errors, each phase challenge times its round's pass probability
(`PhaseStep.sum_committedError_mul_le`). -/
theorem Sound.sum_preError_mul_le :
    ∑ i, S.preError i * C.pass .pre i ≤
      ∑ d, ∑ j, (S.circuit d).εc j +
        ∑ j, S.εapp j * C.pass .pre (C.app.phaseIdx (Com := C.Com) C.commitRounds j) := by
  have h := PhaseStep.sum_committedError_mul_le (A := C.app) (Com := C.Com) (R := C.commitRounds)
    (ProtocolSpec.errN C.m fun d => (S.circuit d).εc) S.εapp (C.pass .pre)
    fun _ => GrindRound.passProb_le_one _
  rwa [ProtocolSpec.sum_errN] at h

omit [Inhabited W] in
/-- **Bounds on every domain's errors with grinding bound the composite's summed errors**, with
the application phase's errors with grinding (`Sound.sum_error`, `Sound.sum_preError_mul_le`;
a branch's pass probability is at most `1`). -/
theorem Sound.sum_error_le_of {β : Fin C.m → ℝ≥0}
    (h : ∀ d, ∑ j, (S.circuit d).εc j +
      ((∑ b, ∑ j, (S.circuit d).εb b j) + ∑ j, (S.circuit d).εj j * C.pass (.jn d) j) ≤ β d) :
    ∑ c, S.error c ≤ ∑ d, β d +
      ∑ j, S.εapp j * C.pass .pre (C.app.phaseIdx (Com := C.Com) C.commitRounds j) := by
  rw [S.sum_error]
  refine (add_le_add S.sum_preError_mul_le le_rfl).trans ?_
  rw [add_right_comm, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun d _ => (add_le_add le_rfl (add_le_add
    (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right zero_le (GrindRound.passProb_le_one _)) le_rfl)).trans (h d)) le_rfl

omit [Inhabited W] in
/-- **A bound on every round's error with grinding**: the domains' commit rounds, the application
phase's errors with grinding, every branch's errors and every join's errors with grinding. -/
theorem Sound.error_le_of {δ : ℝ≥0} (hcommit : ∀ d j, (S.circuit d).εc j ≤ δ)
    (happ : ∀ j, S.εapp j * C.pass .pre (C.app.phaseIdx (Com := C.Com) C.commitRounds j) ≤ δ)
    (hbranch : ∀ d b j, (S.circuit d).εb b j ≤ δ)
    (hjoin : ∀ d j, (S.circuit d).εj j * C.pass (.jn d) j ≤ δ) : ∀ c, S.error c ≤ δ := by
  rw [Sound.error, Sound.baseError, errWithGrinding_errNode, errWithGrinding_errN]
  refine errNode_le (fun ⟨.here _, i⟩ => PhaseStep.committedError_mul_le (A := C.app)
      (w := C.pass .pre) (fun _ => GrindRound.passProb_le_one _)
      (ProtocolSpec.errN_le fun d j => hcommit d j) happ ⟨i.1, i.2⟩)
    (IOP.errN_le .par C.m fun d => ?_)
  rw [errWithGrinding_errNode, errWithGrinding_errN]
  exact errNode_le (IOP.errN_le .par (C.circuit d).nb fun b c =>
      (errWithGrinding_le C.grind _ c).trans (errLeaf_le (P := C.base) (j := .br d b) (hbranch d b) c.dropGrinding))
    fun ⟨.here _, j⟩ => hjoin d ⟨j.1, j.2⟩

end Extraction

end RealizedProgram.ProofSystem.IOP

end GordieHowe
