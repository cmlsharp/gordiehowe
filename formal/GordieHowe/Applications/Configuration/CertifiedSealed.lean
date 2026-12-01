-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.Applications.Configuration.Sealed

public section

/-!
# The sealed facts of a configuration from a certified program

At a sealed program (its figures' `sealing = .sealed`) the configuration of a certified program
(`ofCertified`, `ofCertifiedWith`) has the facts its sealed argument needs (`SealedFacts`):

* its seal form is the figures' (`Configuration.sealing`), so `.sealed`;
* the figures' rounds count the seal leaf's round and their verifier queries cover the sealed
  verifier's, from the program's figures' check (`ProgramFigures.Check.rounds_sealed`,
  `ProgramFigures.Check.kq_ge_sealed`), which states the rounds and queries with the seal's added;
* the honest prover's completeness events have together probability at most the strategy's error,
  from the end-to-end bound of the forked domains
  (`RealizedProgram.ProofSystem.FieldBranches.errorBound_honestAt`) at the strategy's completeness.
-/

namespace GordieHowe.Configuration

open IOP RealizedProgram RealizedProgram.ProofSystem
open scoped NNReal

variable {P : ProofParams} {ir : RealizedProgram} {I : Interp}
  {W : Type} {S : KnowledgeStateFunction (ir.sourceVerifier I)} {Stmt W' HonestIn : Type}
  [DecidableEq Stmt] [Inhabited W] (cp : CertifiedProgram P ir I) (src : SourceFront cp W S)

/-- **The sealed facts of `ofCertified` at a sealed program** (module docstring). -/
theorem ofCertified_sealedFacts (F : Frontend cp src Stmt W' HonestIn) (ps : ParamSet)
    (errorSum : ℕ) (hs : cp.figures.sealing = .sealed) :
    (ofCertified cp src F ps errorSum).SealedFacts where
  sealing_eq := hs
  rounds_lt C := cp.figuresOk.rounds_sealed (B := C)
    (Lw := CertifiedSource.forkLowering cp src C) (f := F.stmtOf) (cp.sealing.symm.trans hs)
  kq_ge_sealed C := cp.figuresOk.kq_ge_sealed (B := C)
    (Lw := CertifiedSource.forkLowering cp src C) (f := F.stmtOf) (cp.sealing.symm.trans hs)
  errorBound C _ _ H := ((C.fieldBranches cp.ready).errorBound_honestAt
    (CertifiedSource.forkLowering cp src C) (C.fieldHonestDomains cp.ready)
    (C.fieldForkHonestDomains cp.ready) H.toHonestCore H.complete).comap F.stmtOf

/-- **The sealed facts of `ofCertifiedWith` at a sealed program** (`ofCertified_sealedFacts` at the
checked statements). -/
theorem ofCertifiedWith_sealedFacts (F : FrontendWith cp src Stmt W' HonestIn) (ps : ParamSet)
    (errorSum : ℕ) (hs : cp.figures.sealing = .sealed) :
    (ofCertifiedWith cp src F ps errorSum).SealedFacts where
  sealing_eq := hs
  rounds_lt C := cp.figuresOk.rounds_sealedWith (B := C)
    (Lw := CertifiedSource.forkLowering cp src C) (f := F.stmtOf) (cp.sealing.symm.trans hs) F.ok
  kq_ge_sealed C := cp.figuresOk.kq_ge_sealedWith (B := C)
    (Lw := CertifiedSource.forkLowering cp src C) (f := F.stmtOf) (cp.sealing.symm.trans hs) F.ok
  errorBound C _ _ H := ((C.fieldBranches cp.ready).errorBound_honestAt
    (CertifiedSource.forkLowering cp src C) (C.fieldHonestDomains cp.ready)
    (C.fieldForkHonestDomains cp.ready) H.toHonestCore H.complete).comapWith F.stmtOf F.ok

end GordieHowe.Configuration
