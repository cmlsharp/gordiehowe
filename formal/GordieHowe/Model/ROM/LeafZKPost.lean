-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.ROM.LeafZK
public import GordieHowe.Model.ROM.NIZKPost

@[expose] public section

/-!
# Kernels followed by an oracle program

A programming kernel, a leaf kernel, and their simulators and lifted provers followed by an oracle
program `f` on the proof, run against the oracle in force after the reply's assignments
(`Kernel.post`, `LeafKernel.post`). The laws of a leaf kernel are kept when `f` reads the oracle
only at inputs without a salt of the slot (`LeafKernel.Laws.post`), and the reply of a
post-processed kernel is the reply of the kernel post-processed (`kernelReply_post`), so the
leaf-kernel argument of query-counted zero knowledge (`zeroKnowledgeQueryBounded_of_leafKernel`)
applies to the post-processed prover and simulator at the hypotheses of the original ones.
-/

namespace GordieHowe.ROM.NIZK

open GordieHowe.Quantum GordieHowe.QROM

variable {X Y Stmt Wit Proof Proof' : Type} [DecidableEq X]
  (f : Stmt → Proof → OracleProg X Y Proof')

/-- **A kernel followed by `f`**: the reply's proof post-processed by `f` against the oracle after
the reply's assignments, the assignments kept. -/
def Kernel.post {C : Type} (K : Kernel X Y Stmt Wit Proof C) : Kernel X Y Stmt Wit Proof' C :=
  fun req O c => ⟨(f req.stmt (K req O c).proof).run (O.reprogram (K req O c).assignments),
    (K req O c).assignments⟩

theorem _root_.GordieHowe.NARG.SimulatorFn.toKernel_post {C : Type}
    (S : NARG.SimulatorFn X Y Stmt Proof C) :
    (S.post f).toKernel (Wit := Wit) = (S.toKernel (Wit := Wit)).post f :=
  rfl

theorem Kernel.toSimulator_post {C : Type} [Nonempty C] (K : Kernel X Y Stmt Wit Proof C) :
    (K.post f).toSimulator = K.toSimulator.post fun r => f r.stmt :=
  rfl

omit [DecidableEq X] in
theorem _root_.GordieHowe.NARG.ProverFn.liftReq_post {Coins : Type}
    (P : NARG.ProverFn X Y Stmt Wit Proof Coins) :
    (P.post f).liftReq = P.liftReq.post fun r => f r.stmt :=
  rfl

/-- **The reply of a post-processed kernel** is the kernel's reply with its proof post-processed
against the oracle after it. -/
theorem kernelReply_post [Fintype X] [Fintype Y] [Nonempty Y] (rel : Stmt → Wit → Prop)
    [DecidableRel rel] {C : Type} (K : Kernel X Y Stmt Wit Proof C) (c : C)
    (req : ProofQuery Stmt Wit) (O : X → Y) :
    kernelReply rel (K.post f) c req O =
      (fun r : EnvReply Proof (X → Y) =>
        (⟨r.response.map fun π => (f req.stmt π).run r.state, r.state⟩ :
          EnvReply Proof' (X → Y))) (kernelReply rel K c req O) := by
  unfold kernelReply Kernel.post
  split_ifs <;> rfl

/-- **A leaf kernel followed by `f`**: the reply post-processed (`Kernel.post` of its reply), the
same hidden positions and leaf inputs. -/
def LeafKernel.post {Cm Pos N : Type} (L : LeafKernel X Y Stmt Wit Proof Cm Pos N) :
    LeafKernel X Y Stmt Wit Proof' Cm Pos N where
  run req O m ν d := ⟨(f req.stmt (L.run req O m ν d).proof).run
      (O.reprogram (L.run req O m ν d).assignments), (L.run req O m ν d).assignments⟩
  hidden := L.hidden
  point := L.point

theorem LeafKernel.kL_post {Cm Pos N : Type} (L : LeafKernel X Y Stmt Wit Proof Cm Pos N) :
    (L.post f).kL = L.kL.post f :=
  rfl

theorem LeafKernel.kD_post {Cm Pos N : Type} (L : LeafKernel X Y Stmt Wit Proof Cm Pos N) :
    (L.post f).kD = L.kD.post f :=
  rfl

/-- **The laws of a leaf kernel are kept by a post-processing that reads the oracle only at
inputs without a salt of the slot.** -/
theorem LeafKernel.Laws.post {Cm Pos N : Type} {L : LeafKernel X Y Stmt Wit Proof Cm Pos N}
    {nsalt : X → Option N} {pub : Finset N} (h : L.Laws nsalt pub)
    (hf : ∀ x π (O O' : X → Y), (∀ y, nsalt y = none → O y = O' y) →
      (f x π).run O = (f x π).run O') :
    (L.post f).Laws nsalt pub where
  point_salt := h.point_salt
  run_digests req O m ν d d' hd := by
    simp only [LeafKernel.post, h.run_digests req O m ν d d' hd]
  run_salts req O m ν ν' d hν := by
    simp only [LeafKernel.post, h.run_salts req O m ν ν' d hν]
  run_oracle req O O' m ν d hO := by
    simp only [LeafKernel.post, h.run_oracle req O O' m ν d hO]
    congr 1
    refine hf _ _ _ _ fun y hy => ?_
    have hag : AgreeOff {y | nsalt y ≠ none} O O' := fun y hy' => hO y (Or.inl (by simpa using hy'))
    exact hag.reprogram _ y (by simpa using hy)
  assignment_salt req O m ν d := h.assignment_salt req O m ν d

end GordieHowe.ROM.NIZK
