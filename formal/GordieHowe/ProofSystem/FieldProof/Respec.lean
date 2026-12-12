-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.FieldProof.Part
public import GordieHowe.Model.IOP.MsgEquiv

@[expose] public section

/-!
# A masked reduction with its messages renamed

A masked reduction `M` and a protocol `P` whose messages are equivalent to those of `M.spec`
round by round (`IOP.ProtocolSpec.MsgEquiv`) give the masked reduction on `P` that reads every
transcript through the equivalence (`MaskedReduction.respec`): the same rows, product triples and
claims at the mapped transcript. Its output holds exactly when `M`'s holds at the mapped transcript
(`MaskedReduction.outHolds_respec`), and the objects of `M` carry over with the same content:

* soundness with the error of each challenge round that of the same round of `M`
  (`MaskedReduction.Sound.respec`, through `IOP.ClaimReduction.comapEquiv`);
* the simulator, the same coins with the simulated transcript mapped back
  (`MaskedReduction.Sim.respec`);
* the honest prover, the same pads, commitment and completeness, its transcript mapped back,
  simulated by the mapped simulator (`MaskedReduction.Honest.respec`);
* a part, with the same relation and charges (`Part.respec`), and how cells commit the honest
  prover (`Part.Commits.respec`).

Two masked reductions that differ only by how their messages are typed are thereby related with
everything a domain's proof reads: the verifier's rows and claims, the round errors, the
simulator's law and the honest prover's.
-/

namespace GordieHowe.FieldProof

open IOP IOP.ProtocolSpec
open scoped NNReal

variable {F ι : Type} [Field F] [Fintype ι] {Pub Wit Z : Type} {cells : Wit → ι → F} {nc : ℕ}

namespace MaskedReduction

variable (M : MaskedReduction F ι Pub Wit cells Z nc) {n' : ℕ} {P : ProtocolSpec n'}
  [∀ i, Fintype (P.Challenge i)] [∀ i, DecidableEq (P.Challenge i)]
  [∀ i, Inhabited (P.Challenge i)]

/-- **The masked reduction `M` on the protocol `P`** whose messages are equivalent to those of
`M.spec` at an equal length (`g`; at the same length an equivalence `MsgEquiv`, `MsgEquiv.toLen`):
the rows, product triples and claims of `M` at the mapped transcript. -/
def respec (g : P.MsgEquivLen M.spec) : MaskedReduction F ι Pub Wit cells Z nc where
  n := n'
  spec := P
  Lin := M.Lin
  linear p tr := M.linear p (g.transcript tr)
  Q := M.Q
  products := M.products
  claims p tr := M.claims p (g.transcript tr)

variable {M} (g : P.MsgEquivLen M.spec)

/-- **The output of the renamed reduction holds** exactly when `M`'s holds at the mapped
transcript. -/
theorem outHolds_respec (view : (ι → F) → Z → F) (p : Pub)
    (tr : P.Transcript (Fin.last n')) (x : ι → F) :
    (M.respec g).OutHolds view p tr x ↔ M.OutHolds view p (g.transcript tr) x :=
  ⟨fun h => ⟨h.rows, h.claims⟩, fun h => ⟨h.rows, h.claims⟩⟩

/-- **Soundness of `M` gives soundness of the renamed reduction** for the same relation, with the
error of each challenge round that of the same round of `M` (`ClaimReduction.comapLen`). -/
def Sound.respec {view : (ι → F) → Z → F} {sat : Pub → Wit → Prop}
    {ε : M.spec.ChallengeIdx → ℝ≥0} (S : M.Sound view sat ε) :
    (M.respec g).Sound view sat (ε ∘ g.chalIdx) where
  reduction := S.reduction.comapLen g
  claim_iff p w := (S.reduction.comapLen_claim g ⟨p, w⟩).to_iff.trans (S.claim_iff p w)
  claimOut_iff p w tr := (S.reduction.comapLen_claimOut g ⟨p, w⟩ tr).to_iff.trans
    ((S.claimOut_iff p w (g.transcript tr)).trans (outHolds_respec g view p tr (cells w)).symm)

/-- **The simulator of `M` as one of the renamed reduction**: the same coins, the transcript
simulated at the mapped challenges, mapped back (`TranscriptSim.comapLen`).

Running time: that of `S`, plus mapping the challenges and the transcript through `g` once per
round. This running time is argued here, not proved in Lean. -/
def Sim.respec (S : M.Sim) : (M.respec g).Sim :=
  S.comapLen g

/-- **The honest prover of `M` as one of the renamed reduction**, simulated by the renamed
simulator: the same pads and commitment, the transcript at the mapped challenges mapped back
(`CausalTranscript.comapLen`). -/
def Honest.respec {view : (ι → F) → Z → F} {In : Type} {dom : Pub → In → Prop} {S : M.Sim}
    (H : M.Honest view In dom S) : (M.respec g).Honest view In dom (Sim.respec g S) where
  Pads := H.Pads
  prover p x π := (H.prover p x π).comapLen g
  Commits := H.Commits
  complete p x hx π w hw ch := by
    refine (outHolds_respec g view p _ (cells w)).mpr ?_
    have e := (congrArg g.transcript (CausalTranscript.comapLen_transcript (H.prover p x π) g ch)).trans
      (Equiv.apply_symm_apply g.transcript _)
    exact (congrArg (fun t => M.OutHolds view p t (cells w)) e).mpr
      (H.complete p x hx π w hw (g.challenges ch))
  identDistrib p x ch := by
    have e : (fun π => ((H.prover p x π).comapLen g).transcript ch) =
        g.transcript.symm ∘ fun π => (H.prover p x π).transcript (g.challenges ch) :=
      funext fun π => CausalTranscript.comapLen_transcript (H.prover p x π) g ch
    exact (congrArg (fun f => f =ᵈ (Sim.respec g S).sim p ch) e).mpr
      ((H.identDistrib p x (g.challenges ch)).comp g.transcript.symm)

omit [∀ i, Fintype (P.Challenge i)] [∀ i, DecidableEq (P.Challenge i)]
  [∀ i, Inhabited (P.Challenge i)] in
/-- **Renaming along the identity changes nothing.** -/
@[simp] theorem respec_refl (M : MaskedReduction F ι Pub Wit cells Z nc) :
    M.respec (MsgEquiv.refl M.spec).toLen = M := rfl

/-- **Two masked reductions in sequence, each renamed, are the sequence renamed** along the
appended equivalence (`MsgEquivLen.append`): the same rows and claims. Their errors
(`MsgEquivLen.appendError_comp_chalIdx`) and honest transcripts
(`IOP.CausalTranscript.comapLen_append`) then agree as well. -/
theorem respec_append {n₁ n₂ n₁' n₂' : ℕ} (A : MaskedReduction F ι Pub Wit cells Z n₁)
    (B : MaskedReduction F ι Pub Wit cells Z n₂) {P₁ : ProtocolSpec n₁'} {P₂ : ProtocolSpec n₂'}
    [∀ i, Fintype (P₁.Challenge i)] [∀ i, DecidableEq (P₁.Challenge i)]
    [∀ i, Inhabited (P₁.Challenge i)] [∀ i, Fintype (P₂.Challenge i)]
    [∀ i, DecidableEq (P₂.Challenge i)] [∀ i, Inhabited (P₂.Challenge i)]
    (g₁ : P₁.MsgEquivLen A.spec) (g₂ : P₂.MsgEquivLen B.spec) :
    (A.respec g₁).append (B.respec g₂) = (A.append B).respec (g₁.append g₂) := by
  have hl : ∀ tr : (P₁ ++ P₂).Transcript (Fin.last (n₁' + n₂')),
      g₁.transcript tr.left = ((g₁.append g₂).transcript tr).left := fun tr =>
    (MsgEquivLen.transcript_left g₁ g₂ tr).symm
  have hr : ∀ tr : (P₁ ++ P₂).Transcript (Fin.last (n₁' + n₂')),
      g₂.transcript tr.right = ((g₁.append g₂).transcript tr).right := fun tr =>
    (MsgEquivLen.transcript_right g₁ g₂ tr).symm
  simp only [append, respec, MaskedRowReduction.append, hl, hr]
  congr 2
  funext p tr
  exact congrArg₂ Sum.elim (congrArg (A.linear p) (hl tr)) (congrArg (B.linear p) (hr tr))

/-! ### A list of masked reductions, each renamed -/

section List

variable {β : Type} {ncOf : β → ℕ} (M : (b : β) → MaskedReduction F ι Pub Wit cells Z (ncOf b))
  {nOf : β → ℕ} {P : (b : β) → ProtocolSpec (nOf b)} [∀ b i, Fintype ((P b).Challenge i)]
  [∀ b i, DecidableEq ((P b).Challenge i)] [∀ b i, Inhabited ((P b).Challenge i)]
  (g : (b : β) → (P b).MsgEquivLen (M b).spec)

/-- **The appended equivalence of a list's renamings** (`MsgEquivLen.append` over the list). -/
def ofListEquiv : (l : List β) →
    (ofList (fun b => (M b).respec (g b)) l).spec.MsgEquivLen (ofList M l).spec
  | [] => (MsgEquiv.refl _).toLen
  | b :: l => (g b).append (ofListEquiv l)

/-- **A list of masked reductions, each renamed, is the list renamed** along `ofListEquiv`. -/
theorem ofList_respec : (l : List β) →
    ofList (fun b => (M b).respec (g b)) l = (ofList M l).respec (ofListEquiv M g l)
  | [] => rfl
  | b :: l => (congrArg ((M b).respec (g b)).append (ofList_respec l)).trans
      (respec_append (M b) (ofList M l) (g b) (ofListEquiv M g l))

end List

end MaskedReduction

namespace Part

variable {M : MaskedReduction F ι Pub Wit cells Z nc} {n' : ℕ} {P : ProtocolSpec n'}
  [∀ i, Fintype (P.Challenge i)] [∀ i, DecidableEq (P.Challenge i)]
  [∀ i, Inhabited (P.Challenge i)] (g : P.MsgEquivLen M.spec) {view : (ι → F) → Z → F}

/-- **A part on `M` as one of the renamed reduction**: the same relation and charges, the error of
each challenge round that of the same round of `M`. -/
noncomputable def respec (A : Part M view) : Part (M.respec g) view where
  sat := A.sat
  error := A.error ∘ g.chalIdx
  sound := A.sound.respec g
  charges := A.charges
  bounds :=
    { max_le := fun j => A.bounds.max_le (g.chalIdx j)
      sum_le := le_trans (le_of_eq (Equiv.sum_comp g.chalIdx A.error)) A.bounds.sum_le }

/-- **How cells commit the honest prover of `M` commits the renamed one**: the same pad values,
reads and commitment. -/
def Commits.respec {In : Type} {dom : Pub → In → Prop} {S : M.Sim}
    {H : M.Honest view In dom S} {Pd : Type} {pad : Pd → ι} (C : Part.Commits H pad) :
    Part.Commits (H.respec g) pad where
  padValue := C.padValue
  reads := C.reads
  commits := C.commits

end Part

end GordieHowe.FieldProof
