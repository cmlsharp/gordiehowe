-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.RingInsider
public import GordieHowe.Applications.Ring.RingForgerMUBound
public import GordieHowe.Model.Signature.MultiUserTableForger

@[expose] public section

/-!
# The zero-knowledge route's forger as a multi-user forger

The success probability of the forger of the zero-knowledge route (`zkForgerTerm`,
`zkForgerSuccess`, `GordieHowe/Applications/Ring/RingInsider.lean`) of an argument read at a
statement map, bounded by the success probability in MU-EUF-CMA^corr of an explicit multi-user
forger (`zkForger`), by the bridge statement (`Quantum.extBridge`). The simulation-extraction
adversary `seAlg` is the adversary absorbed with the table of the users' key coins through `seTwo`,
its output read as a claim; its extraction run (`ClaimCheck.extAdv` at the argument's claim check,
encoding and pad) is the extraction run of the table form (`Quantum.extRun`) of the adversary at
that table, with the expansion and the default read at the empty table, so that only the table
holds key coins; the multi-user forger runs the compressed-oracle simulation of its bridge
(`Signature.tableForger`), the corruptions among the adversary's first `Q` requests asked of the
multi-user challenger, and reads its candidate through a list form `extL` of the database extractor.

- `Quantum.AdaptiveIAlg.simProb_expandAdv_composeBothOut_mapOut`,
  `Quantum.AdaptiveIAlg.simProb_expandAdv_mapOut_cross`, `Quantum.AdaptiveIAlg.insertTabM`,
  `Quantum.AdaptiveIAlg.dropTabM`, `NARG.QROM.simExtractionExpansionFor_mapOut_next_congr`: the
  crossing from the registers of an adversary with its output read through a map to the
  adversary's.
- `Quantum.AdaptiveIAlg.choice_comp_congr`, `Quantum.AdaptiveIAlg.dropTabM_defaultOut_congr`,
  `NARG.QROM.simExtractionExpansionFor_absorbTab_next_congr`,
  `NARG.QROM.simExtractionExpansionFor_insertTabM_next_congr`: the default output and the
  extraction expansion of the table form do not depend on the table.
- `RingSignature.Insider.simProb_extAdv_seAlg_eq`: one term of `zkForgerSuccess` as an extraction
  run of the table form.
- `seAlgQ`, `forgerWinsQ`, `zkExp`, `zkDefault`, `simProb_extAdv_seAlg_eq_zk`: the objects at any
  adversary, and the term with the expansion and the default at the empty table.
- `zk_bridge_requests`: every multi-user request of the forger is `publicKey 0` or a corruption
  among the adversary's first `Q` requests.
- `ZKCand`, `zkCands`, `zkCandTest`, `zkReadout`, `zkCand_of_forgerWinsQ`, `forgesReq_zkReadout`:
  the forger's readout (the first extracted candidate passing a decided test) and its win.
- `zkAux`, `zkForger`, `zkSum`, `sum_simProb_extAdv_le_muEufProb`: the multi-user forger and the
  bound on the averaged win.
- `BaseSigner.noRefusal`, `unitPub`: the empty refusal predicate and the unit public value.
- `zkPsim`, `zkQ'`, `zkForgerTerm_le_muEufProb`: `zkForgerTerm` bounded by `muEufProb zkForger`
  with `zkQ'` requests from a schedule bound.
- `insiderForgeProb_le_zk_muEufProb_of`, `insiderForgeProb_le_zk_muEufProb_refuseAvg_of`:
  `insiderForgeProb_le_zk` and `insiderForgeProb_le_zk_refuseAvg` with the multi-user forger, at the
  properties they read; `insiderForgeProb_le_zk_muEufProb` (the headline) and
  `insiderForgeProb_le_zk_muEufProb_refuseAvg` over the bundle `NARG.QROM.RingArgumentFacts`.
-/

namespace GordieHowe

open Quantum QROM
open scoped ENNReal

namespace Quantum.AdaptiveIAlg

variable {m k e : ℕ} {Req Resp O O' : Type} [Fintype Req] [DecidableEq Req] [Fintype Resp]
  [DecidableEq Resp]

/-- **The extraction run of an adversary with its output read through a map** is that of the
adversary (`composeBothOut_mapOut_tp`: the trace-preserving composition does not read the
output). -/
theorem simProb_expandAdv_composeBothOut_mapOut
    {shA : AlgShape (Bits m) (XOut k e) Req Resp} (A : AdaptiveIAlg shA O) (f : O → O')
    (C : Challenger (Bits m) (XOut k e) Req Resp)
    (Ex : Expansion (Bits m) (Out k e) ((A.mapOut f).toTPKindAlg.CW C)) (kq : ℕ)
    (d : (A.mapOut f).toTPKindAlg.CW C)
    (W : (A.mapOut f).toTPKindAlg.CW C → DB (Bits m) (Out k e) → Prop) :
    simProb (outEquiv k e) (expandAdv (outEquiv k e) Ex kq
        ((((A.mapOut f).toTPKindAlg.composeBothOut C id).toQueryAlgCoh).mapOut (·.getD d))) W =
      simProb (outEquiv k e) (expandAdv (outEquiv k e) Ex kq
        (((A.toTPKindAlg.composeBothOut C id).toQueryAlgCoh).mapOut (·.getD d))) W := by
  rw [composeBothOut_mapOut_tp]

/-- **The extraction run of an adversary with its output read through a map, crossed to the
adversary's registers**: for an expansion `Ex` and an event `W` of the registers of `A.mapOut f`,
a map `drop` of `A`'s registers and a reinsertion `insM` back into those of `A.mapOut f` under
which `Ex` and `W` are invariant (`hEx`, `hW`), and `g o = drop (o.getD d)`, the probability of
`W` is that of `W ∘ insM` of `A`'s run read through `g` and expanded by `Ex ∘ insM`. -/
theorem simProb_expandAdv_mapOut_cross {shA : AlgShape (Bits m) (XOut k e) Req Resp} (A : AdaptiveIAlg shA O)
    (f : O → O') (C : Challenger (Bits m) (XOut k e) Req Resp)
    (Ex : Expansion (Bits m) (Out k e) ((A.mapOut f).toTPKindAlg.CW C)) (kq : ℕ)
    (d : (A.mapOut f).toTPKindAlg.CW C)
    (W : (A.mapOut f).toTPKindAlg.CW C → DB (Bits m) (Out k e) → Prop) {R : Type}
    (drop : A.toTPKindAlg.CW C → R) (insM : R → (A.mapOut f).toTPKindAlg.CW C)
    (g : Option (A.toTPKindAlg.CW C) → R) (hg : ∀ o, g o = drop (o.getD d))
    (hEx : ∀ c : A.toTPKindAlg.CW C, Ex.next (insM (drop c)) = Ex.next c)
    (hW : ∀ (c : A.toTPKindAlg.CW C) D, W (insM (drop c)) D ↔ W c D) :
    simProb (outEquiv k e) (expandAdv (outEquiv k e) Ex kq
        ((((A.mapOut f).toTPKindAlg.composeBothOut C id).toQueryAlgCoh).mapOut (·.getD d))) W =
      simProb (outEquiv k e) (expandAdv (outEquiv k e) ⟨fun r => Ex.next (insM r)⟩ kq
        (((A.toTPKindAlg.composeBothOut C id).toQueryAlgCoh).mapOut g))
        (fun r D => W (insM r) D) := by
  rw [simProb_expandAdv_composeBothOut_mapOut]
  exact simProb_expandAdv_mapOut_ins _ drop insM d g hg Ex hEx kq W hW

section Insert

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Req₁ Resp₁ Req₂ Resp₂ : Type} [Fintype Req₁] [DecidableEq Req₁] [Fintype Resp₁]
  [DecidableEq Resp₁] [Fintype Req₂] [DecidableEq Req₂] [Fintype Resp₂] [DecidableEq Resp₂]
  [Inhabited Req₁]

/-- **The composed registers of the adversary absorbed with a table, its output read through a
map**, from the table-free registers: the table register set to `tab` (`insertTab` at the
registers of `(A₀.absorbTab F tab).mapOut f`). -/
def insertTabM {shA₀ : AlgShape (Bits m) (XOut k e) Req Resp} (A₀ : AdaptiveIAlg shA₀ O)
    (C₁ : Challenger (Bits m) (XOut k e) Req₁ Resp₁)
    (F : TwoRelay Req Resp Req₁ Resp₁ Req₂ Resp₂) (tab : A₀.OuterTab Req₂ Resp₂) (f : O → O')
    (c : ExtReg A₀ C₁ Req₂ Resp₂) : ((A₀.absorbTab F tab).mapOut f).toTPKindAlg.CW C₁ :=
  ⟨((((c.adv.1.1.1, tab), c.adv.1.1.2), c.adv.1.2), c.adv.2), c.chal⟩

/-- **The table-free registers of the adversary absorbed with a table, its output read through a
map** (`dropTabCW` at the registers of `(A₀.absorbTab F tab).mapOut f`). -/
def dropTabM {shA₀ : AlgShape (Bits m) (XOut k e) Req Resp} (A₀ : AdaptiveIAlg shA₀ O)
    (C₁ : Challenger (Bits m) (XOut k e) Req₁ Resp₁)
    (F : TwoRelay Req Resp Req₁ Resp₁ Req₂ Resp₂) (tab : A₀.OuterTab Req₂ Resp₂) (f : O → O')
    (v : ((A₀.absorbTab F tab).mapOut f).toTPKindAlg.CW C₁) : ExtReg A₀ C₁ Req₂ Resp₂ :=
  ⟨(((v.adv.1.1.1.1, v.adv.1.1.2), v.adv.1.2), v.adv.2), v.chal⟩

/-- **A function of a chosen element, across equal types**: for `h : α = β`, functions `φ` and
`ψ` agreeing along the cast give the same value at the chosen elements. -/
theorem choice_comp_congr {α β Z : Type} (h : α = β) (hα : Nonempty α) (hβ : Nonempty β)
    (φ : α → Z) (ψ : β → Z) (hφ : ∀ a, φ a = ψ (cast h a)) :
    φ (Classical.choice hα) = ψ (Classical.choice hβ) := by
  subst h
  exact hφ _

/-- **The default output of the extraction run with the table dropped does not depend on the
table.** -/
theorem dropTabM_defaultOut_congr {shA₀ : AlgShape (Bits m) (XOut k e) Req Resp} (A₀ : AdaptiveIAlg shA₀ O)
    (C₁ : Challenger (Bits m) (XOut k e) Req₁ Resp₁)
    (F : TwoRelay Req Resp Req₁ Resp₁ Req₂ Resp₂) (tab tab' : A₀.OuterTab Req₂ Resp₂)
    (f : O → O') :
    dropTabM A₀ C₁ F tab f
        ((((A₀.absorbTab F tab).mapOut f).toTPKindAlg.composeBothOut C₁ id).defaultOut) =
      dropTabM A₀ C₁ F tab' f
        ((((A₀.absorbTab F tab').mapOut f).toTPKindAlg.composeBothOut C₁ id).defaultOut) := by
  show dropTabM A₀ C₁ F tab f
      ((((A₀.absorbTab F tab).mapOut f).toTPKindAlg.composeBothOut C₁ id).out
        (Classical.choice (((A₀.absorbTab F tab).mapOut f).toTPKindAlg.composeBothOut C₁
          id).init.nonempty).1) =
    dropTabM A₀ C₁ F tab' f
      ((((A₀.absorbTab F tab').mapOut f).toTPKindAlg.composeBothOut C₁ id).out
        (Classical.choice (((A₀.absorbTab F tab').mapOut f).toTPKindAlg.composeBothOut C₁
          id).init.nonempty).1)
  exact choice_comp_congr
    (α := QueryReg (((A₀.absorbTab F tab).mapOut f).toTPKindAlg.composeBothOut C₁ id).V 1
      (Bits m) (XOut k e))
    (β := QueryReg (((A₀.absorbTab F tab').mapOut f).toTPKindAlg.composeBothOut C₁ id).V 1
      (Bits m) (XOut k e)) rfl _ _
    (fun a => dropTabM A₀ C₁ F tab f
      ((((A₀.absorbTab F tab).mapOut f).toTPKindAlg.composeBothOut C₁ id).out a.1))
    (fun a => dropTabM A₀ C₁ F tab' f
      ((((A₀.absorbTab F tab').mapOut f).toTPKindAlg.composeBothOut C₁ id).out a.1))
    fun _ => rfl

end Insert

end Quantum.AdaptiveIAlg

/-! ### The extraction expansion reads the claim and the challenger's registers -/

namespace NARG.QROM

variable {m k e : ℕ} {Qy X Pf X' R SC O : Type} [Fintype X'] [DecidableEq X'] [Fintype R]
  [DecidableEq R] [Fintype SC] [DecidableEq SC]
  (enc : Qy → Bits m) (pad : Bits m) (prog : X → Pf → GordieHowe.OracleProg Qy (Out k e) Unit)

/-- **The extraction expansion of an adversary with its output read through a map sees only the
claim and the challenger's registers**: two composed registers, of `A.mapOut f` and of `A`, with
the same claim and the same challenger's registers have the same next queries. -/
theorem simExtractionExpansionFor_mapOut_next_congr
    {shA : AlgShape (Bits m) (XOut k e) X' R} (A : AdaptiveIAlg shA O)
    (f : O → NARG.Claim X Pf)
    (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q : ℕ)
    (v : (A.mapOut f).toTPKindAlg.CW (simExtChallenger Psim Q))
    (v' : A.toTPKindAlg.CW (simExtChallenger Psim Q))
    (h1 : f (A.out v.adv.workspace.1) = f (A.out v'.adv.workspace.1)) (h2 : v.chal = v'.chal) :
    (simExtractionExpansionFor (A.mapOut f).toTPKindAlg Psim Q enc pad prog).next v =
      (simExtractionExpansionFor (A.mapOut f).toTPKindAlg Psim Q enc pad prog).next v' := by
  have ha : advOut (A.mapOut f).toTPKindAlg Psim Q v =
      advOut (A.mapOut f).toTPKindAlg Psim Q v' := h1
  have hp : extractionProgFor (A.mapOut f).toTPKindAlg Psim Q enc prog v =
      extractionProgFor (A.mapOut f).toTPKindAlg Psim Q enc prog v' := by
    unfold extractionProgFor finalAnswer assBytes finalAss simQueryInputs
    rw [ha, h2]
  change (fun ans => (extractionProgFor (A.mapOut f).toTPKindAlg Psim Q enc prog v).next pad ans) =
    fun ans => (extractionProgFor (A.mapOut f).toTPKindAlg Psim Q enc prog v').next pad ans
  rw [hp]

variable {Req₂ Resp₂ : Type} [Fintype Req₂] [DecidableEq Req₂] [Fintype Resp₂] [DecidableEq Resp₂]

/-- **The extraction expansion of an adversary absorbed with a table, its output read through a
map, does not depend on the table**: at two tables, two composed registers with the same claim
and the same challenger's registers have the same next queries. -/
theorem simExtractionExpansionFor_absorbTab_next_congr {Req Resp : Type} [Fintype Req] [DecidableEq Req] [Fintype Resp]
    [DecidableEq Resp] [Inhabited X']
    {shA₀ : AlgShape (Bits m) (XOut k e) Req Resp} (A₀ : AdaptiveIAlg shA₀ O)
    (F : TwoRelay Req Resp X' R Req₂ Resp₂)
    (tab tab' : A₀.OuterTab Req₂ Resp₂) (f : O → NARG.Claim X Pf)
    (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q : ℕ)
    (v : ((A₀.absorbTab F tab).mapOut f).toTPKindAlg.CW (simExtChallenger Psim Q))
    (v' : ((A₀.absorbTab F tab').mapOut f).toTPKindAlg.CW (simExtChallenger Psim Q))
    (h1 : advOut _ Psim Q v = advOut _ Psim Q v') (h2 : v.chal = v'.chal) :
    (simExtractionExpansionFor ((A₀.absorbTab F tab).mapOut f).toTPKindAlg Psim Q enc pad
        prog).next v =
      (simExtractionExpansionFor ((A₀.absorbTab F tab').mapOut f).toTPKindAlg Psim Q enc pad
        prog).next v' := by
  have hp : extractionProgFor ((A₀.absorbTab F tab).mapOut f).toTPKindAlg Psim Q enc prog v =
      extractionProgFor ((A₀.absorbTab F tab').mapOut f).toTPKindAlg Psim Q enc prog v' := by
    unfold extractionProgFor finalAnswer assBytes finalAss simQueryInputs
    -- the post-phase assignments read only the challenger's registers (`postAss_eq_regStateOf`),
    -- so no comparison of the two absorbed adversaries is left for `rfl`
    rw [KindAlg.postAss_eq_regStateOf, KindAlg.postAss_eq_regStateOf, h1, h2]
  change (fun ans => (extractionProgFor _ Psim Q enc prog v).next pad ans) =
    fun ans => (extractionProgFor _ Psim Q enc prog v').next pad ans
  rw [hp]

/-- **The extraction expansion at the reinserted table does not depend on the table**: the next
queries at the registers `insertTabM … tab f r` and `insertTabM … tab' f r` agree. -/
theorem simExtractionExpansionFor_insertTabM_next_congr {Req Resp : Type} [Fintype Req] [DecidableEq Req] [Fintype Resp]
    [DecidableEq Resp] [Inhabited X']
    {shA₀ : AlgShape (Bits m) (XOut k e) Req Resp} (A₀ : AdaptiveIAlg shA₀ O)
    (F : TwoRelay Req Resp X' R Req₂ Resp₂) (tab tab' : A₀.OuterTab Req₂ Resp₂)
    (f : O → NARG.Claim X Pf)
    (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q : ℕ)
    (r : ExtReg A₀ (simExtChallenger Psim Q) Req₂ Resp₂) :
    (simExtractionExpansionFor ((A₀.absorbTab F tab).mapOut f).toTPKindAlg Psim Q enc pad
        prog).next (Quantum.AdaptiveIAlg.insertTabM A₀ (simExtChallenger Psim Q) F tab f r) =
      (simExtractionExpansionFor ((A₀.absorbTab F tab').mapOut f).toTPKindAlg Psim Q enc pad
        prog).next (Quantum.AdaptiveIAlg.insertTabM A₀ (simExtChallenger Psim Q) F tab' f r) :=
  simExtractionExpansionFor_absorbTab_next_congr enc pad prog A₀ F tab tab' f Psim Q _ _ rfl rfl

end NARG.QROM

/-! ### One term of `zkForgerSuccess` as an extraction run of the table form -/

namespace RingSignature.Insider

open Signature GordieHowe.NARG.QROM

section ZK

variable {m k e N n t : ℕ} {TS : Signature.SchemeTypes} {RMsg : Type} [Fintype TS.PK]
  [DecidableEq TS.PK] [Fintype RMsg] [DecidableEq RMsg] [Fintype TS.Pub] [DecidableEq TS.Pub]
  [Fintype TS.KeyCoins] [DecidableEq TS.KeyCoins]
  {B : BaseSigner (Bits m) (XOut k e) N TS RMsg}
  {Qy X₀ Inp Proof Pf Coins : Type} [DecidableEq X₀] [Fintype Proof] [DecidableEq Proof]
  [Fintype Coins] [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m k e Qy X₀ Inp Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {stmt : RingStmt B → X₀} {check : RingStmt B → Bool} {input : RingStmt B → RingWit B → Option Inp}
  {adm : KeyRing B.PK N → Prop} [DecidablePred adm] {WitK : Type}
  {wit : RingStmt B → WitK → RingWit B}

-- `set_option hygiene false`: the notation names the section variables `Ar`, `dec`, …
set_option hygiene false in
local notation "𝒫" => NARG.QROM.Argument.ringProofSystem Ar dec stmt check input

variable (A : InsiderAdversary (ofBase B 𝒫 adm) n (OracleView.queriesOnly (Bits m) (XOut k e)) t)
  [Nonempty B.Msg] [Nonempty B.Pub] [Nonempty B.BSig] [Nonempty Pf] [NeZero n]
  (ert : EmptyRingTest stmt)

local notation "ZAdv" => QueryBoundedAdversary (Bits m) (XOut k e)
  (UnforgeRequest n (SideOracle.none (ofBase B 𝒫 adm)))
  (UnforgeResponse (SideOracle.none (ofBase B 𝒫 adm)))
  (KeyRing (RingScheme.PK (ofBase B 𝒫 adm)) N × RingScheme.Msg (ofBase B 𝒫 adm) ×
    RingScheme.Sig (ofBase B 𝒫 adm)) t

variable [Fintype TS.BSig] [DecidableEq TS.BSig]

omit [Nonempty B.BSig] ert in
/-- **One term of `zkForgerSuccess` as an extraction run of the table form**: the extraction run
of the simulation-extraction adversary `seAlg` (`extAdv`) is the extraction run (`extRun`) of the
adversary at the table `keyReply keys` through `seTwo`, with the expansion and the win read
through the reinsertion of the table (`insertTabM`) and the default with the table dropped. -/
theorem simProb_extAdv_seAlg_eq (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop)
    [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub) (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : (A.at keys).Aux)
    (ds : Fin Q → B.Coins) {SC : Type} [Fintype SC] [DecidableEq SC]
    (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n)
      (𝒫).Proof SC)
    (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK) (kq : ℕ) :
    simProb (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlg A refuses pubOf keys Q a ds) Psim Q kq)
        (forgerWins A wit refuses pubOf keys Q a ds Psim ext) =
      simProb (outEquiv k e) (extRun (outEquiv k e) ((A.at keys).alg a) (simExtChallenger Psim Q)
          (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds)
          ⟨fun r => (simExtractionExpansionFor (seAlg A refuses pubOf keys Q a ds).toTPKindAlg Psim Q Ar.enc Ar.pad
      Ar.check.prog).next (Quantum.AdaptiveIAlg.insertTabM ((A.at keys).alg a) (simExtChallenger Psim Q)
              (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys)
              claimOfOut r)⟩
          (kq + Q * Psim.q)
          (Quantum.AdaptiveIAlg.dropTabM ((A.at keys).alg a) (simExtChallenger Psim Q)
            (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys)
            claimOfOut
            (((seAlg A refuses pubOf keys Q a ds).toTPKindAlg.composeBothOut
              (simExtChallenger Psim Q) id).defaultOut))
          (fun _ => keyReply B keys))
        (fun r D => forgerWins A wit refuses pubOf keys Q a ds Psim ext
          (Quantum.AdaptiveIAlg.insertTabM ((A.at keys).alg a) (simExtChallenger Psim Q)
            (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys)
            claimOfOut r) D) := by
  have h :=
    Quantum.AdaptiveIAlg.simProb_expandAdv_mapOut_cross
    (((A.at keys).alg a).absorbTab (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds)
      (fun _ => keyReply B keys)) claimOfOut (simExtChallenger Psim Q)
    (simExtractionExpansionFor (seAlg A refuses pubOf keys Q a ds).toTPKindAlg Psim Q Ar.enc Ar.pad
      Ar.check.prog)
    (kq + Q * Psim.q)
    (((seAlg A refuses pubOf keys Q a ds).toTPKindAlg.composeBothOut
      (simExtChallenger Psim Q) id).defaultOut)
    (forgerWins A wit refuses pubOf keys Q a ds Psim ext)
    (dropTabCW ((A.at keys).alg a) (simExtChallenger Psim Q)
      (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys))
    (Quantum.AdaptiveIAlg.insertTabM ((A.at keys).alg a) (simExtChallenger Psim Q)
      (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys) claimOfOut)
    (extOut ((A.at keys).alg a) (simExtChallenger Psim Q)
      (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds)
      (Quantum.AdaptiveIAlg.dropTabM ((A.at keys).alg a) (simExtChallenger Psim Q)
        (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys)
        claimOfOut
        (((seAlg A refuses pubOf keys Q a ds).toTPKindAlg.composeBothOut
          (simExtChallenger Psim Q) id).defaultOut))
      (fun _ => keyReply B keys))
    (fun o => by cases o <;> rfl)
    (fun c => NARG.QROM.simExtractionExpansionFor_mapOut_next_congr Ar.enc Ar.pad Ar.check.prog _ claimOfOut
      Psim Q _ c rfl rfl)
    (fun _ _ => Iff.rfl)
  exact h

/-! ### The objects at any adversary -/

/-- **The simulation-extraction adversary of an adversary `𝒜`** (`seAlg` at `𝒜`): `𝒜` absorbed
with the table `keyReply keys` through `seTwo`, its output read as a claim. `seAlg` is `seAlgQ` at
`A.at keys`.

Running time: `𝒜`'s algorithm at `a` with its requests absorbed into statements through `seTwo` and
the table `keyReply keys` (`AdaptiveIAlg.absorbTab`, its paragraph), then one evaluation of
`claimOfOut` on the output. Its query count is its shape's (`AlgShape.absorbTabS` keeps `𝒜`'s width,
budget and post batches). The local computation is argued here, not proved in Lean. -/
noncomputable abbrev seAlgQ (𝒜 : ZAdv)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub)
    (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : 𝒜.Aux) (ds : Fin Q → B.Coins) :=
  (AdaptiveIAlg.absorbTab (Req₁ := RelayStmt B 𝒫 adm n) (Resp₁ := (𝒫).Proof) (𝒜.alg a)
    (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys)).mapOut
    claimOfOut

/-- **The forger's win in one extraction run at an adversary `𝒜`** (`forgerWins` at `𝒜`):
`forgerWins` is `forgerWinsQ` at `A.at keys`. -/
def forgerWinsQ (𝒜 : ZAdv)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub)
    (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : 𝒜.Aux) (ds : Fin Q → B.Coins) {SC : Type}
    [Fintype SC] [DecidableEq SC] (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC)
    (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK) (c : Reg (seAlgQ 𝒜 refuses pubOf keys Q a ds) Psim Q)
    (D : DB (Bits m) (Out k e)) : Prop :=
  ∃ w ∈ ext (stmt (outStmt ((𝒜.alg a).out
      (advWorkspace (seAlgQ 𝒜 refuses pubOf keys Q a ds).toTPKindAlg Psim Q c).1.1.work))) D,
    ∃ f ∈ decodeWit (outStmt ((𝒜.alg a).out
        (advWorkspace (seAlgQ 𝒜 refuses pubOf keys Q a ds).toTPKindAlg Psim Q c).1.1.work))
      (wit (outStmt ((𝒜.alg a).out
        (advWorkspace (seAlgQ 𝒜 refuses pubOf keys Q a ds).toTPKindAlg Psim Q
          c).1.1.work)) w),
      ∀ H, Signature.Forges keys H f (corruptHist ((Quantum.requests
        (advWorkspace (seAlgQ 𝒜 refuses pubOf keys Q a ds).toTPKindAlg Psim Q
          c).1.1.logs).take Q))

/-- **The expansion of the extraction run at an adversary `𝒜`**: the extraction expansion of the
simulation-extraction adversary at the empty table (`tab₀`), through the reinsertion of the
table; it reads no key coins (`simExtractionExpansion_absorbTab_next_congr`). -/
noncomputable def zkExp (𝒜 : ZAdv)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub)
    (pks : Fin n → B.PK) (Q : ℕ) (a : 𝒜.Aux) (ds : Fin Q → B.Coins) {SC : Type} [Fintype SC]
    [DecidableEq SC] (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC) :
    Expansion (Bits m) (Out k e)
      (ExtReg (𝒜.alg a) (simExtChallenger Psim Q) (MURequest (SignOracle.ring B) n)
        (MUResponse B.core)) :=
  ⟨fun r => (simExtractionExpansionFor (((𝒜.alg a).absorbTab (seTwo B pks refuses pubOf ds)
      (tab₀ (𝒜.alg a))).mapOut claimOfOut).toTPKindAlg Psim Q Ar.enc Ar.pad Ar.check.prog).next
    (Quantum.AdaptiveIAlg.insertTabM (𝒜.alg a) (simExtChallenger Psim Q)
      (seTwo B pks refuses pubOf ds) (tab₀ (𝒜.alg a)) claimOfOut r)⟩

/-- **The default output of the extraction run at an adversary `𝒜`**: that of the run at the
empty table, the table dropped (`dropTabM_defaultOut_congr`: the same at every table). -/
noncomputable def zkDefault (𝒜 : ZAdv)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub)
    (pks : Fin n → B.PK) (Q : ℕ) (a : 𝒜.Aux) (ds : Fin Q → B.Coins) {SC : Type} [Fintype SC]
    [DecidableEq SC] (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC) :
    ExtReg (𝒜.alg a) (simExtChallenger Psim Q) (MURequest (SignOracle.ring B) n)
      (MUResponse B.core) :=
  Quantum.AdaptiveIAlg.dropTabM (𝒜.alg a) (simExtChallenger Psim Q)
    (seTwo B pks refuses pubOf ds) (tab₀ (𝒜.alg a)) claimOfOut
    ((((𝒜.alg a).absorbTab (seTwo B pks refuses pubOf ds) (tab₀ (𝒜.alg a))).mapOut
      claimOfOut).toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).defaultOut

omit [Nonempty B.BSig] ert in
/-- **One term of `zkForgerSuccess` as an extraction run at the adversary**
(`simProb_extAdv_seAlg_eq` with the expansion and the default read at the empty table, the win at
`A.at keys`): only the table, `keyReply keys`, holds the users' key coins. -/
theorem simProb_extAdv_seAlg_eq_zk (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop)
    [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub) (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : (A.at keys).Aux)
    (ds : Fin Q → B.Coins) {SC : Type} [Fintype SC] [DecidableEq SC]
    (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC)
    (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK) (kq : ℕ) :
    simProb (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlg A refuses pubOf keys Q a ds) Psim Q kq)
        (forgerWins A wit refuses pubOf keys Q a ds Psim ext) =
      simLaw (outEquiv k e) (extRun (outEquiv k e) ((A.at keys).alg a)
          (simExtChallenger Psim Q) (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds)
          (zkExp (A.at keys) refuses pubOf (fun i => B.pk (keys i)) Q a ds Psim) (kq + Q * Psim.q)
          (zkDefault (A.at keys) refuses pubOf (fun i => B.pk (keys i)) Q a ds Psim)
          (fun _ => keyReply B keys))
        {x | forgerWinsQ (wit := wit) (A.at keys) refuses pubOf keys Q a ds Psim ext
          (Quantum.AdaptiveIAlg.insertTabM ((A.at keys).alg a) (simExtChallenger Psim Q)
            (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys)
            claimOfOut x.1.out) x.2} := by
  rw [simProb_extAdv_seAlg_eq]
  have hE : (⟨fun r => (simExtractionExpansionFor (seAlg A refuses pubOf keys Q a ds).toTPKindAlg
      Psim Q Ar.enc Ar.pad Ar.check.prog).next (Quantum.AdaptiveIAlg.insertTabM ((A.at keys).alg a)
        (simExtChallenger Psim Q) (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds)
        (fun _ => keyReply B keys) claimOfOut r)⟩ :
      Expansion (Bits m) (Out k e) (ExtReg ((A.at keys).alg a)
        (simExtChallenger Psim Q) (MURequest (SignOracle.ring B) n) (MUResponse B.core))) =
      zkExp (A.at keys) refuses pubOf (fun i => B.pk (keys i)) Q a ds Psim := by
    unfold zkExp
    exact congrArg Expansion.mk (funext fun r =>
      NARG.QROM.simExtractionExpansionFor_insertTabM_next_congr Ar.enc Ar.pad
        Ar.check.prog ((A.at keys).alg a)
        (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) _ _ claimOfOut Psim Q r)
  have hd : Quantum.AdaptiveIAlg.dropTabM ((A.at keys).alg a) (simExtChallenger Psim Q)
      (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys) claimOfOut
      (((seAlg A refuses pubOf keys Q a ds).toTPKindAlg.composeBothOut
        (simExtChallenger Psim Q) id).defaultOut) =
      zkDefault (A.at keys) refuses pubOf (fun i => B.pk (keys i)) Q a ds Psim :=
    Quantum.AdaptiveIAlg.dropTabM_defaultOut_congr ((A.at keys).alg a)
      (simExtChallenger Psim Q) (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds)
      (fun _ => keyReply B keys) (tab₀ _) claimOfOut
  -- TODO(unbundle-M4): `hd`'s left side is stated at `seAlg`'s scheme shape, not the goal's; go
  -- back to `rw [hE, hd]` once the shapes agree
  rw [hE, ← hd]
  rfl

omit [Nonempty B.BSig] [DecidableEq X₀] ert in
/-- **Every multi-user request of the zero-knowledge forger is the dummy or a corruption among
the adversary's first `Q` requests**: on every basis state of nonzero amplitude of the
compressed-oracle simulation of the bridge at an adversary `𝒜` (against any replies `rep`), every
logged multi-user request is `publicKey 0`, or `corrupt i` with `corrupt i` among the first `Q`
requests the adversary logged (`seTwo` forwards corruptions numbered below `Q` only). -/
theorem zk_bridge_requests (𝒜 : ZAdv)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub)
    (pks : Fin n → B.PK) (Q : ℕ) (a : 𝒜.Aux) (ds : Fin Q → B.Coins) {SC : Type} [Fintype SC]
    [DecidableEq SC] (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC) (kq : ℕ)
    (rep : ℕ → MURequest (SignOracle.ring B) n → Option (MUResponse B.core)) {bs}
    (hbs : simState (outEquiv k e) ((bridgeAlg (outEquiv k e) (𝒜.alg a)
      (simExtChallenger Psim Q) (seTwo B pks refuses pubOf ds) (.publicKey 0)
      (zkExp 𝒜 refuses pubOf pks Q a ds Psim) kq (zkDefault 𝒜 refuses pubOf pks Q a ds Psim)).inst
        rep) bs ≠ 0)
    {q : MURequest (SignOracle.ring B) n} (hq : q ∈ requests bs.1.1.2) :
    q = .publicKey 0 ∨ ∃ i, q = .corrupt i ∧ UnforgeRequest.corrupt i ∈
      (requests (GordieHowe.extLogs ((bridgeAlg (outEquiv k e) (𝒜.alg a)
        (simExtChallenger Psim Q) (seTwo B pks refuses pubOf ds) (.publicKey 0)
        (zkExp 𝒜 refuses pubOf pks Q a ds Psim) kq
        (zkDefault 𝒜 refuses pubOf pks Q a ds Psim)).out bs.1.1.1).out)).take Q := by
  obtain ⟨i, hi⟩ := (mem_requests_iff _ q).1 hq
  rcases bridgeLogsAt_of_tracePreserving (outEquiv k e) (𝒜.tracePreserving a) _ _ _ _
    _ _ rep bs hbs i q hi with h | ⟨j, r, hj, ho⟩
  · exact Or.inl h
  · right
    -- the case analysis on the relay is `seTwo_outer_eq`, outside this statement's large context
    obtain ⟨i', hr, hq', hc⟩ := seTwo_outer_eq B pks refuses pubOf ds ho
    subst hr
    exact ⟨i', hq', mem_take_requests_of_log _ j hj hc⟩

/-! ### The readout of the multi-user forger -/

/-- **A candidate forgery read from the extraction run's registers `r` and database `D`** at an
adversary `𝒜` and the public keys `pks`: the decoding of the ring witness of a witness that `ext`
extracts for the forgery's statement; it verifies at every oracle, under the key of a user with no
corruption among the first `Q` logged requests. -/
def ZKCand (𝒜 : ZAdv) (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK) (pks : Fin n → B.PK) (Q : ℕ)
    {a : 𝒜.Aux}
    {C₁ : Challenger (Bits m) (XOut k e) (RelayStmt B 𝒫 adm n) (𝒫).Proof}
    (r : ExtReg (𝒜.alg a) C₁ (MURequest (SignOracle.ring B) n) (MUResponse B.core))
    (D : DB (Bits m) (Out k e)) (f : B.PK × B.BMsg × B.BSig) : Prop :=
  ∃ w ∈ ext (stmt (outStmt (extForgery r))) D,
    f ∈ decodeWit (outStmt (extForgery r)) (wit (outStmt (extForgery r)) w) ∧
    ∀ H, B.bverify H f.1 f.2.1 f.2.2 = true ∧
      ∃ i, pks i = f.1 ∧ UnforgeRequest.corrupt i ∉ (requests (GordieHowe.extLogs r)).take Q

variable [Fintype TS.Coins] [DecidableEq TS.Coins] [Nonempty TS.Coins]

variable [Nonempty TS.KeyCoins]

variable (B) in
/-- **The ring statement of a forgery** `(R, m, (y, π))`: `(R, m, y)`. -/
abbrev forgeryStmt {Prf : Type} (o : KeyRing B.PK N × B.Msg × (B.Pub × Prf)) : RingStmt B :=
  ⟨o.1, o.2.1, o.2.2.1⟩

/-- **The candidate forgeries read from the extraction run's registers `r` and database `D`**: the
decodings of the ring witnesses (`wit`) of the witnesses that `ext` extracts for the forgery's
statement, in the order of `extL`.

Running time: one run of `extL`, then one application of `wit` and one decoding
per witness. This running time is argued here, not proved in Lean. -/
def zkCands {TPS : PSTypes} [Fintype TPS.Proof] [DecidableEq TPS.Proof] {PS : ProofSystem (Bits m) (XOut k e) (RingStmt B) (RingWit B) TPS}
    (𝒜 : QueryBoundedAdversary (Bits m) (XOut k e)
      (UnforgeRequest n (SideOracle.none (ofBase B PS adm)))
      (UnforgeResponse (SideOracle.none (ofBase B PS adm)))
      (KeyRing (RingScheme.PK (ofBase B PS adm)) N × RingScheme.Msg (ofBase B PS adm) ×
        RingScheme.Sig (ofBase B PS adm)) t)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK) {a : 𝒜.Aux}
    {C₁ : Challenger (Bits m) (XOut k e) (RelayStmt B PS adm n) PS.Proof}
    (r : ExtReg (𝒜.alg a) C₁ (MURequest (SignOracle.ring B) n) (MUResponse B.core))
    (D : DB (Bits m) (Out k e)) : List (B.PK × B.BMsg × B.BSig) :=
  (extL (stmt (forgeryStmt B (extForgery r))) D).filterMap fun w =>
    decodeWit (forgeryStmt B (extForgery r)) (wit (forgeryStmt B (extForgery r)) w)

/-- **The test of a candidate forgery** at the public keys `pks`: it verifies at the zero oracle,
under the key of a user with no corruption among the first `Q` logged requests of `r`.

Running time: one base verification, then at most `n` comparisons of keys and `n` searches of the
first `Q` logged requests. This running time is argued here, not proved in Lean. -/
def zkCandTest {TPS : PSTypes} [Fintype TPS.Proof] [DecidableEq TPS.Proof] {PS : ProofSystem (Bits m) (XOut k e) (RingStmt B) (RingWit B) TPS}
    (𝒜 : QueryBoundedAdversary (Bits m) (XOut k e)
      (UnforgeRequest n (SideOracle.none (ofBase B PS adm)))
      (UnforgeResponse (SideOracle.none (ofBase B PS adm)))
      (KeyRing (RingScheme.PK (ofBase B PS adm)) N × RingScheme.Msg (ofBase B PS adm) ×
        RingScheme.Sig (ofBase B PS adm)) t)
    (pks : Fin n → B.PK) (Q : ℕ) {a : 𝒜.Aux}
    {C₁ : Challenger (Bits m) (XOut k e) (RelayStmt B PS adm n) PS.Proof}
    (r : ExtReg (𝒜.alg a) C₁ (MURequest (SignOracle.ring B) n) (MUResponse B.core))
    (f : B.PK × B.BMsg × B.BSig) : Bool :=
  decide (B.bverify 0 f.1 f.2.1 f.2.2 = true ∧
    ∃ i, pks i = f.1 ∧ UnforgeRequest.corrupt i ∉ (requests (GordieHowe.extLogs r)).take Q)

/-- **The readout of the multi-user forger**: the first candidate (`zkCands`) passing the test
(`zkCandTest`), `f₀` if there is none. It reads the public keys, not the key coins.

Running time: that of `zkCands` and one run of `zkCandTest` per candidate. This running time is
argued here, not proved in Lean. -/
def zkReadout {TPS : PSTypes} [Fintype TPS.Proof] [DecidableEq TPS.Proof] {PS : ProofSystem (Bits m) (XOut k e) (RingStmt B) (RingWit B) TPS}
    (𝒜 : QueryBoundedAdversary (Bits m) (XOut k e)
      (UnforgeRequest n (SideOracle.none (ofBase B PS adm)))
      (UnforgeResponse (SideOracle.none (ofBase B PS adm)))
      (KeyRing (RingScheme.PK (ofBase B PS adm)) N × RingScheme.Msg (ofBase B PS adm) ×
        RingScheme.Sig (ofBase B PS adm)) t)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK) (pks : Fin n → B.PK) (Q : ℕ) {a : 𝒜.Aux}
    {C₁ : Challenger (Bits m) (XOut k e) (RelayStmt B PS adm n) PS.Proof}
    {kq : ℕ}
    (f₀ : B.PK × B.BMsg × B.BSig)
    (o : BaseGame.Tuple (Bits m) (Out k e)
      (ExtReg (𝒜.alg a) C₁ (MURequest (SignOracle.ring B) n) (MUResponse B.core)) kq ×
        DB (Bits m) (Out k e)) : B.PK × B.BMsg × B.BSig :=
  ((zkCands (stmt := stmt) (wit := wit) 𝒜 extL o.1.out o.2).find?
    (zkCandTest 𝒜 pks Q o.1.out)).getD f₀

omit [Nonempty B.BSig] ert [Nonempty TS.KeyCoins]
  [Fintype TS.Coins] [DecidableEq TS.Coins] [Nonempty TS.Coins] in
/-- **The forger's win in the extraction run gives a candidate.** -/
theorem zkCand_of_forgerWinsQ (𝒜 : ZAdv)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub)
    (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : 𝒜.Aux) (ds : Fin Q → B.Coins) {SC : Type}
    [Fintype SC] [DecidableEq SC] (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC) (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK)
    (r : ExtReg (𝒜.alg a) (simExtChallenger Psim Q) (MURequest (SignOracle.ring B) n)
      (MUResponse B.core)) (D : DB (Bits m) (Out k e))
    (h : forgerWinsQ (wit := wit) 𝒜 refuses pubOf keys Q a ds Psim ext
      (Quantum.AdaptiveIAlg.insertTabM (𝒜.alg a) (simExtChallenger Psim Q)
        (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys)
        claimOfOut r) D) :
    ∃ f, ZKCand (wit := wit) 𝒜 ext (fun i => B.pk (keys i)) Q r D f := by
  obtain ⟨w, hw, f, hf, hF⟩ := h
  refine ⟨f, w, hw, hf, fun H => ⟨(hF H).verify_eq, ?_⟩⟩
  obtain ⟨i, hi, hc, -⟩ := (hF H).exists_user
  exact ⟨i, hi, fun hm => hc (corrupted_corruptHist.2 hm)⟩

omit [Nonempty B.BSig] [Nonempty B.Msg] [Nonempty B.Pub] [Nonempty Pf] ert
  [Fintype TS.BSig] [DecidableEq TS.BSig] [Nonempty TS.KeyCoins]
  [Fintype TS.Coins] [DecidableEq TS.Coins] [Nonempty TS.Coins] in
/-- **The readout is a forgery for the multi-user requests of the forger**: when there is a
candidate, for multi-user requests `mrs` that are `publicKey 0` or corruptions among the first
`Q` logged requests (`zk_bridge_requests`), the readout is a forgery of MU-EUF-CMA^corr for
`mrs` at every oracle, for a base signer verifying without the oracle (`hB`). -/
theorem forgesReq_zkReadout (𝒜 : ZAdv) (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK) (extL : X₀ → DB (Bits m) (Out k e) → List WitK)
    (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (keys : Fin n → B.KeyCoins) (Q : ℕ) {a : 𝒜.Aux}
    {C₁ : Challenger (Bits m) (XOut k e) (RelayStmt B 𝒫 adm n) (𝒫).Proof}
    {kq : ℕ}
    (f₀ : B.PK × B.BMsg × B.BSig)
    (o : BaseGame.Tuple (Bits m) (Out k e)
      (ExtReg (𝒜.alg a) C₁ (MURequest (SignOracle.ring B) n) (MUResponse B.core)) kq ×
        DB (Bits m) (Out k e))
    (hc : ∃ f, ZKCand (wit := wit) 𝒜 ext (fun i => B.pk (keys i)) Q o.1.out o.2 f)
    (mrs : List (MURequest (SignOracle.ring B) n))
    (hmrs : ∀ q ∈ mrs, q = .publicKey 0 ∨ ∃ i, q = .corrupt i ∧
      UnforgeRequest.corrupt i ∈ (requests (GordieHowe.extLogs o.1.out)).take Q)
    (H : Bits m → XOut k e) (hB : B.VerifiesWithoutOracle) :
    ForgesReq keys H
      (zkReadout (stmt := stmt) (wit := wit) 𝒜 extL (fun i => B.pk (keys i)) Q f₀ o) mrs := by
  obtain ⟨f, w, hw, hf, hF⟩ := hc
  have hmem : f ∈ zkCands (stmt := stmt) (wit := wit) 𝒜 extL o.1.out o.2 := by
    refine List.mem_filterMap.2 ⟨w, ?_, hf⟩
    rw [← Multiset.mem_coe, hext]
    exact hw
  have htf : zkCandTest 𝒜 (fun i => B.pk (keys i)) Q o.1.out f = true := by
    rw [zkCandTest, decide_eq_true_iff]
    exact ⟨(hF 0).1, (hF 0).2⟩
  have hsome := List.find?_isSome.2 ⟨f, hmem, htf⟩
  obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.1 hsome
  have hT := List.find?_some hf'
  rw [zkCandTest, decide_eq_true_iff] at hT
  rw [zkReadout, hf', Option.getD_some]
  obtain ⟨hv, i, hi, hcor⟩ := hT
  refine ⟨by rw [hB.bverify_eq H 0]; exact hv, i, hi, fun hm => ?_, fun sm hm => ?_⟩
  · rcases hmrs _ hm with h | ⟨i', h, hi'⟩
    · cases h
    · cases h
      exact hcor hi'
  · rcases hmrs _ hm with h | ⟨i', h, -⟩ <;> cases h

/-! ### The multi-user forger and the bound -/

variable (B) in
/-- **The multi-user forger's auxiliary input** at the public keys: the adversary's auxiliary input
and uniform signing coins for `Q` requests. -/
noncomputable def zkAux (Q : ℕ) (pks : Fin n → B.PK) :
    PMF ((A (pks, ())).Aux × (Fin Q → B.Coins)) :=
  (A (pks, ())).aux.bind fun a => (PMF.uniformOfFintype (Fin Q → B.Coins)).map fun ds => (a, ds)

omit ert [Fintype TS.BSig] [DecidableEq TS.BSig] [DecidableEq TS.Coins] [Nonempty B.Msg]
  [Nonempty B.Pub] [Nonempty B.BSig] [Nonempty Pf] [NeZero n] [DecidableEq X₀]
  [Nonempty TS.KeyCoins] in
/-- **The auxiliary input is the product of the adversary's and the uniform coins.** -/
theorem zkAux_apply (Q : ℕ) (pks : Fin n → B.PK) (p : (A (pks, ())).Aux × (Fin Q → B.Coins)) :
    zkAux B A Q pks p = (A (pks, ())).aux p.1 * PMF.uniformOfFintype (Fin Q → B.Coins) p.2 := by
  classical
  rw [zkAux, PMF.bind_apply, tsum_eq_single p.1 fun a ha => ?_]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single p.2 fun ρ hρ => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (congrArg Prod.snd h) (Ne.symm hρ)
  · rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun ρ => ?_)
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (congrArg Prod.fst h) (Ne.symm ha)

/-- **The multi-user forger of the zero-knowledge route** (`Signature.tableForger`): on the
public keys it draws the adversary's auxiliary input and signing coins (`zkAux`), runs the
compressed-oracle simulation of the bridge of the adversary's extraction run (through `seTwo`, the
expansion `zkExp`, the default `zkDefault`) with its request points sent to the multi-user
challenger, and outputs the candidate read from the output and the measured database
(`zkReadout`).

Running time: that of `Signature.tableForger` (its paragraph) at the auxiliary law `zkAux` (the
adversary's auxiliary input and `Q` signing coins), the adversary's algorithms, the
simulation-extraction challenger of `Psim`, the relays `seTwo`, the expansion `zkExp` with `kq + Q ·
Psim.q` queries, the default `zkDefault` and the readout `zkReadout`. The bound `0` on oracle
queries is the result type's (`MUAdversary`). The local computation is argued here, not proved in
Lean. -/
noncomputable def zkForger (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop)
    [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub) (Q : ℕ) {SC : Type} [Fintype SC] [DecidableEq SC]
    (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK) (kq : ℕ) (f₀ : B.PK × B.BMsg × B.BSig) :
    MUAdversary (SignOracle.ring B) n (OracleView.queriesOnly (Bits m)
      (XOut k e)) 0 :=
  tableForger (SignOracle.ring B) (outEquiv k e) (fun pks => (A (pks, ())).Aux × (Fin Q → B.Coins))
    (zkAux B A Q) (fun pks p => (A (pks, ())).alg p.1) (fun _ _ => simExtChallenger Psim Q)
    (fun pks p => seTwo B pks refuses pubOf p.2) (.publicKey 0)
    (fun pks p => zkExp (A (pks, ())) refuses pubOf pks Q p.1 p.2 Psim) (kq + Q * Psim.q)
    (fun pks p => zkDefault (A (pks, ())) refuses pubOf pks Q p.1 p.2 Psim)
    (fun pks _ => zkReadout (stmt := stmt) (wit := wit) (A (pks, ())) extL pks Q f₀)

/-- **The extraction-run sum at an adversary `𝒜`**: the average over the signing coins and the
auxiliary input of the probability of the win in the extraction run of the table form. -/
noncomputable def zkSum (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop)
    [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub) (keys : Fin n → B.KeyCoins) (Q : ℕ) {SC : Type} [Fintype SC]
    [DecidableEq SC] (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC) (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK) (kq : ℕ)
    (𝒜 : ZAdv) : ℝ≥0∞ :=
  ∑' ds, PMF.uniformOfFintype (Fin Q → B.Coins) ds * ∑' a, 𝒜.aux a *
    simLaw (outEquiv k e) (extRun (outEquiv k e) (𝒜.alg a)
        (simExtChallenger Psim Q) (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds)
        (zkExp 𝒜 refuses pubOf (fun i => B.pk (keys i)) Q a ds Psim) (kq + Q * Psim.q)
        (zkDefault 𝒜 refuses pubOf (fun i => B.pk (keys i)) Q a ds Psim)
        (fun _ => keyReply B keys))
      {x | forgerWinsQ (wit := wit) 𝒜 refuses pubOf keys Q a ds Psim ext
        (Quantum.AdaptiveIAlg.insertTabM (𝒜.alg a) (simExtChallenger Psim Q)
          (seTwo B (fun i => B.pk (keys i)) refuses pubOf ds) (fun _ => keyReply B keys)
          claimOfOut x.1.out) x.2}

section

-- Two extraction runs below compare by their arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] Quantum.extRun

omit [Nonempty B.BSig] ert in
/-- **The zero-knowledge route's forger is a multi-user forger**: for a signing oracle without
queries (`hB`), with `Q'` at least the bridge's request points (`hQ`) and the adversary's slots
(`hslots`), the average over the key coins, the signing coins and the auxiliary input of the
forger's win in the simulation-extraction game is at most the success probability of `zkForger` in
MU-EUF-CMA^corr with the ring-aware signing oracle and `Q'` requests. -/
theorem sum_simProb_extAdv_le_muEufProb (hB : B.OracleFree)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub) (Q : ℕ)
    {SC : Type} [Fintype SC] [DecidableEq SC]
    (Psim : NARG.Simulator (Bits m) (XOut k e)
      (RelayStmt B 𝒫 adm n) (𝒫).Proof SC)
    (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK) (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D) (kq : ℕ) (f₀ : B.PK × B.BMsg × B.BSig) {Q' : ℕ}
    (hQ : ∀ pks (p : (A (pks, ())).Aux × (Fin Q → B.Coins)),
      (((((A (pks, ())).alg p.1).absorbTab (seTwo B pks refuses pubOf p.2)
        (tab₀ ((A (pks, ())).alg p.1))).toTPKindAlg.composeBothOut (simExtChallenger Psim Q)
          id).depth) + (kq + Q * Psim.q) + 1 ≤ Q')
    (hslots : ∀ pks (a : (A (pks, ())).Aux), ((A (pks, ())).alg a).slots ≤ Q') :
    ∑' keys, PMF.uniformOfFintype (Fin n → B.KeyCoins) keys *
      ∑ ds, PMF.uniformOfFintype (Fin Q → B.Coins) ds * ∑' a, (A.at keys).aux a *
        simProb (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlg A refuses pubOf keys Q a ds) Psim Q kq)
          (forgerWins A wit refuses pubOf keys Q a ds Psim ext) ≤
      muEufProb (zkForger A (wit := wit) refuses pubOf Q Psim extL kq f₀) Q' := by
  have htab : ∀ (keys : Fin n → B.KeyCoins) (p : (A (fun i => B.pk (keys i), ())).Aux ×
      (Fin Q → B.Coins)) (ω : Fin Q' → (SignOracle.ring B).Coins)
      (j : Fin ((A (fun i => B.pk (keys i), ())).alg p.1).slots)
      (q : MURequest (SignOracle.ring B) n),
      (q = .publicKey 0 ∨ ∃ c r, (seTwo B (PS := 𝒫) (adm := adm) (fun i => B.pk (keys i))
        refuses pubOf p.2).outer c r = some q) →
      keyReply B keys q = muReplyAfter (SignOracle.ring B) keys Q' ω j q := by
    intro keys p ω j q hq
    have hj : (j : ℕ) < Q' := lt_of_lt_of_le j.2 (hslots _ p.1)
    rcases hq with rfl | ⟨c, r, hr⟩
    · simp [keyReply, muReplyAfter, hj]
    · cases r with
      | corrupt i =>
        simp only [seTwo] at hr
        split_ifs at hr
        cases hr
        simp [keyReply, muReplyAfter, hj]
      | sign s R m => simp [seTwo] at hr
      | sideSign _ bm => exact bm.elim
  have hT := sum_simLaw_extRun_le_muEufProb_tableForger (SignOracle.ring B)
    (outEquiv k e) (fun pks => (A (pks, ())).Aux × (Fin Q → B.Coins)) (zkAux B A Q)
    (fun pks p => (A (pks, ())).alg p.1) (fun _ _ => simExtChallenger Psim Q)
    (fun pks p => seTwo B pks refuses pubOf p.2) (.publicKey 0)
    (fun pks p => zkExp (A (pks, ())) refuses pubOf pks Q p.1 p.2 Psim) (kq + Q * Psim.q)
    (fun pks p => zkDefault (A (pks, ())) refuses pubOf pks Q p.1 p.2 Psim)
    (fun pks _ => zkReadout (stmt := stmt) (wit := wit) (A (pks, ())) extL pks Q f₀)
    (SignOracle.noQuery_ring hB) (fun pks p => (A (pks, ())).tracePreserving p.1)
    (fun pks p => seTwo_outer_ne B pks refuses pubOf p.2) (fun _ _ h => by cases h) hQ
    (fun keys _ => fun _ => keyReply B keys) htab
    (fun keys p => {x | forgerWinsQ (wit := wit) (A (fun i => B.pk (keys i), ())) refuses pubOf
      keys Q p.1 p.2 Psim ext (Quantum.AdaptiveIAlg.insertTabM
        ((A (fun i => B.pk (keys i), ())).alg p.1) (simExtChallenger Psim Q)
        (seTwo B (fun i => B.pk (keys i)) refuses pubOf p.2) (fun _ => keyReply B keys)
        claimOfOut x.1.out) x.2})
    (fun keys p H c bs hbs hW => forgesReq_zkReadout (A (fun i => B.pk (keys i), ())) ext extL hext keys Q
      f₀ _ (zkCand_of_forgerWinsQ (A (fun i => B.pk (keys i), ())) refuses pubOf keys Q p.1 p.2
        Psim ext _ _ hW) _
      (fun q hq => zk_bridge_requests (A (fun i => B.pk (keys i), ())) refuses pubOf _ Q p.1 p.2
        Psim _ _ hbs hq) H hB.verifiesWithoutOracle)
  refine le_trans (le_of_eq ?_) hT
  refine tsum_congr fun keys => congrArg _ ?_
  have h1 : ∑ ds, PMF.uniformOfFintype (Fin Q → B.Coins) ds * ∑' a, (A.at keys).aux a *
      simProb (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlg A refuses pubOf keys Q a ds) Psim Q kq)
        (forgerWins A wit refuses pubOf keys Q a ds Psim ext) =
      zkSum (wit := wit) refuses pubOf keys Q Psim ext kq (A.at keys) := by
    rw [zkSum, ← tsum_fintype (L := .unconditional _)]
    refine tsum_congr fun ds => congrArg _ (tsum_congr fun a => congrArg _ ?_)
    have h := simProb_extAdv_seAlg_eq_zk A (wit := wit) refuses pubOf keys Q a ds Psim ext kq
    convert h using 1
  -- the public keys spelled at `BitStr` as in `sum_simLaw_extRun_le_muEufProb_tableForger`
  have h2 : zkSum (wit := wit) refuses pubOf keys Q Psim ext kq (A.at keys) =
      zkSum (wit := wit) refuses pubOf keys Q Psim ext kq
        (A (fun i => @Signature.BaseScheme.pk _ (BitStr (Fin (k + e)) (Fin 8)) _ B.core (keys i), ())) :=
    congrArg (zkSum (wit := wit) refuses pubOf keys Q Psim ext kq) rfl
  refine h1.trans (h2.trans ?_)
  rw [zkSum, ENNReal.tsum_prod']
  simp only [zkAux_apply, mul_assoc, ENNReal.tsum_mul_left]
  rw [tsum_mul_tsum_mul_comm]

end

end ZK

/-! ### The zero-knowledge route's bundles and named objects -/

/-- **No refusal**: the refusal predicate that never holds (the forger of a base signer whose
refusals are bounded in probability, not predicted). -/
def _root_.GordieHowe.RingSignature.BaseSigner.noRefusal {X Y : Type} {N : ℕ}
    {T : Signature.SchemeTypes} {RMsg : Type} (B : BaseSigner X Y N T RMsg) :
    KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop :=
  fun _ _ _ _ => False

/-- **No refusal is decided**: it never holds. -/
instance _root_.GordieHowe.RingSignature.BaseSigner.instDecidableRefusalNoRefusal {X Y : Type}
    {N : ℕ} {T : Signature.SchemeTypes} {RMsg : Type} (B : BaseSigner X Y N T RMsg) :
    B.DecidableRefusal B.noRefusal :=
  fun _ _ _ _ => inferInstanceAs (Decidable False)

/-- **The unit public value** of signing coins (the public-value map of a base signer with
`Pub = Unit`). -/
def _root_.GordieHowe.RingSignature.unitPub {C : Type} : C → Unit :=
  fun _ => ()

/-! ### The zero-knowledge route's term from MU-EUF-CMA^corr -/

section ZKBound

variable {m k e N n t : ℕ} {TS : Signature.SchemeTypes} {RMsg : Type} [Fintype TS.PK]
  [DecidableEq TS.PK] [Fintype RMsg] [DecidableEq RMsg] [Fintype TS.Pub] [DecidableEq TS.Pub]
  [Fintype TS.KeyCoins] [DecidableEq TS.KeyCoins]
  {B : BaseSigner (Bits m) (XOut k e) N TS RMsg}
  {Qy X₀ Inp Proof Pf Coins : Type} [DecidableEq X₀] [Fintype Proof] [DecidableEq Proof]
  [Fintype Coins] [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m k e Qy X₀ Inp Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {stmt : RingStmt B → X₀} {check : RingStmt B → Bool} {input : RingStmt B → RingWit B → Option Inp}
  {adm : KeyRing B.PK N → Prop} [DecidablePred adm] {W' : Type} [Fintype W'] [DecidableEq W']
  {fw : W' → Inp} {enc : RingStmt B → RelayWit B → Option W'}
  {relH : Set (X₀ × Inp)} {WitK : Type} {rel : Set (X₀ × WitK)}
  {wit : RingStmt B → WitK → RingWit B}

-- `set_option hygiene false`: the notation names the section variables `Ar`, `dec`, …
set_option hygiene false in
local notation "𝒫" => NARG.QROM.Argument.ringProofSystem Ar dec stmt check input

/-- **The simulator of the zero-knowledge route's forger**: the simulator `Sim` aborting with `p₀`
on the statements of the empty ring (`NARG.Simulator.abortOn` at the test `ert.isNil`), read at the
statements of the relayed requests.

Running time: that of `Sim` at the statement of the relayed request, and one run of the test
`ert.isNil`. This running time is argued here, not proved in Lean. -/
abbrev zkPsim (ert : EmptyRingTest stmt) {SC : Type} [Fintype SC] [DecidableEq SC]
    (Sim : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC) (p₀ : Option Proof) :
    NARG.Simulator (Bits m) (XOut k e) (RelayStmt B 𝒫 adm n) (𝒫).Proof SC :=
  (Sim.abortOn ert.isNil p₀).comap (stmt ∘ Prod.fst)

/-- **The number of multi-user requests of the zero-knowledge forger** of the adversary `A` for `Q`
requests and the schedule bound `S`, `w`, `P'` (`GameAdversary.ScheduleLE`): the bridge's request
points `S · (q + w) + w · P' + kq + 1`, with `q` the queries of the simulator `zkPsim ert Sim p₀` per
request and `kq` the argument's verifier's queries plus `Q · q`. The adversary argument fixes the
proof system and is otherwise not read. -/
def zkQ' (_A : InsiderAdversary (ofBase B 𝒫 adm) n (OracleView.queriesOnly (Bits m) (XOut k e)) t)
    (ert : EmptyRingTest stmt) {SC : Type} [Fintype SC] [DecidableEq SC]
    (Sim : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC) (p₀ : Option Proof)
    (Q S w P' : ℕ) : ℕ :=
  S * ((zkPsim (n := n) (adm := adm) (dec := dec) (check := check) (input := input) ert Sim p₀).q +
    w) + w * P' +
    (Ar.verifier.kq +
      Q * (zkPsim (n := n) (adm := adm) (dec := dec) (check := check) (input := input) ert Sim
        p₀).q) + 1

variable [Fintype TS.BSig] [DecidableEq TS.BSig] [Nonempty TS.KeyCoins] [Fintype TS.Coins]
  [DecidableEq TS.Coins] [Nonempty TS.Coins]

variable (A : InsiderAdversary (ofBase B 𝒫 adm) n (OracleView.queriesOnly (Bits m) (XOut k e)) t)
  [Nonempty B.Msg] [Nonempty B.Pub] [Nonempty B.BSig] (ert : EmptyRingTest stmt)

omit [Nonempty B.BSig] [DecidableEq X₀] in
/-- **The zero-knowledge route's term is bounded by MU-EUF-CMA^corr**: for an oracle-free base
signer (`hB`), an adversary with the schedule bound `S`, `w`, `P'` (`hS`), and a list form `extL`
of the database extractor `ext` (`hext`), `zkForgerTerm` is at most the success probability of the
explicit multi-user forger `zkForger` in MU-EUF-CMA^corr with the ring-aware signing oracle and
`zkQ'` requests. -/
theorem zkForgerTerm_le_muEufProb [NeZero n] [Nonempty Pf] [DecidableEq X₀] (hB : B.OracleFree)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub) {SC : Type} [Fintype SC] [DecidableEq SC]
    (Sim : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC) (p₀ : Option Proof)
    (ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK)
    (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (Q : ℕ) (f₀ : B.PK × B.BMsg × B.BSig) {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    zkForgerTerm A ert wit refuses pubOf Sim p₀ ext Q ≤
      muEufProb (zkForger A (wit := wit) refuses pubOf Q (zkPsim ert Sim p₀) extL Ar.verifier.kq f₀)
        (zkQ' A ert Sim p₀ Q S w P') := by
  have hQ : ∀ pks (p : (A (pks, ())).Aux × (Fin Q → B.Coins)),
      (((((A (pks, ())).alg p.1).absorbTab (seTwo B pks refuses pubOf p.2)
        (tab₀ ((A (pks, ())).alg p.1))).toTPKindAlg.composeBothOut
          (simExtChallenger (zkPsim ert Sim p₀) Q) id).depth) +
        (Ar.verifier.kq + Q * (zkPsim (n := n) (adm := adm) (dec := dec) (check := check)
          (input := input) ert Sim p₀).q) + 1 ≤
        zkQ' A ert Sim p₀ Q S w P' := by
    intro pks p
    erw [KindAlg.composeBothOut_depth]
    rw [zkQ']
    change ((A (pks, ())).alg p.1).slots *
        ((zkPsim (n := n) (adm := adm) (dec := dec) (check := check) (input := input) ert Sim
          p₀).q + ((A (pks, ())).alg p.1).width) +
      ((A (pks, ())).alg p.1).width * ((A (pks, ())).alg p.1).post + _ + 1 ≤ _
    have h1 := hS.slots_le (pks, ()) p.1
    have h2 := hS.width_le (pks, ()) p.1
    have h3 := hS.post_le (pks, ()) p.1
    have := Nat.mul_le_mul h1
      (Nat.add_le_add_left h2 (zkPsim (n := n) (adm := adm) (dec := dec) (check := check)
        (input := input) ert Sim p₀).q)
    have := Nat.mul_le_mul h2 h3
    omega
  have hslots : ∀ pks (a : (A (pks, ())).Aux), ((A (pks, ())).alg a).slots ≤
      zkQ' A ert Sim p₀ Q S w P' := by
    intro pks a
    have h1 := hS.slots_le (pks, ()) a
    have h2 := hS.width_le (pks, ()) a
    have hw : 1 ≤ w := le_trans ((A (pks, ())).alg a).width_pos h2
    rw [zkQ']
    have : S ≤ S * ((zkPsim (n := n) (adm := adm) (dec := dec) (check := check) (input := input)
        ert Sim p₀).q + w) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [zkForgerTerm, dif_pos ⟨inferInstance, inferInstance⟩]
  exact sum_simProb_extAdv_le_muEufProb A (wit := wit) hB refuses pubOf Q (zkPsim ert Sim p₀) ext
    extL hext Ar.verifier.kq f₀ hQ hslots

omit [DecidableEq X₀] in
/-- **BKM06 Definition 7 for the ring signature of an argument read at a statement map, from zero
knowledge, simulation extraction and MU-EUF-CMA^corr, at the properties it reads**:
`insiderForgeProb_le_zk` with `zkForgerTerm` bounded by the success probability of the explicit
multi-user forger `zkForger` (`zkForgerTerm_le_muEufProb`), for an adversary with the schedule bound
`S`, `w`, `P'` (`hS`) and `zkQ'` multi-user requests, and a list form `extL` of the database
extractor (`hext`). The forger's multi-user requests are `publicKey 0` or corruptions among the
adversary's first `Q` requests (`zk_bridge_requests`). -/
theorem insiderForgeProb_le_zk_muEufProb_of [NeZero n] [Nonempty Pf] [DecidableEq X₀]
    (hB : B.OracleFree)
    {refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop} [B.DecidableRefusal refuses]
    {pubOf : B.Coins → B.Pub}
    (hpub : B.PubOfCoins pubOf) (href : B.RefusalOfCoins refuses) {εc : ℝ≥0∞}
    (hcorr : B.CorrectWithin εc) (hz : ZKRingHyps B adm stmt check input fw enc relH rel wit)
    (hcov : Ar.CheckCovers) {SC : Type} [Fintype SC] [DecidableEq SC]
    {Sim : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) relH Sim εzk) {p₀ : Option Proof}
    {ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK} {εse : ℕ → ℕ → ℝ≥0∞}
    (hse : Ar.SimExtractable rel ext (Sim.abortOn ert.isNil p₀) εse) {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound rel ext β)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK)
    (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (Q : ℕ) (f₀ : B.MUForgery) {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    insiderForgeProb A Q ≤
      muEufProb (zkForger A (wit := wit) refuses pubOf Q (zkPsim ert Sim p₀) extL Ar.verifier.kq f₀)
        (zkQ' A ert Sim p₀ Q S w P') +
        ENNReal.ofReal (εzk t Q) + εse t Q +
        Ar.verifier.knowledgeError β (t + Q * (ofBase B 𝒫 adm).q + Ar.verifier.kq) +
        2 * Q * εc := by
  refine (insiderForgeProb_le_zk A ert hB hpub href hcorr hz hcov hzk hse K Q).trans ?_
  gcongr
  exact zkForgerTerm_le_muEufProb A ert hB refuses pubOf Sim p₀ ext extL hext Q f₀ hS

omit [DecidableEq X₀] in
/-- **BKM06 Definition 7 from zero knowledge, simulation extraction and MU-EUF-CMA^corr, for a base
signer whose refusal rate is bounded on average over the honest key coins, at the properties it
reads**: `insiderForgeProb_le_zk_refuseAvg` with `zkForgerTerm` bounded by the success probability
of the explicit multi-user forger `zkForger` at the empty refusal predicate
(`zkForgerTerm_le_muEufProb`), for an adversary with the schedule bound `S`, `w`, `P'` (`hS`) and
`zkQ'` multi-user requests. -/
theorem insiderForgeProb_le_zk_muEufProb_refuseAvg_of [NeZero n] [Nonempty Pf] [DecidableEq X₀]
    (hB : B.OracleFree)
    {pubOf : B.Coins → B.Pub} (hpub : B.PubOfCoins pubOf) {ρ : ℝ≥0∞} (hρ : B.RefuseAvgWithin adm ρ)
    {εc : ℝ≥0∞}
    (hcorr : B.CorrectWithin εc) (hz : ZKRingHyps B adm stmt check input fw enc relH rel wit)
    (hcov : Ar.CheckCovers) {SC : Type} [Fintype SC] [DecidableEq SC]
    {Sim : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) relH Sim εzk) {p₀ : Option Proof}
    {ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK} {εse : ℕ → ℕ → ℝ≥0∞}
    (hse : Ar.SimExtractable rel ext (Sim.abortOn ert.isNil p₀) εse) {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound rel ext β)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK)
    (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (Q : ℕ) (f₀ : B.MUForgery) {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    insiderForgeProb A Q ≤
      muEufProb (zkForger A (wit := wit) B.noRefusal pubOf Q (zkPsim ert Sim p₀) extL
          Ar.verifier.kq f₀)
        (zkQ' A ert Sim p₀ Q S w P') +
        ENNReal.ofReal (εzk t Q) + εse t Q +
        Ar.verifier.knowledgeError β (t + Q * (ofBase B 𝒫 adm).q + Ar.verifier.kq) +
        2 * Q * εc + Q * (n * ρ) := by
  refine (insiderForgeProb_le_zk_refuseAvg A ert hB hpub hρ hcorr hz hcov hzk hse K Q).trans ?_
  gcongr
  exact zkForgerTerm_le_muEufProb A ert hB B.noRefusal pubOf Sim p₀ ext extL hext Q f₀ hS

omit [DecidableEq X₀] in
/-- **BKM06 Definition 7 for the ring signature of an argument read at a statement map, from zero
knowledge, simulation extraction and MU-EUF-CMA^corr**: for an oracle-free base signer (`hB`) whose
public value and refusals are functions of the signing coins (`hpub`, `href`) with correctness
error `εc` (`hcorr`), an argument `Ar` with the properties `facts` (`RingArgumentFacts`: its
verifier's acceptance implies its claim check's; everlasting zero knowledge for `relH` with the
simulator `Sim` at `εzk`; simulation-sound extractability for `rel` with the database extractor
`ext` at `Sim` aborting with `p₀` on the statements of the empty ring, at `εse`; a knowledge bound
of its verifier at `β`), the ring signature reading ring statements through `stmt`, `check` and
`input` under the hypotheses `hz` (`ZKRingHyps`), a list form `extL` of `ext` (`hext`), and an
adversary with the schedule bound `S`, `w`, `P'` (`hS`): the forgery probability is at most the
success probability of the multi-user forger `zkForger` with `zkQ'` requests, plus `εzk t Q`,
`εse t Q`, the knowledge error at `t + Q · q + kq` queries and `2 Q εc`. -/
@[headline]
theorem insiderForgeProb_le_zk_muEufProb [NeZero n] [Nonempty Pf] [DecidableEq X₀]
    (hB : B.OracleFree)
    {refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop} [B.DecidableRefusal refuses]
    {pubOf : B.Coins → B.Pub}
    (hpub : B.PubOfCoins pubOf) (href : B.RefusalOfCoins refuses) {εc : ℝ≥0∞}
    (hcorr : B.CorrectWithin εc) (hz : ZKRingHyps B adm stmt check input fw enc relH rel wit)
    {SC : Type} [Fintype SC] [DecidableEq SC]
    {Sim : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC} {p₀ : Option Proof}
    {ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK} {εc' : ℕ → ℝ≥0∞} {εzk : ℕ → ℕ → ℝ}
    {εse : ℕ → ℕ → ℝ≥0∞} {β : ℕ → ℝ≥0∞} {εwi : ℕ → ℝ}
    (facts : NARG.QROM.RingArgumentFacts Ar rel relH Sim ert.isNil p₀ ext εc' εzk εse β εwi)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK)
    (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (Q : ℕ) (f₀ : B.MUForgery) {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    insiderForgeProb A Q ≤
      muEufProb (zkForger A (wit := wit) refuses pubOf Q (zkPsim ert Sim p₀) extL Ar.verifier.kq f₀)
        (zkQ' A ert Sim p₀ Q S w P') +
        ENNReal.ofReal (εzk t Q) + εse t Q +
        Ar.verifier.knowledgeError β (t + Q * (ofBase B 𝒫 adm).q + Ar.verifier.kq) +
        2 * Q * εc :=
  insiderForgeProb_le_zk_muEufProb_of A ert hB hpub href hcorr hz facts.covers facts.zk facts.se
    facts.knowledge.some extL hext Q f₀ hS

omit [DecidableEq X₀] in
/-- **BKM06 Definition 7 from zero knowledge, simulation extraction and MU-EUF-CMA^corr, for a
base signer whose refusals are bounded on average over the key coins**
(`insiderForgeProb_le_zk_muEufProb_refuseAvg_of` over the properties `facts`): the multi-user
forger at the empty refusal predicate (`BaseSigner.noRefusal`), at the cost `Q · n · ρ`. -/
theorem insiderForgeProb_le_zk_muEufProb_refuseAvg [NeZero n] [Nonempty Pf] [DecidableEq X₀]
    (hB : B.OracleFree) {pubOf : B.Coins → B.Pub} (hpub : B.PubOfCoins pubOf) {ρ : ℝ≥0∞}
    (hρ : B.RefuseAvgWithin adm ρ) {εc : ℝ≥0∞} (hcorr : B.CorrectWithin εc)
    (hz : ZKRingHyps B adm stmt check input fw enc relH rel wit)
    {SC : Type} [Fintype SC] [DecidableEq SC]
    {Sim : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC} {p₀ : Option Proof}
    {ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK} {εc' : ℕ → ℝ≥0∞} {εzk : ℕ → ℕ → ℝ}
    {εse : ℕ → ℕ → ℝ≥0∞} {β : ℕ → ℝ≥0∞} {εwi : ℕ → ℝ}
    (facts : NARG.QROM.RingArgumentFacts Ar rel relH Sim ert.isNil p₀ ext εc' εzk εse β εwi)
    (extL : X₀ → DB (Bits m) (Out k e) → List WitK)
    (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (Q : ℕ) (f₀ : B.MUForgery) {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    insiderForgeProb A Q ≤
      muEufProb (zkForger A (wit := wit) B.noRefusal pubOf Q (zkPsim ert Sim p₀) extL
          Ar.verifier.kq f₀)
        (zkQ' A ert Sim p₀ Q S w P') +
        ENNReal.ofReal (εzk t Q) + εse t Q +
        Ar.verifier.knowledgeError β (t + Q * (ofBase B 𝒫 adm).q + Ar.verifier.kq) +
        2 * Q * εc + Q * (n * ρ) :=
  insiderForgeProb_le_zk_muEufProb_refuseAvg_of A ert hB hpub hρ hcorr hz facts.covers facts.zk
    facts.se facts.knowledge.some extL hext Q f₀ hS

end ZKBound

end RingSignature.Insider

end GordieHowe
