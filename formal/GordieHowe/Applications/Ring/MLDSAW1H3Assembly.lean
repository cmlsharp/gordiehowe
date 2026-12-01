-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.MLDSAW1H3Run
public import GordieHowe.Applications.Ring.MLDSAW1KeyFreeH3Chain
public import GordieHowe.Applications.Ring.MLDSAW1HedgedPS
public import GordieHowe.Applications.Ring.MLDSAW1H3Cases
public import GordieHowe.Applications.Ring.RingForgerZK
public import GordieHowe.Applications.Ring.W1ProofReads

@[expose] public section

/-!
# The unforgeability bound of the converted ML-DSA ring signature publishing `w₁`, by case

The forgery probability (BKM06 Definition 7) of the converted scheme `w1ConvConcrete` at the
concrete primitives, through the empty-ring step (`w1Concrete.insiderForgeProb_le_nonempty`), the
backbone of the key-free chain at the proof system `w1HPS` checking a nonempty ring
(`insiderForgeProb_le_w1KFChain`) and the split of the forger's win into its cases
(`tsum_simProb_w1Goal_le`).

- `w1ConvAdv`: the adversary against the converted scheme relabelled to the verifier rejecting the
  empty ring, read against the hedged scheme of `w1HPS`.
- `QueryBoundedAdversary.tsum_absorbAssign_restrictAt_mapOut`, `ENNReal.tsum3_add_const`: averages
  of absorbed adversaries and of constants.
- `tsum_simProb_w1Goal_le_chain`, `WbbC_eq`, `tsum_WbbC_eq`, `w1KFChainAvg_le_cases`: the backbone's
  average split into the cases.
- `insiderForgeProb_w1ConvAdv_le_backbone`, `w1ConvConcrete.insiderForgeProb_le_w1ConvAdv`,
  `w1ConvConcrete.insiderForgeProb_le_backbone`: the empty-ring step and the backbone.
- `w1ConvConcrete.insiderForgeProb_le_cases_aux` (private): the bound by case.
- `w1ChainAdv_width_le`: a schedule bound of the adversary bounds the width of the chain's
  adversary.
- `w1ArgH3HopError`, `w1ArgH3CaseError`: the hops to the key-free relay challenger and
  the cases of the forger's win.
- `w1ChainQ_eq`, `ENNReal.add_regroup7`: the chain's query count and a regrouping.
- `w1ConvConcrete.insiderForgeProb_le_of` (**the bound by case over a non-interactive argument**):
  for an argument whose verifier covers its claim check, everlasting zero knowledge,
  simulation-sound extractable, with a knowledge bound and queries off the mask points, at the
  generic errors `w1ArgH3HopError`, `w1ArgH3CaseError`, `εse`, `εzk` and `knowledgeError β`.

The headline at an spBCS compilation, `w1ConvConcrete.insiderForgeProb_le`, is its instance at
`SPBCS.toArgument` (`GordieHowe/Applications/Ring/Instance/W1ConvSPBCS.lean`).
-/

open scoped ENNReal

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.Quantum GordieHowe.Signature RingSignature.KeyFree RingSignature.Insider
open GordieHowe.QROM IOP SPTerm GordieHowe.IOP GordieHowe.MLDSA.Regularity
open _root_.MLDSA.Concrete GordieHowe.MLDSA.Spec
open NARG (Claim)

attribute [local instance] concreteNTTRingOps

/-! ### Over a non-interactive argument -/

section Argument

variable {p : Params} {T : ℕ} {Msg : Type} {N reps : ℕ}
  {m kh e : ℕ} {I J Y₁ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [AddGroup Y₁] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  {sp : OracleSplit (BitStr I J) Y₁ (XOut kh e)}
  [NeZero (bucketCount p)] [Nonempty (MaskBox p)] [Fintype Msg] [DecidableEq Msg]
  {O : W1Oracles (Bits m) (BitStr I J) p (concretePrimitivesKeyGen p) Msg N
    reps}
  {MO : MaskOracle (Bits m) (BitStr I J) p T Msg} {βmin : ℚ≥0} {tol : ℕ}
  {kr D : ℕ} [NeZero D] [Nonempty Msg]
  [Nonempty (FIPSSignature p (concretePrimitivesKeyGen p))]
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m kh e Qy (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
    (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop}
  [hadm : DecidablePred adm] {n Q : ℕ} [NeZero n]

local notation "Xq" => Bits m
local notation "Pc" => concretePrimitivesKeyGen p
local notation "bmc" => (fun (_ : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N) (m : Msg) => m)
local notation "Lh" => hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D
local notation "Lf" => freshLoop (concretePrimitivesKeyGen p) O MO βmin kr D
local notation "Bc" => w1ConcreteBase p O MO βmin tol kr D (RMsg := Msg) bmc
local notation "Bf" => freshBase (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
local notation "X₀f" => W1ExpStmt (concretePrimitivesKeyGen p) Msg N
local notation "PSc" => w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) Lh bmc Ar dec
local notation "PSn" => w1PSNonempty sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) Lh
  bmc Ar dec
local notation "chkN" => fun (x : RingSignature.RingStmt (freshBase (concretePrimitivesKeyGen p) O
  MO βmin tol (concreteEnc p) kr D bmc)) =>
  decide (Subtype.val (RingSignature.RingStmtOf.ring x) ≠ [])
attribute [local instance] admDecF

/-- **The absorbed adversary restricted and relabelled, value by value**: the average over the
auxiliary inputs of a function of the algorithm of `((𝒜.absorbAssign (pure ()) G …).restrictAt sp ω)
.mapOut f` is the average over `𝒜.aux` (paired with `()`) of the function at
`(((𝒜.alg a).absorbAssign G Q).restrictAt sp ω).mapOut f`. -/
theorem _root_.GordieHowe.Quantum.QueryBoundedAdversary.tsum_absorbAssign_restrictAt_mapOut
    {X Y Y₁ Y₂ Req Resp O O' Req' Resp' Xs Ys : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [AddGroup Ys]
    [Fintype Ys] [DecidableEq Ys] [Fintype Req] [DecidableEq Req] [Fintype Resp]
    [DecidableEq Resp] [Fintype Req'] [DecidableEq Req'] [Fintype Resp'] [DecidableEq Resp']
    [Inhabited Req] [Inhabited X] [Inhabited Req'] [Nonempty X] [AddGroup Y] [AddGroup Y₁]
    [AddGroup Y₂] [Nonempty Y] [Nonempty Y₂] {t : ℕ}
    (𝒜 : QueryBoundedAdversary X Y Req Resp O t)
    (G : AssignRelay X Y Req Resp Req' Resp' Xs Ys) (qG : ℕ) (hG : G.qG ≤ qG) (qP : ℕ)
    (hP : G.qP ≤ qP) (Q : ℕ) (sp : Y ≃+ Y₁ × Y₂) (ω : X → Y₁) (f : O × (X → Option Y) → O')
    -- TODO(unbundle-M4): the shape of the algorithm varies with the auxiliary input, so `F` is
    -- shape-polymorphic.
    (F : ∀ {sh : AlgShape X Y₂ Req' Resp'}, AdaptiveIAlg sh O' → ℝ≥0∞) :
    ∑' a, (((𝒜.absorbAssign (PMF.pure ()) (fun _ => G) qG (fun _ => hG) qP (fun _ => hP)
        Q).restrictAt sp ω).mapOut f).aux a *
      F ((((𝒜.absorbAssign (PMF.pure ()) (fun _ => G) qG (fun _ => hG) qP (fun _ => hP)
        Q).restrictAt sp ω).mapOut f).alg a) =
    ∑' a, (𝒜.aux.bind fun a => (PMF.pure ()).map fun s => (a, s)) a *
      F (((((𝒜.alg a.1).absorbAssign G Q).restrictAt sp ω).mapOut f)) := by
  dsimp only [QueryBoundedAdversary.mapOut, QueryBoundedAdversary.restrictAt,
    QueryBoundedAdversary.absorbAssign]
  rfl

/-- **`tsum_absorbAssign_restrictAt_mapOut` across a change of the response type**: the same
identity, read on the right at a relay `G₂` and a function `F₂` that agree with `G₁` and `F₁` up to
the equal response types `Resp₁ = Resp₂`. -/
theorem _root_.GordieHowe.Quantum.QueryBoundedAdversary.tsum_absorbAssign_restrictAt_mapOut_congr
    {X Y Y₁ Y₂ Req Resp O O' Req' Resp₁ Resp₂ Xs Ys : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    [AddGroup Ys] [Fintype Ys] [DecidableEq Ys] [Fintype Req] [DecidableEq Req] [Fintype Resp]
    [DecidableEq Resp] [Fintype Req'] [DecidableEq Req'] [fR₁ : Fintype Resp₁]
    [dR₁ : DecidableEq Resp₁] [fR₂ : Fintype Resp₂] [dR₂ : DecidableEq Resp₂]
    [Inhabited Req] [Inhabited X] [Inhabited Req'] [Nonempty X] [AddGroup Y] [AddGroup Y₁]
    [AddGroup Y₂] [Nonempty Y] [Nonempty Y₂] {t : ℕ}
    (𝒜 : QueryBoundedAdversary X Y Req Resp O t)
    (G₁ : AssignRelay X Y Req Resp Req' Resp₁ Xs Ys) (G₂ : AssignRelay X Y Req Resp Req' Resp₂ Xs Ys)
    (qG : ℕ) (hG : G₁.qG ≤ qG) (qP : ℕ) (hP : G₁.qP ≤ qP) (Q : ℕ) (sp : Y ≃+ Y₁ × Y₂)
    (ω : X → Y₁) (f : O × (X → Option Y) → O')
    (F₁ : ∀ {sh : AlgShape X Y₂ Req' Resp₁}, AdaptiveIAlg sh O' → ℝ≥0∞)
    (F₂ : ∀ {sh : AlgShape X Y₂ Req' Resp₂}, AdaptiveIAlg sh O' → ℝ≥0∞)
    (hR : Resp₁ = Resp₂) (hf : fR₁ ≍ fR₂) (hd : dR₁ ≍ dR₂) (hGG : G₁ ≍ G₂)
    (hF : @F₁ ≍ @F₂) :
    ∑' a, (((𝒜.absorbAssign (PMF.pure ()) (fun _ => G₁) qG (fun _ => hG) qP (fun _ => hP)
        Q).restrictAt sp ω).mapOut f).aux a *
      F₁ ((((𝒜.absorbAssign (PMF.pure ()) (fun _ => G₁) qG (fun _ => hG) qP (fun _ => hP)
        Q).restrictAt sp ω).mapOut f).alg a) =
    ∑' a, (𝒜.aux.bind fun a => (PMF.pure ()).map fun s => (a, s)) a *
      F₂ (((((𝒜.alg a.1).absorbAssign G₂ Q).restrictAt sp ω).mapOut f)) := by
  subst hR
  cases hf
  cases hd
  cases hGG
  cases hF
  exact QueryBoundedAdversary.tsum_absorbAssign_restrictAt_mapOut 𝒜 G₁ qG hG qP hP Q sp ω f F₁

/-- **An average of a sum with constants**: for distributions `u`, `v`, `r`, the triple average of
`W x y z + c + d` is the triple average of `W` plus `c + d`. -/
theorem _root_.GordieHowe.ENNReal.tsum3_add_const {α β γ : Type} (u : PMF α) (v : PMF β)
    (r : PMF γ) (W : α → β → γ → ℝ≥0∞) (c d : ℝ≥0∞) :
    ∑' x, u x * ∑' y, v y * ∑' z, r z * (W x y z + c + d) =
      (∑' x, u x * ∑' y, v y * ∑' z, r z * W x y z) + c + d := by
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    add_assoc]

local notation "PSh" => w1HPS sp (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
  Ar dec chkN
local notation "PSf" => (PSh)
local notation "Sh" => hedgedScheme (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D
  bmc PSh adm
local notation "Sf" => freshScheme (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D
  bmc PSh adm

variable (O MO βmin tol kr D Ar dec adm) in
/-- **The adversary against the converted scheme, its verifier rejecting the empty ring**: `A`
relabelled to the scheme of `w1PSNonempty` (`UnforgeAdversary.withVerify`), read as an adversary
against the hedged scheme of `w1HPS` at the check of a nonempty ring (`w1HPS_eq_w1PSNonempty`). -/
abbrev w1ConvAdv {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) :
    InsiderAdversary (Sh) n (OracleView.queriesOnly Xq (BitStr I J)) t :=
  UnforgeAdversary.withVerify (S := ofBase Bc PSc adm) (ofBase Bc PSn adm).verify
    (SideOracle.none _) A
variable [Inhabited Pf]

omit [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁] [Nonempty Msg]
  [Nonempty (FIPSSignature p (concretePrimitivesKeyGen p))] [Inhabited Pf]
  in
/-- **The width bound of the chain's adversary, scaled by the statement program's `2N` reads**: the
bound passed to `thenProgOut`. A named proof whose arguments are variables, so definitions keep it
as it is and statements and definitions spell the same term. -/
theorem w1WidthMul {t : ℕ} {A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t} {w : ℕ}
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D Ar dec adm A) pks).alg a).width ≤ w)
    (pks : Fin n → (Bf).PK) :
    ∀ a, ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D Ar dec adm A) pks).alg a).width *
          (2 * N) ≤ w * (2 * N) :=
  fun a => Nat.mul_le_mul_right _ (hw pks a)

set_option hygiene false
set_option quotPrecheck false

/-- The adversary of the chain at `keys`, followed by the program statement of its forgery. -/
local notation "TPA" keys:max => (QueryBoundedAdversary.thenProgOut (w1ChainAdv
  (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D Ar dec adm A)
    (fun i => (Bf).pk (keys i)))
  (w1ForgeStmtProg sp (concretePrimitivesKeyGen p) O bmc)
  (2 * N) (w1ForgeStmtProg_queries sp (concretePrimitivesKeyGen p) O bmc) (w * (2 * N))
  (w1WidthMul hw (fun i => (Bf).pk (keys i))))

/-- The auxiliary input of the absorbed adversary at `keys`. -/
local notation "auxC" keys:max => ((TPA keys).aux.bind fun a => (PMF.pure ()).map fun s => (a, s))

/-- The encoding of the main requests at `keys`. -/
local notation "pencC" => fun (keys : Fin n → (Bf).KeyCoins) => w1Enc (PS := PSh) (adm := adm)
  (Q := Q) fun i => (Bf).pk (keys i)

/-- The simulator of the main proofs. -/
local notation "PsimC" => ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst))

/-- The run's adversary at `keys`, `sc`, `ω` and the auxiliary input `a`. -/
local notation "AdvRc" keys:max sc:max ω:max a:max =>
  (((((TPA keys).alg a.1).absorbAssign
    (Resp' := MUResponse (freshBase (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D
      bmc).core ⊕ Option Proof)
    (kfRelaySide sp (freshBase (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc)
      (fun j => (freshBase (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc).pk
        (keys j))
      (w1KFFactors (T := T) (concretePrimitivesKeyGen p) O sp βmin tol (concreteEnc p) kr D bmc
        h.hO)
      (w1KFStmt (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc sp)
      (w1ToR (PS := PSh) (Q := Q)) (w1DummyR (PS := PSh) (Q := Q)) sc ω w1Idle) Q).restrictAt sp
    ω).mapOut Prod.fst)

/-- The run's adversary, its responses read at the proofs of `PSf`. -/
local notation "AdvRcP" keys:max sc:max ω:max a:max =>
  (((((TPA keys).alg a.1).absorbAssign
    (Resp' := MUResponse (freshBase (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D
      bmc).core ⊕ Option Proof)
    (w1SideRelay sp (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
        Ar dec adm chkN h keys sc ω) Q).restrictAt sp
          ω).mapOut Prod.fst)

/-- The forger's win at `w1Goal` in the run of `AdvRc keys sc ω a`. -/
local notation "WinRc" keys:max sc:max ω:max a:max =>
  simProb (outEquiv kh e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel
      (concretePrimitivesKeyGen
    p) O
      MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q) (enc := w1Enc (PS := PSh) (adm := adm) (Q
        := Q)
      fun i => (Bf).pk (keys i))
      (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) keys Q (AdvRc keys sc ω a)) PsimC Q
      (Ar.verifier.kq))
    (forgerWinsKF (rel := w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
      PSh adm n Q) (enc := w1Enc (PS := PSh) (adm := adm) (Q := Q)
      fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) keys Q
      (AdvRc keys sc ω a) PsimC ext (fun _ w => w) (w1Goal (concretePrimitivesKeyGen p) O MO βmin
        tol (concreteEnc p) kr D bmc adm sp (fun j => (Bf).pk (keys j)) ω))

/-- The canonical witness's goal `Gl` in the run of `AdvRc keys sc ω a`. -/
local notation "CanRc" keys:max sc:max ω:max a:max Gl:max =>
  simProb (outEquiv kh e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel
      (concretePrimitivesKeyGen
    p) O
      MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q) (enc := w1Enc (PS := PSh) (adm := adm) (Q
        := Q)
      fun i => (Bf).pk (keys i))
      (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) keys Q (AdvRc keys sc ω a)) PsimC Q
      (Ar.verifier.kq))
    (forgerCanonKF (rel := w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
      PSh adm n Q) (enc := w1Enc (PS := PSh) (adm := adm) (Q := Q)
      fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) keys Q
      (AdvRc keys sc ω a) PsimC extL (fun _ w => w) (w1Ok (concretePrimitivesKeyGen p) O MO βmin tol
        (concreteEnc p) kr D bmc adm (fun j => (Bf).pk (keys j))) Gl)

/-- The forger's win at `w1Goal` for an algorithm `B` at `keys` and `ω`. -/
local notation "WinFc" keys:max ω:max => fun {shB : AlgShape Xq (XOut kh e) (MURequest (SignOracle.none (Bf).core) n ⊕ W1Rq (concretePrimitivesKeyGen p) O MO βmin tol
      (concreteEnc p) kr D bmc PSh adm n Q) (MUResponse (Bf).core ⊕ Option Proof)} (B : AdaptiveIAlg shB ((KeyRing (PubKey p (concretePrimitivesKeyGen p)) N × Msg × (BucketVec p × Option Proof))
      × X₀f)) =>
  simProb (outEquiv kh e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel
      (concretePrimitivesKeyGen
    p) O
      MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q) (enc := w1Enc (PS := PSh) (adm := adm)
      (Q := Q) fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) keys Q B) PsimC Q
      (Ar.verifier.kq))
    (forgerWinsKF (rel := w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
      PSh adm n Q) (enc := w1Enc (PS := PSh) (adm := adm) (Q := Q) fun i => (Bf).pk (keys i))
      (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) keys Q B PsimC ext (fun _ w => w)
      (w1Goal (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc adm sp
        (fun j => (Bf).pk (keys j)) ω))

/-- The forger's win at `w1Goal` for an algorithm with the responses of `PSf`. -/
local notation "WinFcP" keys:max ω:max => fun {shB : AlgShape Xq (XOut kh e) (MURequest (SignOracle.none (Bf).core) n ⊕ W1Rq (concretePrimitivesKeyGen p) O MO βmin tol
      (concreteEnc p) kr D bmc PSh adm n Q) (MUResponse (Bf).core ⊕ Option Proof)} (B : AdaptiveIAlg shB ((KeyRing (PubKey p (concretePrimitivesKeyGen p)) N × Msg × (BucketVec p × Option Proof))
      × X₀f)) =>
  simProb (outEquiv kh e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel
      (concretePrimitivesKeyGen
    p) O
      MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q) (enc := w1Enc (PS := PSh) (adm := adm)
      (Q := Q) fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) keys Q B) PsimC Q
      (Ar.verifier.kq))
    (forgerWinsKF (rel := w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
      PSh adm n Q) (enc := w1Enc (PS := PSh) (adm := adm) (Q := Q) fun i => (Bf).pk (keys i))
      (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) keys Q B PsimC ext (fun _ w => w)
      (w1Goal (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc adm sp
        (fun j => (Bf).pk (keys j)) ω))

/-- The forger's win at `w1Goal` in the absorbed run at `keys`, `sc` and `ω`, averaged over the
auxiliary input (the summand of the backbone). -/
local notation "WbbC" keys:max sc:max ω:max => (∑' a, ((((QueryBoundedAdversary.thenProgOut
  (w1ChainAdv Pc O MO βmin tol (concreteEnc p) kr D
                bmc Ar dec adm
                    chkN (w1ConvAdv O MO βmin tol
                  kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                      (w1ForgeStmtProg_queries sp Pc O bmc)
                        (w * (2 * N))
                      (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                    (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                        Ar dec adm
                      chkN h
                      keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp ω).mapOut
                    Prod.fst).aux a *
                simProb (outEquiv kh e)
                  (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel Pc O MO βmin tol
                      (concreteEnc p) kr
                    D bmc PSh adm n Q)
                    (enc := w1Enc fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q)
                    (w1PrfOf Ar) keys Q
                      (((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                        (concreteEnc p)
                        kr D bmc Ar dec adm chkN (w1ConvAdv
                          O MO βmin tol kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                        (w1ForgeStmtProg_queries sp Pc O bmc) (w * (2 * N))
                        (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                      (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                          Ar dec
                        adm chkN
                        h keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp
                          ω).mapOut
                      Prod.fst).alg a))
                    ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst)) Q (Ar.verifier.kq))
                  (forgerWinsKF (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
                    (enc := w1Enc fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q)
                    (w1PrfOf Ar) keys Q
                      (((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                        (concreteEnc p)
                        kr D bmc Ar dec adm chkN (w1ConvAdv
                          O MO βmin tol kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                        (w1ForgeStmtProg_queries sp Pc O bmc) (w * (2 * N))
                        (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                      (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                          Ar dec
                        adm chkN
                        h keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp
                          ω).mapOut
                      Prod.fst).alg a)
                    ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst)) ext (fun _ w => w)
                    (w1Goal Pc O MO βmin tol (concreteEnc p) kr D bmc adm sp (fun i => (Bf).pk
                      (keys i))
                      ω)))

set_option quotPrecheck true
set_option hygiene true

/-- **`tsum_simProb_w1Goal_le` at the adversary of the chain.** -/
theorem tsum_simProb_w1Goal_le_chain
    [DecidableRel (w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm
      n Q)]
    (hp : p.isApproved) (_hk : 0 < kh) (h : W1OracleFacts O MO sp)
    {Dq : Set (Bits m)} (_hD : Ar.QueriesWithin Dq)
    (_hQm : ∀ z ∈ Dq, z ∉ Set.range MO.pt)
    (_c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
      Pf)
    {t w : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t)
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
          Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D
            Ar dec
          adm A) pks).alg a).width ≤
        w)
    (hcov : Ar.CheckCovers) {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (_hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) Sim εzk)
    {ext : X₀f → DB Xq (Out kh e) → Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    (hext : ∀ x D, (extL x D : Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) = ext x D)
    (p₀ : Option Proof) :
    (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
        ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
          ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * WinRc ξ sc ω a) ≤
    (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
        ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
          ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * CanRc ξ sc ω a (fun f _ w
            => w1CaseU (bmsg := bmc) O sp ω f w)) +
      (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
        ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
          ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * CanRc ξ sc ω a (fun _ rs w
            => ∃ e' ∈ rs, (w1SignEntry e').isSome = true ∧
          w1EntrySig e' = some w.sig ∧
          KFSignedAsk (PS := PSf) (adm := adm) sp Bf (fun j => (Bf).pk (ξ j))
            (w1KFFactors (T := T) Pc O sp βmin tol (concreteEnc p) kr D bmc h.hO)
            (w1StmtPω Pc O MO βmin tol (concreteEnc p) kr D bmc sp) (w1ToR (Q := Q)) sc ω e')) +
      Lattice.keyGenMsisMultiWinProb p Pc (Lattice.msisStrictBoundZ p) (Lattice.msisBoundU p) n
        (fun ξ => ((PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁)).bind fun sc =>
          (PMF.uniformOfFintype (Xq → Y₁)).bind fun ω =>
            (w1SecondRunLaw (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
              (dummyS := w1DummyS PSh adm n Q) Ar (Ar.verifier.kq) pencC
                  (w1PrfOf Ar)
              (fun ξ _ _ => auxC ξ)
              (fun ξ sc ω a => AdvRc ξ sc ω a) PsimC extL
              (fun ξ => w1Ok Pc O MO βmin tol (concreteEnc p) kr D bmc adm
                (fun j => (Bf).pk (ξ j))) ξ sc ω).map fun o => (o.1, sc, ω, o.2.1, o.2.2)).map
          (w1MsisReadout sp h.hO ξ)) +
      trCollAt Pc n := by
  have hR := tsum_simProb_w1Goal_le (Ar := Ar) (dec := dec) (chk := chkN) (Q := Q)
    (rel := w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
    (dummyS := w1DummyS PSh adm n Q) sp hp h.hO h.hdisj h.uniformSplit.muPt_injective
    (Ar.verifier.kq) pencC (w1PrfOf Ar) w1Idle rfl (fun ξ _ _ => auxC ξ)
    (fun ξ _ _ a => (TPA ξ).alg a.1) PsimC ext extL hext
  exact hR

omit [Nonempty Y₁] in
/-- **The backbone's summand at `keys`, `sc` and `ω` is the summand of
`tsum_simProb_w1Goal_le`** (`QueryBoundedAdversary.tsum_absorbAssign_restrictAt_mapOut`). -/
theorem WbbC_eq
    [DecidableRel (w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm
      n Q)]
    (_hp : p.isApproved) (_hk : 0 < kh) (h : W1OracleFacts O MO sp)
    {Dq : Set (Bits m)} (_hD : Ar.QueriesWithin Dq)
    (_hQm : ∀ z ∈ Dq, z ∉ Set.range MO.pt)
    (_c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
      Pf)
    {t w : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t)
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
          Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D
            Ar dec
          adm A) pks).alg a).width ≤
        w)
    (hcov : Ar.CheckCovers) {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (_hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) Sim εzk)
    {ext : X₀f → DB Xq (Out kh e) → Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    (hext : ∀ x D, (extL x D : Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) = ext x D)
    (p₀ : Option Proof)
    (keys : Fin n → _root_.MLDSA.Bytes 32) (sc : Fin Q → KFCoins (p := p) (T := T) kr D Y₁)
    (ω : Xq → Y₁) :
    WbbC keys sc ω = ∑' a, (auxC keys) a * WinRc keys sc ω a := by
  -- TODO(unbundle-M4): read the right side at the relay and win of `AdvRc` through one equality of
  -- response types (comparing the two algorithm shapes inside the win times out).
  have hR := QueryBoundedAdversary.tsum_absorbAssign_restrictAt_mapOut_congr
    (Resp₂ := MUResponse (Bf).core ⊕ Option Proof) (TPA keys)
    (w1SideRelay sp (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
        Ar dec adm chkN h keys sc ω)
    (kfRelaySide sp (freshBase (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc)
      (fun j => (freshBase (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc).pk
        (keys j))
      (w1KFFactors (T := T) (concretePrimitivesKeyGen p) O sp βmin tol (concreteEnc p) kr D bmc
        h.hO)
      (w1KFStmt (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc sp)
      (w1ToR (PS := PSh) (Q := Q)) (w1DummyR (PS := PSh) (Q := Q)) sc ω w1Idle)
    1 le_rfl 1 le_rfl Q sp ω Prod.fst (WinFcP keys ω) (WinFc keys ω) rfl HEq.rfl HEq.rfl HEq.rfl
    HEq.rfl
  exact hR.trans (tsum_congr fun a => congrArg (_ * ·) rfl)

/-- **The backbone's average is the average of `tsum_simProb_w1Goal_le`** at the adversary of the
chain. -/
theorem tsum_WbbC_eq
    [DecidableRel (w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm
      n Q)]
    (hp : p.isApproved) (hk : 0 < kh) (h : W1OracleFacts O MO sp)
    {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hQm : ∀ z ∈ Dq, z ∉ Set.range MO.pt)
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
      Pf)
    {t w : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t)
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
          Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D
            Ar dec
          adm A) pks).alg a).width ≤
        w)
    (hcov : Ar.CheckCovers) {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) Sim εzk)
    {ext : X₀f → DB Xq (Out kh e) → Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    (hext : ∀ x D, (extL x D : Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) = ext x D)
    (p₀ : Option Proof) :
    ∑' keys, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) keys *
      ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
        ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * WbbC keys sc ω =
    (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
        ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
          ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * WinRc ξ sc ω a) := by
  refine tsum_congr fun keys => congrArg _ (tsum_congr fun sc => congrArg _
    (tsum_congr fun ω => congrArg _ ?_))
  exact WbbC_eq (Ar := Ar) (dec := dec) (Q := Q) hp hk h hD hQm c₀ A hw hcov hzk hext p₀ keys sc ω

/-- **The backbone's average splits into the three cases** (`tsum_simProb_w1Goal_le` at the
adversary of the chain): the average over the key coins, the side coins and the base components of
the forger's win at `w1Goal` plus the simulation-extraction and zero-knowledge errors is at most the
averages of case U and of the guess, the Module-SIS term, `trCollAt` and the two errors. -/
theorem w1KFChainAvg_le_cases
    [DecidableRel (w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm
      n Q)]
    (hp : p.isApproved) (hk : 0 < kh) (h : W1OracleFacts O MO sp)
    {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hQm : ∀ z ∈ Dq, z ∉ Set.range MO.pt)
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
      Pf)
    {t w : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t)
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
          Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D
            Ar dec
          adm A) pks).alg a).width ≤
        w)
    (hcov : Ar.CheckCovers) {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) Sim εzk)
    {ext : X₀f → DB Xq (Out kh e) → Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    (hext : ∀ x D, (extL x D : Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) = ext x D)
    (p₀ : Option Proof)
    {εse : ℕ → ℕ → ℝ≥0∞} :
        ∑' keys, PMF.uniformOfFintype (Fin n → (Bf).KeyCoins) keys *
          ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
            ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω *
              (∑' a, ((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                (concreteEnc p) kr D
                bmc Ar dec adm
                    chkN (w1ConvAdv O MO βmin tol
                  kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                      (w1ForgeStmtProg_queries sp Pc O bmc)
                        (w * (2 * N))
                      (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                    (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                        Ar dec adm
                      chkN h
                      keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp ω).mapOut
                    Prod.fst).aux a *
                simProb (outEquiv kh e)
                  (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel Pc O MO βmin tol
                      (concreteEnc p) kr
                    D bmc PSh adm n Q)
                    (enc := w1Enc fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q)
                    (w1PrfOf Ar) keys Q
                      (((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                        (concreteEnc p)
                        kr D bmc Ar dec adm chkN (w1ConvAdv
                          O MO βmin tol kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                        (w1ForgeStmtProg_queries sp Pc O bmc) (w * (2 * N))
                        (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                      (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                          Ar dec
                        adm chkN
                        h keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp
                          ω).mapOut
                      Prod.fst).alg a))
                    ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst)) Q (Ar.verifier.kq))
                  (forgerWinsKF (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
                    (enc := w1Enc fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q)
                    (w1PrfOf Ar) keys Q
                      (((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                        (concreteEnc p)
                        kr D bmc Ar dec adm chkN (w1ConvAdv
                          O MO βmin tol kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                        (w1ForgeStmtProg_queries sp Pc O bmc) (w * (2 * N))
                        (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                      (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                          Ar dec
                        adm chkN
                        h keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp
                          ω).mapOut
                      Prod.fst).alg a)
                    ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst)) ext (fun _ w => w)
                    (w1Goal Pc O MO βmin tol (concreteEnc p) kr D bmc adm sp (fun i => (Bf).pk
                      (keys i))
                      ω)) +
                εse (t + w * (2 * N) + Q * 1 + Q * 1) Q +
                ENNReal.ofReal (εzk (t + w * (2 * N) + Q * 1 + Q * 1) Q))
                    ≤
    (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
        ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
          ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * CanRc ξ sc ω a (fun f _ w
            => w1CaseU (bmsg := bmc) O sp ω f w)) +
      (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
        ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
          ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * CanRc ξ sc ω a (fun _ rs w
            => ∃ e' ∈ rs, (w1SignEntry e').isSome = true ∧
          w1EntrySig e' = some w.sig ∧
          KFSignedAsk (PS := PSf) (adm := adm) sp Bf (fun j => (Bf).pk (ξ j))
            (w1KFFactors (T := T) Pc O sp βmin tol (concreteEnc p) kr D bmc h.hO)
            (w1StmtPω Pc O MO βmin tol (concreteEnc p) kr D bmc sp) (w1ToR (Q := Q)) sc ω e')) +
      Lattice.keyGenMsisMultiWinProb p Pc (Lattice.msisStrictBoundZ p) (Lattice.msisBoundU p) n
        (fun ξ => ((PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁)).bind fun sc =>
          (PMF.uniformOfFintype (Xq → Y₁)).bind fun ω =>
            (w1SecondRunLaw (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
              (dummyS := w1DummyS PSh adm n Q) Ar (Ar.verifier.kq) pencC
                  (w1PrfOf Ar)
              (fun ξ _ _ => auxC ξ)
              (fun ξ sc ω a => AdvRc ξ sc ω a) PsimC extL
              (fun ξ => w1Ok Pc O MO βmin tol (concreteEnc p) kr D bmc adm
                (fun j => (Bf).pk (ξ j))) ξ sc ω).map fun o => (o.1, sc, ω, o.2.1, o.2.2)).map
          (w1MsisReadout sp h.hO ξ)) +
      trCollAt Pc n +
      εse (t + w * (2 * N) + Q * 1 + Q * 1) Q +
      ENNReal.ofReal (εzk (t + w * (2 * N) + Q * 1 + Q * 1) Q) := by
  refine le_of_eq_of_le (ENNReal.tsum3_add_const (PMF.uniformOfFintype _)
    (PMF.uniformOfFintype _) (PMF.uniformOfFintype _)
    (fun (keys : Fin n → (Bf).KeyCoins) (sc : Fin Q → KFCoins (p := p) (T := T) kr D Y₁)
      (ω : Xq → Y₁) => WbbC keys sc ω)
    (εse (t + w * (2 * N) + Q * 1 + Q * 1) Q)
    (ENNReal.ofReal (εzk (t + w * (2 * N) + Q * 1 + Q * 1) Q)))
        (add_le_add
      (add_le_add ?_ le_rfl) le_rfl)
  exact (le_of_eq (tsum_WbbC_eq (Ar := Ar) (dec := dec) (Q := Q) hp hk h
    hD hQm c₀ A hw hcov hzk hext p₀)).trans
    (tsum_simProb_w1Goal_le_chain (Ar := Ar) (dec := dec) (Q := Q) hp hk h
      hD hQm c₀ A hw hcov hzk hext p₀)

/-- **The converted scheme's forgery probability, through the empty-ring step and the backbone**
(`insiderForgeProb_le_w1KFChain` at the check of a nonempty ring). -/
theorem insiderForgeProb_w1ConvAdv_le_backbone
    [DecidableRel (w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm
      n Q)]
    (hp : p.isApproved) (h : W1OracleFacts O MO sp)
    {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hQm : ∀ z ∈ Dq, z ∉ Set.range MO.pt)
    (_c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
      Pf)
    {t w : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t)
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
          Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D
            Ar dec
          adm A) pks).alg a).width ≤
        w)
    (hcov : Ar.CheckCovers) {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) Sim εzk)
    {ext : X₀f → DB Xq (Out kh e) → Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    (hext : ∀ x D, (extL x D : Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) = ext x D)
    (p₀ : Option Proof)
    {εse : ℕ → ℕ → ℝ≥0∞}
    (hse : Ar.SimExtractable (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) ext (Sim.abortOn w1IsDummy p₀) εse) :
    insiderForgeProb (w1ConvAdv O MO βmin tol kr D Ar dec adm A) Q ≤
      (ENNReal.ofReal (((Q * kr).choose 2 * (2 ^ 256 : ℝ)⁻¹ + 2 * t * √((Q * kr : ℕ) * (2 ^ 256 :
        ℝ)⁻¹)) +
      Q * (√((kr * T : ℝ) * (n * commitPointAt Pc) *
            (t + max (Sf).q (SideOracle.none Sf).q * Q)) +
        (kr * T : ℝ) * (n * commitPointAt Pc) *
            (t + max (Sf).q (SideOracle.none Sf).q * Q) / 2) +
      2 * √(t + w * ((2 * N + Ar.verifier.kq : ℕ) :
          ℝ) + Q : ℝ) *
        √((t + w * ((2 * N + Ar.verifier.kq : ℕ) :
            ℝ) + (1 + kr * T +
          max (Sf).q (SideOracle.none Sf).q) * Q : ℝ) *
          (Q * (2 * kr * T * (n * commitPointAt Pc)))) +
      Q * (((kr * T).choose 2 : ℝ) * (n * commitPointAt Pc))) +
      ((12 * ((t + Q * (w1KFq N reps kr T + 2 * N +
            max 0 (w1MainProver (adm := adm) sp Ar dec n Q
              chkN).q) + (N + Q) : ℕ) :
            ℝ≥0∞) ^ 2 *
          ((t + Q * (w1KFq N reps kr T + 2 * N +
            max 0 (w1MainProver (adm := adm) sp Ar dec n Q
              chkN).q) + (N + Q) - 1 : ℕ) :
            ℝ≥0∞) / Fintype.card (MLDSA.Bytes 64) +
          2 * (N + Q : ℕ) / Fintype.card (BitStr I J)) +
        ∑' keys, PMF.uniformOfFintype (Fin n → (Bf).KeyCoins) keys *
          ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
            ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω *
              (∑' a, ((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                (concreteEnc p) kr D
                bmc Ar dec adm
                    chkN (w1ConvAdv O MO βmin tol
                  kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                      (w1ForgeStmtProg_queries sp Pc O bmc)
                        (w * (2 * N))
                      (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                    (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                        Ar dec adm
                      chkN h
                      keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp ω).mapOut
                    Prod.fst).aux a *
                simProb (outEquiv kh e)
                  (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel Pc O MO βmin tol
                      (concreteEnc p) kr
                    D bmc PSh adm n Q)
                    (enc := w1Enc fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q)
                    (w1PrfOf Ar) keys Q
                      (((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                        (concreteEnc p)
                        kr D bmc Ar dec adm chkN (w1ConvAdv
                          O MO βmin tol kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                        (w1ForgeStmtProg_queries sp Pc O bmc) (w * (2 * N))
                        (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                      (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                          Ar dec
                        adm chkN
                        h keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp
                          ω).mapOut
                      Prod.fst).alg a))
                    ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst)) Q (Ar.verifier.kq))
                  (forgerWinsKF (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
                    (enc := w1Enc fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q)
                    (w1PrfOf Ar) keys Q
                      (((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                        (concreteEnc p)
                        kr D bmc Ar dec adm chkN (w1ConvAdv
                          O MO βmin tol kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                        (w1ForgeStmtProg_queries sp Pc O bmc) (w * (2 * N))
                        (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                      (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                          Ar dec
                        adm chkN
                        h keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp
                          ω).mapOut
                      Prod.fst).alg a)
                    ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst)) ext (fun _ w => w)
                    (w1Goal Pc O MO βmin tol (concreteEnc p) kr D bmc adm sp (fun i => (Bf).pk
                      (keys i))
                      ω)) +
                εse (t + w * (2 * N) + Q * 1 + Q * 1) Q +
                ENNReal.ofReal (εzk (t + w * (2 * N) + Q * 1 + Q * 1)
                    Q)))) := by
  have hV := Ar.verifiesBy_splitRingProofSystem sp dec
    (w1StmtProg sp (concretePrimitivesKeyGen p) O bmc) (2 * N)
    (w1StmtProg_queries sp (concretePrimitivesKeyGen p) O bmc) chkN
    (fun _ w => some w)
  have hB := insiderForgeProb_le_w1KFChain (prims := concretePrimitivesKeyGen p)
    (enc := concreteEnc p) (Mo := MO) (bmsg := bmc) (Ar := Ar) (dec := dec)
        (chk := chkN) (Q := Q)
    (fun _ hx => of_decide_eq_true hx) h hD hQm (signingLaws_concreteKeyGen p hp)
    (verifyLaws_concreteKeyGen hp) (concreteEnc_highBitsVec_keyGen hp)
    (fun s => keyGenFromSeed_s1_bounded hp s) (fun s => keyGenFromSeed_s2_bounded hp s) hV
    (w1ConvAdv O MO βmin tol kr D Ar dec adm A) hw hcov hzk p₀ hse
  convert hB using 1

omit [Inhabited Pf] [Nonempty Msg]
  [Nonempty (FIPSSignature p (concretePrimitivesKeyGen p))] in
/-- **The empty-ring step for the converted scheme** (`w1Concrete.insiderForgeProb_le_nonempty`):
the forgery probability of `A` is at most that of `w1ConvAdv A` plus the knowledge error of the
spBCS verifier at the knowledge bound `K`. -/
theorem w1ConvConcrete.insiderForgeProb_le_w1ConvAdv (h : W1OracleFacts O MO sp)
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
      Pf)
    {t : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t)
    {ext : X₀f → DB Xq (Out kh e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) ext β) :
    insiderForgeProb A Q ≤
      insiderForgeProb (w1ConvAdv O MO βmin tol kr D Ar dec adm A) Q +
        Ar.verifier.knowledgeError β
          (t + Q * ((Bc).qPub + (PSc).q) + 2 * N + Ar.verifier.kq) := by
  convert w1Concrete.insiderForgeProb_le_nonempty (bmsg := bmc) sp h.hO h.hM K c₀ A Q using 2

/-- **The converted scheme's forgery probability, through the empty-ring step and the backbone**
(`w1Concrete.insiderForgeProb_le_nonempty`, `insiderForgeProb_le_w1KFChain` at the check of a
nonempty ring). -/
theorem w1ConvConcrete.insiderForgeProb_le_backbone
    [DecidableRel (w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm
      n Q)]
    (hp : p.isApproved) (h : W1OracleFacts O MO sp)
    {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hQm : ∀ z ∈ Dq, z ∉ Set.range MO.pt)
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
      Pf)
    {t w : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t)
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
          Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D
            Ar dec
          adm A) pks).alg a).width ≤
        w)
    (hcov : Ar.CheckCovers) {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) Sim εzk)
    {ext : X₀f → DB Xq (Out kh e) → Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    (hext : ∀ x D, (extL x D : Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) = ext x D)
    (p₀ : Option Proof)
    {εse : ℕ → ℕ → ℝ≥0∞}
    (hse : Ar.SimExtractable (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) ext
      (Sim.abortOn w1IsDummy p₀) εse)
    {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) ext β) :
    insiderForgeProb A Q ≤
      Ar.verifier.knowledgeError β
          (t + Q * ((Bc).qPub + (PSc).q) + 2 * N + Ar.verifier.kq) +
      (ENNReal.ofReal (((Q * kr).choose 2 * (2 ^ 256 : ℝ)⁻¹ + 2 * t * √((Q * kr : ℕ) * (2 ^ 256 :
        ℝ)⁻¹)) +
      Q * (√((kr * T : ℝ) * (n * commitPointAt Pc) *
            (t + max (Sf).q (SideOracle.none Sf).q * Q)) +
        (kr * T : ℝ) * (n * commitPointAt Pc) *
            (t + max (Sf).q (SideOracle.none Sf).q * Q) / 2) +
      2 * √(t + w * ((2 * N + Ar.verifier.kq : ℕ) :
          ℝ) + Q : ℝ) *
        √((t + w * ((2 * N + Ar.verifier.kq : ℕ) :
            ℝ) + (1 + kr * T +
          max (Sf).q (SideOracle.none Sf).q) * Q : ℝ) *
          (Q * (2 * kr * T * (n * commitPointAt Pc)))) +
      Q * (((kr * T).choose 2 : ℝ) * (n * commitPointAt Pc))) +
      ((12 * ((t + Q * (w1KFq N reps kr T + 2 * N +
            max 0 (w1MainProver (adm := adm) sp Ar dec n Q
              chkN).q) + (N + Q) : ℕ) :
            ℝ≥0∞) ^ 2 *
          ((t + Q * (w1KFq N reps kr T + 2 * N +
            max 0 (w1MainProver (adm := adm) sp Ar dec n Q
              chkN).q) + (N + Q) - 1 : ℕ) :
            ℝ≥0∞) / Fintype.card (MLDSA.Bytes 64) +
          2 * (N + Q : ℕ) / Fintype.card (BitStr I J)) +
        ∑' keys, PMF.uniformOfFintype (Fin n → (Bf).KeyCoins) keys *
          ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
            ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω *
              (∑' a, ((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                (concreteEnc p) kr D
                bmc Ar dec adm
                    chkN (w1ConvAdv O MO βmin tol
                  kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                      (w1ForgeStmtProg_queries sp Pc O bmc)
                        (w * (2 * N))
                      (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                    (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                        Ar dec adm
                      chkN h
                      keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp ω).mapOut
                    Prod.fst).aux a *
                simProb (outEquiv kh e)
                  (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel Pc O MO βmin tol
                      (concreteEnc p) kr
                    D bmc PSh adm n Q)
                    (enc := w1Enc fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q)
                    (w1PrfOf Ar) keys Q
                      (((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                        (concreteEnc p)
                        kr D bmc Ar dec adm chkN (w1ConvAdv
                          O MO βmin tol kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                        (w1ForgeStmtProg_queries sp Pc O bmc) (w * (2 * N))
                        (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                      (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                          Ar dec
                        adm chkN
                        h keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp
                          ω).mapOut
                      Prod.fst).alg a))
                    ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst)) Q (Ar.verifier.kq))
                  (forgerWinsKF (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
                    (enc := w1Enc fun i => (Bf).pk (keys i)) (dummyS := w1DummyS PSh adm n Q)
                    (w1PrfOf Ar) keys Q
                      (((((QueryBoundedAdversary.thenProgOut (w1ChainAdv Pc O MO βmin tol
                        (concreteEnc p)
                        kr D bmc Ar dec adm chkN (w1ConvAdv
                          O MO βmin tol kr D Ar dec adm A) (fun i => (Bf).pk (keys i)))
                      (w1ForgeStmtProg sp Pc O bmc)
                          (2 * N)
                        (w1ForgeStmtProg_queries sp Pc O bmc) (w * (2 * N))
                        (w1WidthMul hw (fun i => (Bf).pk (keys i)))).absorbAssign (PMF.pure ())
                      (fun _ => w1SideRelay sp Pc O MO βmin tol (concreteEnc p) kr D bmc
                          Ar dec
                        adm chkN
                        h keys sc ω) 1 (fun _ => le_rfl) 1 (fun _ => le_rfl) Q).restrictAt sp
                          ω).mapOut
                      Prod.fst).alg a)
                    ((Sim.abortOn w1IsDummy p₀).comap (w1StmtX ∘ Prod.fst)) ext (fun _ w => w)
                    (w1Goal Pc O MO βmin tol (concreteEnc p) kr D bmc adm sp (fun i => (Bf).pk
                      (keys i))
                      ω)) +
                εse (t + w * (2 * N) + Q * 1 + Q * 1) Q +
                ENNReal.ofReal (εzk (t + w * (2 * N) + Q * 1 + Q * 1)
                    Q)))) := by
  exact (w1ConvConcrete.insiderForgeProb_le_w1ConvAdv h c₀ A K).trans
    ((add_le_add (insiderForgeProb_w1ConvAdv_le_backbone (Ar := Ar) (dec := dec) (Q := Q) hp h hD hQm c₀ A hw hcov hzk hext p₀ hse) le_rfl).trans_eq
      (add_comm _ _))

omit [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁] [Nonempty Msg]
  [Nonempty (FIPSSignature p (concretePrimitivesKeyGen p))]
  [Inhabited Pf]
  in
/-- **The width of the chain's adversary is the adversary's**: a schedule bound of `A` with width
`w` bounds the query width of `w1ChainAdv (w1ConvAdv A) pks` by `w`. -/
theorem w1ChainAdv_width_le {t : ℕ}
    {A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t} {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') (pks : Fin n → (Bf).PK) a :
    ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
        Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D Ar dec
        adm A) pks).alg a).width ≤ w :=
  hS.width_le _ a

/-- **A four-fold average bounded through its second average**: if for every outer value `x`, third
value `z` and fourth value `d` the average over `v` is at most `B`, so is the whole average (the
averages over `v`, `r` and `μ x` commute, `ENNReal.tsum_mul_tsum_comm`). -/
theorem _root_.GordieHowe.ENNReal.tsum4_le_of_second {α β γ : Type} {δ : α → Type} (u : PMF α)
    (v : PMF β) (r : PMF γ) (μ : (x : α) → PMF (δ x)) (X : (x : α) → β → γ → δ x → ℝ≥0∞)
    (B : ℝ≥0∞)
    (h : ∀ x z d, ∑' y, v y * X x y z d ≤ B) :
    ∑' x, u x * ∑' y, v y * ∑' z, r z * ∑' d, μ x d * X x y z d ≤ B := by
  calc _ = ∑' x, u x * ∑' z, r z * ∑' d, μ x d * ∑' y, v y * X x y z d := by
        refine tsum_congr fun x => congrArg _ ?_
        rw [ENNReal.tsum_mul_tsum_comm]
        exact tsum_congr fun z => congrArg _ (ENNReal.tsum_mul_tsum_comm _ _ _)
    _ ≤ ∑' x, u x * ∑' z, r z * ∑' d, μ x d * B := by
        gcongr with x z d
        exact h x z d
    _ = B := by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### The cases of the forger's win -/

set_option hygiene false
set_option quotPrecheck false

/-- **The chain's adversaries at the users' public keys**, followed by the program statement of
their forgery: the adversary of the chain at the key coins `keys` (`TPA keys`) is this family at
the public keys of `keys`, with the width bound `hw`. -/
local notation "UAdvC" => fun (pks : Fin n → (Bf).PK) => QueryBoundedAdversary.thenProgOut
  (w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D Ar dec adm A) pks)
  (w1ForgeStmtProg sp (concretePrimitivesKeyGen p) O bmc) (2 * N)
  (w1ForgeStmtProg_queries sp (concretePrimitivesKeyGen p) O bmc) (w * (2 * N))
  (w1WidthMul hw pks)

/-- The key-free relays in side-read mode at the public keys `pks`, the side coins `sc` and the
base component `ω`. -/
local notation "Gkf" => fun (pks : Fin n → (Bf).PK) (sc : Fin Q → KFCoins (p := p) (T := T) kr D Y₁)
  (ω : Xq → Y₁) => kfRelaySide sp Bf pks
    (w1KFFactors (T := T) (concretePrimitivesKeyGen p) O sp βmin tol (concreteEnc p) kr D bmc h.hO)
    (w1KFStmt (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc sp)
    (w1ToR (PS := PSh) (Q := Q)) (w1DummyR (PS := PSh) (Q := Q)) sc ω w1Idle

/-- The queries of the simulator of the main proofs. -/
local notation "PsimQ" => (PsimC : NARG.Simulator Xq (XOut kh e)
  (W1Stmt (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q ×
    (MURequest (SignOracle.none (Bf).core) n ⊕
      W1Rq (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q))
  (Option Proof) _).q

/-- The side reads of the key-free relay before each Kraus map. -/
local notation "qSkf" => (w1KFFactors (T := T) (concretePrimitivesKeyGen p) O sp βmin tol
  (concreteEnc p) kr D bmc h.hO).qOut +
    (w1KFStmt (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc sp).qSt

/-- **The MU-EUF-NMA^corr forger of case U at the chain** (`w1UForger` at `UAdvC`, the key-free
relays `Gkf`, the simulator of the main proofs and the extractor `extL`), with the numbers of a
schedule bound `hS`: at most `S` slots, `P' + 2N` post batches and width `w`. -/
local notation "UForgerC" => w1UForger (PS := PSh) (adm := adm) sp Ar UAdvC Gkf PsimC
  (Ar.verifier.kq) extL f₀
  (S := S) (P' := P' + 2 * N) (w := w) (qS := qSkf) (fun _ a => hS.slots_le _ a)
  (fun _ a => Nat.add_le_add_right (hS.post_le _ a) _) (fun _ a => hS.width_le _ a)
  (fun _ _ => ⟨rfl, rfl, rfl⟩)

/-- **Case U of the chain as MU-EUF-NMA^corr** (`w1UAvg_le` at the chain's adversaries at the public keys, the key-free relays
`Gkf`, whose relay at `ω` is the relay at zero with side `ω` by `relayOf_kfRelaySide`): the
average of case U at the canonical witness over the users' key coins, the side coins, the base
component and the auxiliary input is at most the success probability of `w1UForger` in
MU-EUF-NMA^corr with `kfAbsorbSideRequests` requests. -/
theorem w1CaseUAvgC_le (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P')
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D Ar dec adm A)
            pks).alg a).width ≤ w)
    {SC' : Type} [Fintype SC'] [DecidableEq SC']
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC') (p₀ : Option Proof)
    (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) :
    (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
      ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
        ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * CanRc ξ sc ω a (fun f _
          (w : RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))) =>
            w1CaseU (bmsg := bmc) O sp ω f w)) ≤
      muEufNmaProb UForgerC
        (kfAbsorbSideRequests S (P' + 2 * N) w PsimQ (Ar.verifier.kq + Q * PsimQ)) := by
  have key := w1UAvg_le (PS := PSh) (adm := adm) sp Ar h.hO UAdvC Gkf
    (fun pks sc ω => relayOf_kfRelaySide sp Bf pks _ _ _ _ sc ω w1Idle Q) PsimC (Ar.verifier.kq)
    extL f₀ (S := S) (P' := P' + 2 * N) (w := w) (qS := qSkf) (fun _ a => hS.slots_le _ a)
    (fun _ a => Nat.add_le_add_right (hS.post_le _ a) _) (fun _ a => hS.width_le _ a)
    (fun _ _ => ⟨rfl, rfl, rfl⟩)
  refine le_of_eq_of_le ?_ key
  refine tsum_congr fun ξ => congrArg _ (tsum_congr fun sc => congrArg _
    (tsum_congr fun ω => congrArg _ ?_))
  -- The two sides differ only in the names `w1ExtAdvF`, `w1AbsAdv` (abbreviations): unfolding them
  -- at reducible transparency compares the regular definitions below argument by argument.
  with_reducible rfl

/-- The guess event of case S at the canonical witness: a logged signing entry with the witness's
signature, asked by a signed request of the key-free relay. -/
local notation "GlS" ξ:max sc:max ω:max => fun (_ : (KeyRing (PubKey p (concretePrimitivesKeyGen p)) N ×
    Msg × (BucketVec p × Option Proof)) × X₀f) (rs : List (MURequest (SignOracle.none (Bf).core) n ⊕
      W1Rq (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q))
    (w : RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))) =>
  ∃ e' ∈ rs, (w1SignEntry e').isSome = true ∧ w1EntrySig e' = some w.sig ∧
    KFSignedAsk (PS := PSf) (adm := adm) sp Bf (fun j => (Bf).pk (ξ j))
      (w1KFFactors (T := T) Pc O sp βmin tol (concreteEnc p) kr D bmc h.hO)
      (w1StmtPω Pc O MO βmin tol (concreteEnc p) kr D bmc sp) (w1ToR (Q := Q)) sc ω e'

/-- **The guess event at the canonical witness is the slot guess of the run's outcome**
(`simProb_forgerCanonKF_eq`, `w1CanonSig_eq`, `cast_natOutcome`): the canonical witness satisfies
the guess event `GlS` only if the outcome's readout is the signature of a logged signing entry
asked by a signed request (`w1SlotGuess`). -/
theorem w1CanS_le_slotGuess (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {w : ℕ}
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D Ar dec adm A)
            pks).alg a).width ≤ w)
    {SC' : Type} [Fintype SC'] [DecidableEq SC']
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC') (p₀ : Option Proof)
    (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (ξ : Fin n → (Bf).KeyCoins) (sc : Fin Q → KFCoins (p := p) (T := T) kr D Y₁) (ω : Xq → Y₁)
    (a : (TPA ξ).Aux × Unit) :
    CanRc ξ sc ω a (GlS ξ sc ω) ≤
      ((simPMF (outEquiv kh e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := w1Rel (concretePrimitivesKeyGen p) O
          MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
          (enc := w1Enc (PS := PSh) (adm := adm) (Q := Q) fun i => (Bf).pk (ξ i))
          (dummyS := w1DummyS PSh adm n Q) (w1PrfOf Ar) ξ Q (AdvRc ξ sc ω a)) PsimC Q
          (Ar.verifier.kq))).map
        (cast (natOutcome_eq_w1Outcome
          (rel := w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
          (penc := w1Enc (PS := PSh) (adm := adm) (Q := Q) fun i => (Bf).pk (ξ i))
          (dummyS := w1DummyS PSh adm n Q) sp h.hO ξ ω w1Idle (w1PrfOf Ar) ((TPA ξ).alg a.1) PsimC
          (Ar.verifier.kq) sc))).toOuterMeasure
        {o | w1SlotGuess sp h.hO ξ ω ((TPA ξ).alg a.1) PsimC (Ar.verifier.kq) extL sc o} := by
  refine le_of_eq_of_le (simProb_forgerCanonKF_eq
    (rel := w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
    (enc := w1Enc (PS := PSh) (adm := adm) (Q := Q) fun i => (Bf).pk (ξ i))
    (dummyS := w1DummyS PSh adm n Q) Ar (w1PrfOf Ar) ξ Q (Ar.verifier.kq) (AdvRc ξ sc ω a) PsimC extL
    (fun _ w => w) (w1Ok (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc adm
      (fun j => (Bf).pk (ξ j))) (GlS ξ sc ω)) ?_
  refine (PMF.toOuterMeasure_map_apply _ _ _).trans_le
    ((MeasureTheory.measure_mono fun x hx => ?_).trans_eq (PMF.toOuterMeasure_map_apply _ _ _).symm)
  obtain ⟨wt, hwt, e', he', hs, hsig, hask⟩ := hx
  -- The readout through `w1CanonSig_eq` at every argument, so that it meets `hwt` (read from the
  -- restricted algorithm) syntactically and no instance is searched with unknown arguments.
  have hc := w1CanonSig_eq (prims := concretePrimitivesKeyGen p) (O := O) (Mo := MO) (βmin := βmin)
    (tol := tol) (enc := concreteEnc p) (k := kr) (D := D) (bmsg := bmc) (Ar := Ar) (dec := dec) (adm := adm) (n := n) (Q := Q) (chk := chkN) (T := T)
    (rel := w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
    (penc := w1Enc (PS := PSh) (adm := adm) (Q := Q) fun i => (Bf).pk (ξ i))
    (dummyS := w1DummyS PSh adm n Q) sp h.hO ((TPA ξ).alg a.1) PsimC (Ar.verifier.kq) extL ξ ω
    w1Idle sc (w1PrfOf Ar) x
  exact ⟨wt.sig, hc.trans (congrArg (Option.map fun (w : RingSignature.RingWitOf (FIPSSignature p
    (concretePrimitivesKeyGen p))) => w.sig) hwt), e', he', hs, hsig, hask⟩

/-- **The guess of case S at the chain** (`w1GuessAvg_le` through `w1CanS_le_slotGuess`, the
averages over the side coins innermost, `ENNReal.tsum4_le_of_second`): the average of the guess
event at the canonical witness is at most `Q · kr · T · |BucketVec| / |MaskBox|`. -/
theorem w1GuessAvgC_le (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {w : ℕ}
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D Ar dec adm A)
            pks).alg a).width ≤ w)
    {SC' : Type} [Fintype SC'] [DecidableEq SC']
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC') (p₀ : Option Proof)
    (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) :
    (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
      ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
        ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * CanRc ξ sc ω a (GlS ξ sc ω)) ≤
      Q * (kr * T * Fintype.card (BucketVec p) / Fintype.card (MaskBox p)) := by
  refine ENNReal.tsum4_le_of_second (PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32))
    (PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁))
    (PMF.uniformOfFintype (Xq → Y₁)) (fun (ξ : Fin n → (Bf).KeyCoins) => auxC ξ)
    (fun (ξ : Fin n → (Bf).KeyCoins) (sc : Fin Q → KFCoins (p := p) (T := T) kr D Y₁)
      (ω : Xq → Y₁) (a : (TPA ξ).Aux × Unit) => CanRc ξ sc ω a (GlS ξ sc ω)) _ fun ξ ω a => ?_
  refine (ENNReal.tsum_le_tsum fun sc =>
    mul_le_mul' le_rfl (w1CanS_le_slotGuess h A hw Sim p₀ extL ξ sc ω a)).trans ?_
  exact w1GuessAvg_le Ar (chk := chkN) sp h.hO h.hdisj ξ ω (.publicKey 0) (w1PrfOf Ar)
    ((TPA ξ).alg a.1) ((TPA ξ).tracePreserving a.1)
    (Sim.abortOn w1IsDummy p₀)
    (Ar.verifier.kq) extL


/-- **The union bound over the cases of the forger's win**, for an adversary `A` with a schedule
bound `hS`, at the simulator `Sim`, the response `p₀`, the database extractor `ext` with its list
form `extL` (`hext`), and the default forgery `f₀` of the readout. It is the sum of one
term per case:
* collision: two queries collide on a message representative (`runLawIn_le_add_collision`);
* case U: the extracted signature is a fresh base signature, bounded by the success probability
  of the MU-EUF-NMA^corr forger `w1UForger` with `kfAbsorbSideRequests` requests
  (`w1CaseUAvgC_le`);
* case S≠: the extracted signature is a second signature at an honest commitment, bounded by the
  key-generation-form Module-SIS term `Lattice.keyGenMsisMultiWinProb` of the second run
  (`tsum_simProb_w1Goal_le`);
* case S=: the extracted signature repeats an honest signature, bounded by the guess term
  `Q · kr · T · |BucketVec| / |MaskBox|` (`w1GuessAvgC_le`).
`w1ArgH3CaseError_eq` states the sum. -/
noncomputable def w1ArgH3CaseError (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {SC' : Type} [Fintype SC'] [DecidableEq SC']
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC')
    (p₀ : Option Proof) (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) :
    ℝ≥0∞ :=
  have hw := w1ChainAdv_width_le hS
  (12 * ((t + Q * (w1KFq N reps kr T + 2 * N +
      max 0 (w1MainProver (adm := adm) sp Ar dec n Q
        chkN).q) + (N + Q) : ℕ) :
      ℝ≥0∞) ^ 2 *
    ((t + Q * (w1KFq N reps kr T + 2 * N +
      max 0 (w1MainProver (adm := adm) sp Ar dec n Q
        chkN).q) + (N + Q) - 1 : ℕ) :
      ℝ≥0∞) / Fintype.card (MLDSA.Bytes 64) +
    2 * (N + Q : ℕ) / Fintype.card (BitStr I J)) +
  ((muEufNmaProb UForgerC
        (kfAbsorbSideRequests S (P' + 2 * N) w PsimQ (Ar.verifier.kq + Q * PsimQ)) +
      Q * (kr * T * Fintype.card (BucketVec p) / Fintype.card (MaskBox p))) +
    Lattice.keyGenMsisMultiWinProb p Pc (Lattice.msisStrictBoundZ p) (Lattice.msisBoundU p) n
      (fun ξ => ((PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁)).bind fun sc =>
        (PMF.uniformOfFintype (Xq → Y₁)).bind fun ω =>
          (w1SecondRunLaw (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
            (dummyS := w1DummyS PSh adm n Q) Ar (Ar.verifier.kq) pencC (w1PrfOf Ar)
            (fun ξ _ _ => auxC ξ)
            (fun ξ sc ω a => AdvRc ξ sc ω a) PsimC extL
            (fun ξ => w1Ok Pc O MO βmin tol (concreteEnc p) kr D bmc adm
              (fun j => (Bf).pk (ξ j))) ξ sc ω).map fun o => (o.1, sc, ω, o.2.1, o.2.2)).map
        (w1MsisReadout sp h.hO ξ)))

/-- The terms of `w1ArgH3CaseError`: collision + ((case U + case S=) + case S≠). -/
@[simp] theorem w1ArgH3CaseError_eq (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {SC' : Type} [Fintype SC'] [DecidableEq SC']
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC')
    (p₀ : Option Proof) (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) :
    w1ArgH3CaseError (Ar := Ar) (dec := dec) (Q := Q) h A hS Sim p₀ extL f₀ =
    have hw := w1ChainAdv_width_le hS
    (12 * ((t + Q * (w1KFq N reps kr T + 2 * N +
        max 0 (w1MainProver (adm := adm) sp Ar dec n Q
          chkN).q) + (N + Q) : ℕ) :
        ℝ≥0∞) ^ 2 *
      ((t + Q * (w1KFq N reps kr T + 2 * N +
        max 0 (w1MainProver (adm := adm) sp Ar dec n Q
          chkN).q) + (N + Q) - 1 : ℕ) :
        ℝ≥0∞) / Fintype.card (MLDSA.Bytes 64) +
      2 * (N + Q : ℕ) / Fintype.card (BitStr I J)) +
    ((muEufNmaProb UForgerC
          (kfAbsorbSideRequests S (P' + 2 * N) w PsimQ (Ar.verifier.kq + Q * PsimQ)) +
        Q * (kr * T * Fintype.card (BucketVec p) / Fintype.card (MaskBox p))) +
      Lattice.keyGenMsisMultiWinProb p Pc (Lattice.msisStrictBoundZ p) (Lattice.msisBoundU p) n
        (fun ξ => ((PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁)).bind fun sc =>
          (PMF.uniformOfFintype (Xq → Y₁)).bind fun ω =>
            (w1SecondRunLaw (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
              (dummyS := w1DummyS PSh adm n Q) Ar (Ar.verifier.kq) pencC (w1PrfOf Ar)
              (fun ξ _ _ => auxC ξ)
              (fun ξ sc ω a => AdvRc ξ sc ω a) PsimC extL
              (fun ξ => w1Ok Pc O MO βmin tol (concreteEnc p) kr D bmc adm
                (fun j => (Bf).pk (ξ j))) ξ sc ω).map fun o => (o.1, sc, ω, o.2.1, o.2.2)).map
          (w1MsisReadout sp h.hO ξ))) :=
  rfl

/-- **`w1ArgH3CaseError` with the case-U term `u`** in place of the success probability of the
MU-EUF-NMA^corr forger `w1UForger` (`w1ArgH3CaseError_eq_with`), so that a bound on that game can
replace it (`Applications/Ring/Instance/MLDSAW1NamedAssumptions.lean`). It sits here because the
terms are written with this file's local notations. -/
noncomputable def w1ArgH3CaseErrorWith (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {SC' : Type} [Fintype SC'] [DecidableEq SC']
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC')
    (p₀ : Option Proof) (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (_f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p))
    (u : ℝ≥0∞) : ℝ≥0∞ :=
  have hw := w1ChainAdv_width_le hS
  (12 * ((t + Q * (w1KFq N reps kr T + 2 * N +
      max 0 (w1MainProver (adm := adm) sp Ar dec n Q
        chkN).q) + (N + Q) : ℕ) :
      ℝ≥0∞) ^ 2 *
    ((t + Q * (w1KFq N reps kr T + 2 * N +
      max 0 (w1MainProver (adm := adm) sp Ar dec n Q
        chkN).q) + (N + Q) - 1 : ℕ) :
      ℝ≥0∞) / Fintype.card (MLDSA.Bytes 64) +
    2 * (N + Q : ℕ) / Fintype.card (BitStr I J)) +
  ((u +
      Q * (kr * T * Fintype.card (BucketVec p) / Fintype.card (MaskBox p))) +
    Lattice.keyGenMsisMultiWinProb p Pc (Lattice.msisStrictBoundZ p) (Lattice.msisBoundU p) n
      (fun ξ => ((PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁)).bind fun sc =>
        (PMF.uniformOfFintype (Xq → Y₁)).bind fun ω =>
          (w1SecondRunLaw (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
            (dummyS := w1DummyS PSh adm n Q) Ar (Ar.verifier.kq) pencC (w1PrfOf Ar)
            (fun ξ _ _ => auxC ξ)
            (fun ξ sc ω a => AdvRc ξ sc ω a) PsimC extL
            (fun ξ => w1Ok Pc O MO βmin tol (concreteEnc p) kr D bmc adm
              (fun j => (Bf).pk (ξ j))) ξ sc ω).map fun o => (o.1, sc, ω, o.2.1, o.2.2)).map
        (w1MsisReadout sp h.hO ξ)))

/-- **The case-U forger of `w1ArgH3CaseError`**: the MU-EUF-NMA^corr forger `w1UForger` against the
signer with fresh masks.

Running time: that of `w1UForger` (its paragraph) at the case-U adversary, relays, simulator and
extractor of `w1ArgH3CaseError`. Its query bound is the result type of `w1UForger`'s. The local
computation is argued here, not proved in Lean. -/
noncomputable def w1ArgH3UForger (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {SC' : Type} [Fintype SC'] [DecidableEq SC']
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC')
    (p₀ : Option Proof) (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) :=
  have hw := w1ChainAdv_width_le hS
  UForgerC

/-- **The requests of the case-U game of `w1ArgH3CaseError`.** -/
def w1ArgH3URequests (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {SC' : Type}
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC')
    (p₀ : Option Proof) (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) : ℕ :=
  kfAbsorbSideRequests S (P' + 2 * N) w PsimQ (Ar.verifier.kq + Q * PsimQ)

/-- **`w1ArgH3CaseError` at its case-U term** (`w1ArgH3CaseErrorWith`). -/
theorem w1ArgH3CaseError_eq_with (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {SC' : Type} [Fintype SC'] [DecidableEq SC']
    (Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC')
    (p₀ : Option Proof) (extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) :
    w1ArgH3CaseError (Ar := Ar) (dec := dec) (Q := Q) h A hS Sim p₀ extL f₀ =
      w1ArgH3CaseErrorWith (Ar := Ar) (dec := dec) (Q := Q) h A hS Sim p₀ extL f₀
        (muEufNmaProb (w1ArgH3UForger (Ar := Ar) (dec := dec) (Q := Q) h A hS Sim p₀ extL f₀)
          (w1ArgH3URequests (Ar := Ar) (dec := dec) (Q := Q) h A hS Sim p₀ extL f₀)) :=
  rfl

set_option quotPrecheck true
set_option hygiene true

/-- **The bound by case at the fresh program statements** (BKM06 Definition 7, at the concrete
primitives): for an adversary `A` against the converted
scheme `w1ConvConcrete` with the proof system `w1ArgPS` of an spBCS argument `Sc`, the forgery
probability is at most the spBCS knowledge error of the empty ring
(`w1Concrete.insiderForgeProb_le_nonempty`), plus the hops to the key-free relay challenger
(`insiderForgeProb_le_w1C2`), plus the collision of message representatives
(`runLawIn_le_add_collision`), plus the averages of case U and of the guess, the Module-SIS term
and `trCollAt` (`tsum_simProb_w1Goal_le`), plus the simulation-extraction and zero-knowledge
errors. -/
private theorem w1ConvConcrete.insiderForgeProb_le_cases_aux
    [DecidableRel (w1Rel (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc PSh adm
      n Q)]
    (hp : p.isApproved) (hk : 0 < kh) (h : W1OracleFacts O MO sp)
    {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hQm : ∀ z ∈ Dq, z ∉ Set.range MO.pt)
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)
      Pf)
    {t w : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t)
    (hw : ∀ (pks : Fin n → (Bf).PK) a,
      ((w1ChainAdv (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
          Ar dec adm chkN (w1ConvAdv O MO βmin tol kr D
            Ar dec
          adm A) pks).alg a).width ≤
        w)
    (hcov : Ar.CheckCovers) {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) Sim εzk)
    {ext : X₀f → DB Xq (Out kh e) → Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {extL : X₀f → DB Xq (Out kh e) → List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    (hext : ∀ x D, (extL x D : Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) = ext x D)
    (p₀ : Option Proof)
    {εse : ℕ → ℕ → ℝ≥0∞}
    (hse : Ar.SimExtractable (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) ext
      (Sim.abortOn w1IsDummy p₀) εse)
    {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) ext β) :
    insiderForgeProb A Q ≤
      Ar.verifier.knowledgeError β
          (t + Q * ((Bc).qPub + (PSc).q) + 2 * N + Ar.verifier.kq) +
      (ENNReal.ofReal (((Q * kr).choose 2 * (2 ^ 256 : ℝ)⁻¹ + 2 * t * √((Q * kr : ℕ) * (2 ^ 256 :
        ℝ)⁻¹)) +
      Q * (√((kr * T : ℝ) * (n * commitPointAt Pc) *
            (t + max (Sf).q (SideOracle.none Sf).q * Q)) +
        (kr * T : ℝ) * (n * commitPointAt Pc) *
            (t + max (Sf).q (SideOracle.none Sf).q * Q) / 2) +
      2 * √(t + w * ((2 * N + Ar.verifier.kq : ℕ) :
          ℝ) + Q : ℝ) *
        √((t + w * ((2 * N + Ar.verifier.kq : ℕ) :
            ℝ) + (1 + kr * T +
          max (Sf).q (SideOracle.none Sf).q) * Q : ℝ) *
          (Q * (2 * kr * T * (n * commitPointAt Pc)))) +
      Q * (((kr * T).choose 2 : ℝ) * (n * commitPointAt Pc))) +
      ((12 * ((t + Q * (w1KFq N reps kr T + 2 * N +
            max 0 (w1MainProver (adm := adm) sp Ar dec n Q
              chkN).q) + (N + Q) : ℕ) :
            ℝ≥0∞) ^ 2 *
          ((t + Q * (w1KFq N reps kr T + 2 * N +
            max 0 (w1MainProver (adm := adm) sp Ar dec n Q
              chkN).q) + (N + Q) - 1 : ℕ) :
            ℝ≥0∞) / Fintype.card (MLDSA.Bytes 64) +
          2 * (N + Q : ℕ) / Fintype.card (BitStr I J)) +
(    (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
        ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
          ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * CanRc ξ sc ω a (fun f _ w
            => w1CaseU (bmsg := bmc) O sp ω f w)) +
      (∑' ξ, PMF.uniformOfFintype (Fin n → _root_.MLDSA.Bytes 32) ξ *
        ∑' sc, PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁) sc *
          ∑' ω, PMF.uniformOfFintype (Xq → Y₁) ω * ∑' a, (auxC ξ) a * CanRc ξ sc ω a (fun _ rs w
            => ∃ e' ∈ rs, (w1SignEntry e').isSome = true ∧
          w1EntrySig e' = some w.sig ∧
          KFSignedAsk (PS := PSf) (adm := adm) sp Bf (fun j => (Bf).pk (ξ j))
            (w1KFFactors (T := T) Pc O sp βmin tol (concreteEnc p) kr D bmc h.hO)
            (w1StmtPω Pc O MO βmin tol (concreteEnc p) kr D bmc sp) (w1ToR (Q := Q)) sc ω e')) +
      Lattice.keyGenMsisMultiWinProb p Pc (Lattice.msisStrictBoundZ p) (Lattice.msisBoundU p) n
        (fun ξ => ((PMF.uniformOfFintype (Fin Q → KFCoins (p := p) (T := T) kr D Y₁)).bind fun sc =>
          (PMF.uniformOfFintype (Xq → Y₁)).bind fun ω =>
            (w1SecondRunLaw (rel := w1Rel Pc O MO βmin tol (concreteEnc p) kr D bmc PSh adm n Q)
              (dummyS := w1DummyS PSh adm n Q) Ar (Ar.verifier.kq) pencC
                  (w1PrfOf Ar)
              (fun ξ _ _ => auxC ξ)
              (fun ξ sc ω a => AdvRc ξ sc ω a) PsimC extL
              (fun ξ => w1Ok Pc O MO βmin tol (concreteEnc p) kr D bmc adm
                (fun j => (Bf).pk (ξ j))) ξ sc ω).map fun o => (o.1, sc, ω, o.2.1, o.2.2)).map
          (w1MsisReadout sp h.hO ξ)) +
      trCollAt Pc n +
      εse (t + w * (2 * N) + Q * 1 + Q * 1) Q +
      ENNReal.ofReal (εzk (t + w * (2 * N) + Q * 1 + Q * 1) Q)))) := by
  exact (w1ConvConcrete.insiderForgeProb_le_backbone (Ar := Ar) (dec := dec) (Q := Q) hp h hD hQm c₀ A hw hcov hzk hext p₀ hse K).trans
    (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
      (w1KFChainAvg_le_cases (Ar := Ar) (dec := dec) (Q := Q) hp hk h hD hQm
        c₀ A hw hcov hzk hext p₀))))


/-! ### The bound at the hedged program statements -/

/-- **The hops to the key-free relay challenger** (`insiderForgeProb_le_w1C2`), for an adversary
with `t` queries and query width `w`. -/
noncomputable def w1ArgH3HopError (t w : ℕ) : ℝ :=
  (((Q * kr).choose 2 * (2 ^ 256 : ℝ)⁻¹ + 2 * t * √((Q * kr : ℕ) * (2 ^ 256 :
      ℝ)⁻¹)) +
    Q * (√((kr * T : ℝ) * (n * commitPointAt Pc) *
          (t + max (Sf).q (SideOracle.none Sf).q * Q)) +
      (kr * T : ℝ) * (n * commitPointAt Pc) *
          (t + max (Sf).q (SideOracle.none Sf).q * Q) / 2) +
    2 * √(t + w * ((2 * N + Ar.verifier.kq : ℕ) :
        ℝ) + Q : ℝ) *
      √((t + w * ((2 * N + Ar.verifier.kq : ℕ) : ℝ)
          + (1 + kr * T +
        max (Sf).q (SideOracle.none Sf).q) * Q : ℝ) *
        (Q * (2 * kr * T * (n * commitPointAt Pc)))) +
    Q * (((kr * T).choose 2 : ℝ) * (n * commitPointAt Pc)))


/-- The chain's query count with the two `Q`s collected. -/
theorem w1ChainQ_eq (t w N Q : ℕ) : t + w * (2 * N) + Q * 1 + Q * 1 = t + w * (2 * N) + 2 * Q := by
  ring

/-- Regrouping the terms of the bound. -/
theorem _root_.GordieHowe.ENNReal.add_regroup7 (k h g x c s z : ℝ≥0∞) :
    k + (h + (g + (x + c + s + z))) = k + (h + (g + x + c + s + z)) := by
  simp only [add_assoc]

/-- **The unforgeability bound of the converted ML-DSA ring signature publishing `w₁`, by case, over
a non-interactive argument** (BKM06 Definition 7, at the concrete primitives): for an approved
parameter set (`hp`), the oracle facts `h`, an argument `Ar` whose queries lie in a set `D` of
points (`hD`) off the mask points (`hQm`), an adversary `A` against the converted scheme
`w1ConvConcrete` with the proof system `w1ArgPS` of `Ar`, with the schedule bound `S`, `w`, `P'`
(`hS`), the fallback claim `c₀` and forgery `f₀` and a response `p₀`, and the properties of `Ar`:
its verifier covers its claim check (`hcov`), it is everlasting zero knowledge for `w1ExpRel` with
the simulator `Sim` at `εzk` (`hzk`), simulation-sound extractable for `w1ExpRel` with the database
extractor `ext` (its list form `extL`, `hext`) at `Sim` aborting on dummy statements, at `εse`
(`hse`), and its verifier has the knowledge bound `K` at the database bound `β`. Then the forgery
probability is at most the verifier's knowledge error of the empty ring at
`t + Q · (qPub + q) + 2N + kq` queries (`w1Concrete.insiderForgeProb_le_nonempty`), plus the hops
to the key-free relay challenger (`w1ArgH3HopError`), plus the cases of the forger's win at their
explicit terms (`w1ArgH3CaseError`), plus `trCollAt`, plus `εse` and `εzk` at the chain's
`t + w · 2N + 2Q` queries. -/
theorem w1ConvConcrete.insiderForgeProb_le_of
    (hp : p.isApproved) (hk : 0 < kh) (h : W1OracleFacts O MO sp)
    {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq) (hQm : ∀ z ∈ Dq, z ∉ Set.range MO.pt)
    (c₀ : Claim X₀f Pf)
    {t : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSc adm) n
      (OracleView.queriesOnly Xq (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P')
    (hcov : Ar.CheckCovers) {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {Sim : NARG.Simulator Xq (XOut kh e) X₀f (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins)
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) Sim εzk)
    {ext : X₀f → DB Xq (Out kh e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {extL : X₀f → DB Xq (Out kh e) →
      List (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    (hext : ∀ x D, (extL x D :
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))) = ext x D)
    (p₀ : Option Proof) {εse : ℕ → ℕ → ℝ≥0∞}
    (hse : Ar.SimExtractable (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) ext
      (Sim.abortOn w1IsDummy p₀) εse)
    {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) ext β)
    (f₀ : (Bc).MUForgery) :
    insiderForgeProb A Q ≤
      Ar.verifier.knowledgeError β (t + Q * ((Bc).qPub + (PSc).q) + 2 * N + Ar.verifier.kq) +
      (ENNReal.ofReal (w1ArgH3HopError (O := O) (MO := MO) (βmin := βmin) (tol := tol) (kr := kr)
          (D := D) (sp := sp) (Ar := Ar) (dec := dec) (adm := adm) (n := n) (Q := Q) t w) +
        (w1ArgH3CaseError (Ar := Ar) (dec := dec) (Q := Q) h A hS Sim p₀ extL f₀ +
          trCollAt (concretePrimitivesKeyGen p) n +
          εse (t + w * (2 * N) + 2 * Q) Q +
          ENNReal.ofReal (εzk (t + w * (2 * N) + 2 * Q) Q))) := by
  classical
  have hc := w1ConvConcrete.insiderForgeProb_le_cases_aux (Ar := Ar) (dec := dec) (Q := Q) hp hk h
    hD hQm c₀ A (w1ChainAdv_width_le hS) hcov hzk hext p₀ hse K
  have hU := w1CaseUAvgC_le (Ar := Ar) (dec := dec) (Q := Q) h A hS (w1ChainAdv_width_le hS) Sim
    p₀ extL f₀
  have hG := w1GuessAvgC_le (Ar := Ar) (dec := dec) (Q := Q) h A (w1ChainAdv_width_le hS) Sim p₀
    extL
  refine hc.trans (le_trans (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hU hG) le_rfl) le_rfl) le_rfl)
      le_rfl)))) (le_of_eq ?_))
  rw [ENNReal.add_regroup7]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) ?_ (by rw [w1ChainQ_eq])) (by rw [w1ChainQ_eq])))
  rw [w1ArgH3CaseError_eq]

end Argument

end GordieHowe.Ring.MLDSAW1
