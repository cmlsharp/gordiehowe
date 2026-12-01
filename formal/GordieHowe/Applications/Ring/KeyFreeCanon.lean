-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.KeyFreeForger
public import GordieHowe.Model.QROM.SimPMF

@[expose] public section

/-!
# The canonical extracted witness of a key-free forgery

A readout of the key-free forger (`kfForger`, `GordieHowe/Applications/Ring/KeyFreeForger.lean`)
sees the extraction run's registers and the measured database, but not the users' key coins or the
base component. When the forger's win (`forgerWinsKF`) is split by a condition the readout cannot
test, the split is made on one witness fixed in advance: the first witness the list extractor
(a list extractor `extL` whose witnesses are those of the database extractor `ext`) returns that
satisfies a test `ok`.

- `kfCanon`, `kfCanon_eq_some_iff`, `kfCanon_spec`, `kfCanon_ok`, `exists_kfCanon_eq_some`: the canonical
  witness and its characterization.
- `forgerCanonKF`, `forgerWinsKF_canon`, `simProb_forgerWinsKF_le_canon`: the canonical witness
  satisfies a goal in the extraction run; a win at a goal splits into two goals at the canonical
  witness.
- `kfCanonOut`, `simProb_forgerCanonKF_eq`: the canonical witness, the output and the first `Q`
  logged requests of an extraction run; the probability of a goal at the canonical witness is that
  of an event of their distribution.
- `forgerCanonKF_kfIns_iff`: in the forger's bridge (`kfIns`) the condition reads the output and
  logs of the extraction run's registers (`extForgery`, `extLogs`);
  `forgerCanonKF_kfIns_dropTabCW_iff`: it is invariant under dropping and reinserting the table.
-/

namespace GordieHowe

open Quantum Signature QROM RingSignature RingSignature.OracleSplit
open scoped ENNReal

namespace RingSignature.KeyFree

open RingSignature.Insider
open NARG (Claim)

section Canon

variable {m k e N n : ℕ} {Xb Yb : Type} [DecidableEq Xb] [DecidableEq Yb]
  {T : Signature.SchemeTypes} {RMsg : Type} [Fintype T.PK] [DecidableEq T.PK]
  [Fintype T.BSig] [DecidableEq T.BSig]
  [Fintype T.KeyCoins] [DecidableEq T.KeyCoins]
  {B : BaseSigner Xb Yb N T RMsg}
  {Qy X₀ Inp Proof Pf Coins : Type} [DecidableEq X₀] [Fintype Proof] [DecidableEq Proof]
  {Stmt Wit R Frg : Type} [Fintype Stmt] [DecidableEq Stmt] [Inhabited Stmt]
  [Fintype R] [DecidableEq R] [Inhabited R]
  {rel : Stmt → Wit → Prop} [DecidableRel rel]
  {enc : MURequest (SignOracle.none B.core) n ⊕ R → ProofQuery Stmt Wit} {dummyS : Stmt}
  [Inhabited Pf]

local notation "Xq" => Bits m

local notation "MUR" => MURequest (SignOracle.none B.core) n

/-- **The canonical extracted witness** for the explicit statement `x₀` and the database `D`: the
first witness, read through `wit`, of the list extractor `extL` that satisfies `ok`; none if
there is none. It is computed by `List.find?` over that list, with `ok` decided by its `DecidablePred` instance. It is sealed
(`@[irreducible]`): its interface is `kfCanon_eq_some_iff`, `kfCanon_spec` and
`exists_kfCanon_eq_some`. -/
@[irreducible] def kfCanon {WitK W : Type} (extL : X₀ → DB Xq (Out k e) → List WitK)
    (wit : X₀ → WitK → W) (ok : W → Prop) [DecidablePred ok]
    (x₀ : X₀) (D : DB Xq (Out k e)) : Option W :=
  ((extL x₀ D).map (wit x₀)).find? fun w => decide (ok w)

omit [Inhabited Pf] in
/-- **The canonical witness is the first one satisfying `ok`**: it satisfies `ok`, and it follows
exactly the witnesses of the list extractor that fail `ok`. -/
theorem kfCanon_eq_some_iff {WitK W : Type} (extL : X₀ → DB Xq (Out k e) → List WitK)
    (wit : X₀ → WitK → W) (ok : W → Prop) [DecidablePred ok]
    (x₀ : X₀) (D : DB Xq (Out k e)) (w : W) :
    kfCanon extL wit ok x₀ D = some w ↔ ok w ∧
      ∃ as bs, (extL x₀ D).map (wit x₀) = as ++ w :: bs ∧
        ∀ a ∈ as, ¬ ok a := by
  rw [kfCanon, List.find?_eq_some_iff_append]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]

omit [Inhabited Pf] in
/-- **The canonical witness is an extracted witness satisfying `ok`.** -/
theorem kfCanon_spec {WitK W : Type} (extL : X₀ → DB Xq (Out k e) → List WitK)
    {ext : X₀ → DB Xq (Out k e) → Multiset WitK} (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (wit : X₀ → WitK → W) (ok : W → Prop) [DecidablePred ok]
    (x₀ : X₀) (D : DB Xq (Out k e)) {w : W}
    (h : kfCanon extL wit ok x₀ D = some w) :
    (∃ w' ∈ ext x₀ D, wit x₀ w' = w) ∧ ok w := by
  obtain ⟨hok, as, bs, hl, -⟩ := (kfCanon_eq_some_iff extL wit ok x₀ D w).1 h
  refine ⟨?_, hok⟩
  have hm : w ∈ (extL x₀ D).map (wit x₀) := by simp [hl]
  obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hm
  refine ⟨w', ?_, rfl⟩
  rw [← hext]
  exact Multiset.mem_coe.2 hw'

omit [Inhabited Pf] in
/-- **The canonical witness satisfies `ok`.** -/
theorem kfCanon_ok {WitK W : Type} (extL : X₀ → DB Xq (Out k e) → List WitK)
    (wit : X₀ → WitK → W) (ok : W → Prop) [DecidablePred ok]
    (x₀ : X₀) (D : DB Xq (Out k e)) {w : W}
    (h : kfCanon extL wit ok x₀ D = some w) : ok w :=
  ((kfCanon_eq_some_iff extL wit ok x₀ D w).1 h).1

omit [Inhabited Pf] in
/-- **There is a canonical witness** when some extracted witness satisfies `ok`. -/
theorem exists_kfCanon_eq_some {WitK W : Type} (extL : X₀ → DB Xq (Out k e) → List WitK)
    {ext : X₀ → DB Xq (Out k e) → Multiset WitK} (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (wit : X₀ → WitK → W) (ok : W → Prop) [DecidablePred ok]
    (x₀ : X₀) (D : DB Xq (Out k e))
    (h : ∃ w ∈ ext x₀ D, ok (wit x₀ w)) :
    ∃ w, kfCanon extL wit ok x₀ D = some w := by
  obtain ⟨w, hw, hok⟩ := h
  rw [← hext] at hw
  rw [← Option.isSome_iff_exists, kfCanon, List.find?_isSome]
  exact ⟨wit x₀ w, List.mem_map_of_mem (Multiset.mem_coe.1 hw), decide_eq_true hok⟩

/-- **The canonical witness satisfies a goal** in one extraction run of the simulation-extraction
step, on the registers `c` and the database `D`: the canonical witness (`kfCanon`) for the
adversary's explicit statement `x₀`, at the test `ok` at the output and the first `Q` logged
requests, exists and satisfies `G` there. -/
def forgerCanonKF {SC' WitK W : Type} [Fintype SC'] [DecidableEq SC']
    (prf : Frg → Option Pf) (keys : Fin n → B.KeyCoins) (Q : ℕ)
    {shA : AlgShape Xq (XOut k e) (MUR ⊕ R) (MUResponse B.core ⊕ Option Proof)} (A : AdaptiveIAlg shA (Frg × X₀))
    (Psim : NARG.Simulator Xq (XOut k e) (Stmt × (MUR ⊕ R)) (Option Proof) SC')
    (extL : X₀ → DB Xq (Out k e) → List WitK) (wit : X₀ → WitK → W)
    (ok G : Frg × X₀ → List (MUR ⊕ R) → W → Prop) [∀ f rs, DecidablePred (ok f rs)]
    (c : NARG.QROM.Reg (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A) Psim Q)
    (D : DB Xq (Out k e)) : Prop :=
  ∃ w, kfCanon extL wit
      (ok (A.out (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
        keys Q A).toTPKindAlg Psim Q c).1.1.work)
        ((Quantum.requests (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc)
          (dummyS := dummyS) prf keys Q A).toTPKindAlg Psim Q c).1.1.logs).take Q))
      (A.out (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
        keys Q A).toTPKindAlg Psim Q c).1.1.work).2 D = some w ∧
    G (A.out (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
        keys Q A).toTPKindAlg Psim Q c).1.1.work)
      ((Quantum.requests (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc)
        (dummyS := dummyS) prf keys Q A).toTPKindAlg Psim Q c).1.1.logs).take Q) w

/-- **A win at a goal splits at the canonical witness**: when every witness of the goal `Goal`
passes the test `ok` (`hok`), and the goal at one witness gives `G₁` or `G₂` at every witness
passing `ok` (`hsplit`), a win at `Goal` is a win of the canonical witness at `G₁` or at `G₂`. -/
theorem forgerWinsKF_canon {SC' WitK W : Type} [Fintype SC'] [DecidableEq SC']
    (prf : Frg → Option Pf) (keys : Fin n → B.KeyCoins) (Q : ℕ)
    {shA : AlgShape Xq (XOut k e) (MUR ⊕ R) (MUResponse B.core ⊕ Option Proof)} (A : AdaptiveIAlg shA (Frg × X₀))
    (Psim : NARG.Simulator Xq (XOut k e) (Stmt × (MUR ⊕ R)) (Option Proof) SC')
    (extL : X₀ → DB Xq (Out k e) → List WitK)
    {ext : X₀ → DB Xq (Out k e) → Multiset WitK} (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (wit : X₀ → WitK → W)
    (Goal ok G₁ G₂ : Frg × X₀ → List (MUR ⊕ R) → W → Prop) [∀ f rs, DecidablePred (ok f rs)]
    (hok : ∀ p rs w, Goal p rs w → ok p rs w)
    (hsplit : ∀ p rs w w', Goal p rs w → ok p rs w' → G₁ p rs w' ∨ G₂ p rs w')
    (c : NARG.QROM.Reg (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A) Psim Q)
    (D : DB Xq (Out k e))
    (h : forgerWinsKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A Psim ext wit
      Goal c D) :
    forgerCanonKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A Psim extL wit ok G₁
        c D ∨
      forgerCanonKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A Psim extL wit ok G₂
        c D := by
  obtain ⟨w, hw, hg⟩ := h
  obtain ⟨w', hw'⟩ := exists_kfCanon_eq_some extL hext wit _ _ D ⟨w, hw, hok _ _ _ hg⟩
  rcases hsplit _ _ _ _ hg (kfCanon_spec extL hext wit _ _ D hw').2 with h₁ | h₂
  · exact Or.inl ⟨w', hw', h₁⟩
  · exact Or.inr ⟨w', hw', h₂⟩

/-- **The forger's win at a goal is at most the canonical witness's wins at two goals**
(`forgerWinsKF_canon`), in one extraction run of the simulation-extraction step. -/
theorem simProb_forgerWinsKF_le_canon {SC' WitK W : Type} [Fintype SC'] [DecidableEq SC']
    (Ar : NARG.QROM.Argument m k e Qy X₀ Inp Proof Pf Coins) (prf : Frg → Option Pf) (keys : Fin n → B.KeyCoins)
    (Q kq : ℕ)
    {shA : AlgShape Xq (XOut k e) (MUR ⊕ R) (MUResponse B.core ⊕ Option Proof)} (A : AdaptiveIAlg shA (Frg × X₀))
    (Psim : NARG.Simulator Xq (XOut k e) (Stmt × (MUR ⊕ R)) (Option Proof) SC')
    (extL : X₀ → DB Xq (Out k e) → List WitK)
    {ext : X₀ → DB Xq (Out k e) → Multiset WitK} (hext : ∀ x D, (extL x D : Multiset WitK) = ext x D)
    (wit : X₀ → WitK → W)
    (Goal ok G₁ G₂ : Frg × X₀ → List (MUR ⊕ R) → W → Prop) [∀ f rs, DecidablePred (ok f rs)]
    (hok : ∀ p rs w, Goal p rs w → ok p rs w)
    (hsplit : ∀ p rs w w', Goal p rs w → ok p rs w' → G₁ p rs w' ∨ G₂ p rs w') :
    simProb (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
        keys Q A) Psim Q kq)
        (forgerWinsKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A Psim ext wit
          Goal) ≤
      simProb (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
          keys Q A) Psim Q kq)
          (forgerCanonKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A Psim extL wit
            ok G₁) +
        simProb (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS)
          prf keys Q A) Psim Q kq)
          (forgerCanonKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A Psim extL wit
            ok G₂) :=
  (simProb_mono _ _ fun c D h => forgerWinsKF_canon prf keys Q A Psim extL hext wit Goal ok G₁ G₂ hok
    hsplit c D h).trans (simProb_or_le _ _ _ _)

/-- **The canonical witness, the output and the logged requests of an extraction run**, on the
registers `c` and the database `D`: the canonical witness (`kfCanon`) at the test `ok`, the
adversary's output, and its first `Q` logged requests. -/
noncomputable def kfCanonOut {SC' WitK W : Type} [Fintype SC'] [DecidableEq SC']
    (prf : Frg → Option Pf) (keys : Fin n → B.KeyCoins) (Q : ℕ)
    {shA : AlgShape Xq (XOut k e) (MUR ⊕ R) (MUResponse B.core ⊕ Option Proof)} (A : AdaptiveIAlg shA (Frg × X₀))
    (Psim : NARG.Simulator Xq (XOut k e) (Stmt × (MUR ⊕ R)) (Option Proof) SC')
    (extL : X₀ → DB Xq (Out k e) → List WitK) (wit : X₀ → WitK → W)
    (ok : Frg × X₀ → List (MUR ⊕ R) → W → Prop) [∀ f rs, DecidablePred (ok f rs)]
    (c : NARG.QROM.Reg (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A) Psim Q)
    (D : DB Xq (Out k e)) : Option W × (Frg × X₀) × List (MUR ⊕ R) :=
  (kfCanon extL wit
      (ok (A.out (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
        keys Q A).toTPKindAlg Psim Q c).1.1.work)
        ((Quantum.requests (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc)
          (dummyS := dummyS) prf keys Q A).toTPKindAlg Psim Q c).1.1.logs).take Q))
      (A.out (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
        keys Q A).toTPKindAlg Psim Q c).1.1.work).2 D,
    A.out (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
      keys Q A).toTPKindAlg Psim Q c).1.1.work,
    (Quantum.requests (NARG.QROM.advWorkspace (seAlgKF (rel := rel) (enc := enc)
      (dummyS := dummyS) prf keys Q A).toTPKindAlg Psim Q c).1.1.logs).take Q)

/-- **A goal at the canonical witness is an event of the readout's distribution**: its probability
in the extraction run is that of the canonical witness existing and satisfying `G` at the output
and the logged requests, under the distribution of `kfCanonOut` (`simPMF`). -/
theorem simProb_forgerCanonKF_eq {SC' WitK W : Type} [Fintype SC'] [DecidableEq SC']
    (Ar : NARG.QROM.Argument m k e Qy X₀ Inp Proof Pf Coins) (prf : Frg → Option Pf) (keys : Fin n → B.KeyCoins)
    (Q kq : ℕ)
    {shA : AlgShape Xq (XOut k e) (MUR ⊕ R) (MUResponse B.core ⊕ Option Proof)} (A : AdaptiveIAlg shA (Frg × X₀))
    (Psim : NARG.Simulator Xq (XOut k e) (Stmt × (MUR ⊕ R)) (Option Proof) SC')
    (extL : X₀ → DB Xq (Out k e) → List WitK) (wit : X₀ → WitK → W)
    (ok G : Frg × X₀ → List (MUR ⊕ R) → W → Prop) [∀ f rs, DecidablePred (ok f rs)] :
    simProb (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prf
        keys Q A) Psim Q kq)
        (forgerCanonKF (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A Psim extL wit
          ok G) =
      ((simPMF (outEquiv k e) (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS)
          prf keys Q A) Psim Q kq)).map fun p =>
          kfCanonOut (rel := rel) (enc := enc) (dummyS := dummyS) prf keys Q A Psim extL wit ok
            p.1.out p.2).toOuterMeasure
        {o | ∃ w, o.1 = some w ∧ G o.2.1 o.2.2 w} := by
  rw [simProb, simLaw_eq_toOuterMeasure_simPMF, PMF.toOuterMeasure_map_apply]
  rfl

end Canon

section Bridge

variable {m k e N n : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y]
  [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁]
  (sp : OracleSplit Y Y₁ (XOut k e)) {T : Signature.SchemeTypes} {RMsg : Type} [Fintype T.PK]
  [DecidableEq T.PK]
  [Fintype T.BSig]
  [DecidableEq T.BSig] [Fintype T.KeyCoins]
  [DecidableEq T.KeyCoins]
  {B : BaseSigner (Bits m) Y N T RMsg}
  {X₀ Proof Pf : Type} [DecidableEq X₀] [Fintype Proof] [DecidableEq Proof]
  {Stmt Wit R Frg : Type} [Fintype Stmt] [DecidableEq Stmt] [Inhabited Stmt]
  [Fintype R] [DecidableEq R] [Inhabited R]
  (rel : Stmt → Wit → Prop) [DecidableRel rel]
  (enc : (Fin n → B.PK) → MURequest (SignOracle.none B.core) n ⊕ R → ProofQuery Stmt Wit)
  (dummyS : Stmt) [Inhabited Pf] {SC' : Type} [Fintype SC'] [DecidableEq SC']

local notation "Xq" => Bits m

local notation "MUR" => MURequest (SignOracle.none B.core) n


/-- **The canonical witness's goal in the forger's bridge** (`kfIns`) reads the output and the
logs of the extraction run's registers (`extForgery`, `extLogs`). -/
theorem forgerCanonKF_kfIns_iff {WitK W : Type}
    (Aux : (Fin n → B.PK) → Type)
    {shA : ∀ pks, Aux pks → AlgShape Xq Y (MUR ⊕ R) (MUResponse B.core ⊕ Option Proof)} (A : ∀ pks (aux : Aux pks), AdaptiveIAlg (shA pks aux) (Frg × X₀))
    (prf : Frg → Option Pf)
    (Psim : NARG.Simulator Xq (XOut k e) (Stmt × (MUR ⊕ R)) (Option Proof) SC') (Q : ℕ)
    (keys : Fin n → B.KeyCoins) (p : Aux fun i => B.pk (keys i)) (ω : Xq → Y₁)
    (extL : X₀ → DB Xq (Out k e) → List WitK) (wit : X₀ → WitK → W)
    (ok G : Frg × X₀ → List (MUR ⊕ R) → W → Prop) [∀ f rs, DecidablePred (ok f rs)]
    (x : ExtReg ((A _ p).restrictAt sp ω) (simExtChallenger Psim Q) MUR (MUResponse B.core))
    (D : DB Xq (Out k e)) :
    forgerCanonKF (rel := rel) (enc := enc (fun i => B.pk (keys i))) (dummyS := dummyS) prf keys Q
        ((A _ p).restrictAt sp ω) Psim extL wit ok G
        (kfIns sp rel enc dummyS Aux A prf Psim Q keys p ω x) D ↔
      ∃ w, kfCanon extL wit (ok (extForgery x) ((Quantum.requests (extLogs x)).take Q))
          (extForgery x).2 D = some w ∧
        G (extForgery x) ((Quantum.requests (extLogs x)).take Q) w :=
  Iff.rfl

/-- **The canonical witness's goal is invariant under dropping and reinserting the table**
(`hW` of `kfExt_le_muEufNmaProb`). -/
theorem forgerCanonKF_kfIns_dropTabCW_iff {WitK W : Type}
    (Aux : (Fin n → B.PK) → Type)
    {shA : ∀ pks, Aux pks → AlgShape Xq Y (MUR ⊕ R) (MUResponse B.core ⊕ Option Proof)} (A : ∀ pks (aux : Aux pks), AdaptiveIAlg (shA pks aux) (Frg × X₀))
    (prf : Frg → Option Pf)
    (Psim : NARG.Simulator Xq (XOut k e) (Stmt × (MUR ⊕ R)) (Option Proof) SC') (Q : ℕ)
    (keys : Fin n → B.KeyCoins) (p : Aux fun i => B.pk (keys i)) (ω : Xq → Y₁)
    (extL : X₀ → DB Xq (Out k e) → List WitK) (wit : X₀ → WitK → W)
    (ok G : Frg × X₀ → List (MUR ⊕ R) → W → Prop) [∀ f rs, DecidablePred (ok f rs)]
    (D : DB Xq (Out k e)) :
    ∀ c, (forgerCanonKF (rel := rel) (enc := enc (fun i => B.pk (keys i))) (dummyS := dummyS) prf
        keys Q
        ((A _ p).restrictAt sp ω) Psim extL wit ok G : NARG.QROM.Reg (seAlgKF (rel := rel)
          (enc := enc (fun i => B.pk (keys i)))
          (dummyS := dummyS) prf keys Q ((A _ p).restrictAt sp ω)) Psim Q → DB Xq (Out k e) → Prop)
        (kfIns sp rel enc dummyS Aux A prf Psim Q keys p ω
          (dropTabCW ((A _ p).restrictAt sp ω) (simExtChallenger Psim Q)
            (seTwoKF (Proof := Option Proof) B rel (enc (B.pk ∘ keys)) dummyS (B.pk ∘ keys) Q)
            (fun _ => keyReplyNone B keys) c)) D ↔
      (forgerCanonKF (rel := rel) (enc := enc (fun i => B.pk (keys i))) (dummyS := dummyS) prf keys
          Q
        ((A _ p).restrictAt sp ω) Psim extL wit ok G : NARG.QROM.Reg (seAlgKF (rel := rel)
          (enc := enc (fun i => B.pk (keys i)))
          (dummyS := dummyS) prf keys Q ((A _ p).restrictAt sp ω)) Psim Q → DB Xq (Out k e) → Prop)
        c D :=
  fun _ => Iff.rfl

end Bridge

end RingSignature.KeyFree

end GordieHowe
