-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatRecursive
public import GordieHowe.ProofSystem.Folding.SwitchHonest
public import GordieHowe.ProofSystem.Folding.SwitchFlatBadEvents
public import GordieHowe.ProofSystem.Folding.SwitchFlatCompiler
public import GordieHowe.ProofSystem.Folding.SwitchFlatLocalCounts

@[expose] public section

/-!
# Honest messages for the flat switch

The next child message is a sparse placement of the multilinear fold of
the sixteen parent rows. The four sumcheck messages below read only prior
scalar challenges. These are the algebraic replies used by the flat causal
prover, including for invalid parent messages.
-/

namespace GordieHowe.Folding.SwitchFlatHonest

open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchLink
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatStageTransport
open GordieHowe.Folding.SwitchFlatBadEvents
open GordieHowe.Folding.ConstrainedSwitch

variable {K : Type} [Field K]

noncomputable def roundAnswer {n : ℕ} (W M : Fin n → Fin 16 → K)
    (j : Fin 4) (prev : Fin j.val → K) : K × K :=
  PolyTest.Fold.roundCoeffs W M
    (fun i => if h : i.val < j.val then prev ⟨i.val, h⟩ else 0) j

theorem roundAnswer_zero {n : ℕ} (W M : Fin n → Fin 16 → K)
    (r : Fin 4 → K) :
    roundAnswer W M 0 (AdaptiveSwitch.earlier r 0) =
      PolyTest.Fold.roundCoeffs W M r 0 := by
  simp [roundAnswer, PolyTest.Fold.roundCoeffs, PolyTest.Fold.roundCoeffsAux]

private theorem roundCoeffsAux_prefix {n : ℕ} :
    ∀ (ν : ℕ) (W M : Fin n → Fin (2 ^ ν) → K)
      (r r' : Fin ν → K) (j : Fin ν),
      (∀ i : Fin ν, i.val < j.val → r i = r' i) →
      PolyTest.Fold.roundCoeffsAux ν W M r j =
        PolyTest.Fold.roundCoeffsAux ν W M r' j := by
  intro ν
  induction ν with
  | zero => intro W M r r' j _; exact j.elim0
  | succ ν ih =>
    intro W M r r' j h
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have h0 : r 0 = r' 0 := h 0 (by simp)
      simp only [PolyTest.Fold.roundCoeffsAux, Fin.cases_succ, h0]
      apply ih
      intro i hi
      exact h i.succ (by simpa using hi)

theorem roundAnswer_eq_roundCoeffs {n : ℕ} (W M : Fin n → Fin 16 → K)
    (r : Fin 4 → K) (j : Fin 4) :
    roundAnswer W M j (AdaptiveSwitch.earlier r j) =
      PolyTest.Fold.roundCoeffs W M r j := by
  apply roundCoeffsAux_prefix
  intro i hi
  simp [AdaptiveSwitch.earlier, hi]

theorem nextMessage_eq_split_mle (state : State K)
    (M : Message K state.O.code.k 16) (template : Oracle K)
    (I : Placement state.O.code.k template.code.k 16)
    (r : Fin 4 → K) :
    nextMessage state M template I r =
      split I (fun q => PolyTest.Fold.mle (M q) r) := by
  unfold nextMessage
  congr 1
  funext q
  rw [ConstrainedSwitch.eval_folded]
  congr 1
  exact funext fun i => congrFun (congrFun (state.O.message_polys M) q) i

theorem decodeMessage_encode [DecidableEq K] (O : Oracle K)
    (M : Message K O.code.k 16) :
    (O.encode M).decodeMessage = some M := by
  have hnear : RSCode.Nearby O.code (O.encode M).table (O.polys M) := by
    constructor
    · intro row
      exact LigeroInterpolation.interpolate_degree O.code.k_pos O.distinct _
    · have hz : RSCode.columnErrors O.code (O.encode M).table (O.polys M) = ∅ := by
        ext j
        simp [RSCode.mem_columnErrors, Oracle.encode]
      simp [hz]
  rw [(O.encode M).decodeMessage_of_nearby hnear]
  exact congrArg some (O.message_polys M)

theorem decodeMessage_of_baseAccepts [DecidableEq K] (a : State K)
    (M : Message K a.O.code.k 16) (h : baseAccepts a M) :
    a.O.decodeMessage = some M := by
  have ht : a.O.table = (a.O.encode M).table := by
    funext row col
    exact h.1 row col
  unfold Oracle.decodeMessage
  rw [ht]
  exact decodeMessage_encode a.O M

variable [DecidableEq K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := GordieHowe.IOP.FullTr (fun _ : PUnit => spec state d sh) term

/-- The current state is read from the previous shared child commitment and
the query carried at every earlier stage. It exists even on invalid streams. -/
noncomputable def stageState (f : Full state d sh) (s : Fin d) : State K :=
  stateAt state d sh f s (claimsOf state d sh f s)

/-- An invalidly encoded parent has a fixed zero fallback, making honest
response generation total on every transcript prefix. -/
noncomputable def stageMessage (f : Full state d sh) (s : Fin d) :
    Message K (stageState state d sh f s).O.code.k 16 :=
  (stageState state d sh f s).O.decodeMessage.getD (fun _ _ => 0)

/-- The stage's causal sumcheck response uses its full parent table only
through the decoded message, its batch challenge, and earlier scalars. -/
def shapeOracle (s : Fin d) : Oracle K :=
  let shapeS := sh.childShape s
  { n := shapeS.n, code := shapeS.code, nodes := shapeS.nodes,
    distinct := shapeS.distinct, table := fun _ _ => 0 }

def placeFor (s : Fin d) (a : State K)
    (hk : a.O.code.k = sh.nodeK s.castSucc) :
    Placement a.O.code.k (shapeOracle state d sh s).code.k 16 := by
  rw [hk]
  exact (sh.childShape s).place

noncomputable def shapePlace (f : Full state d sh) (s : Fin d) :
    Placement (stageState state d sh f s).O.code.k
      (shapeOracle state d sh s).code.k 16 :=
  placeFor state d sh s (stageState state d sh f s)
    (stateAt_k state d sh f s (claimsOf state d sh f s))

def stageWeights (f : Full state d sh) (s : Fin d) :
    Fin (stageState state d sh f s).num → K := by
  change Fin (claimCount state d sh s) → K
  exact SwitchFlatRead.weights state d sh (f (.here PUnit.unit)) s

def stagePoint (f : Full state d sh) (s : Fin d) : Fin 4 → K :=
  SwitchFlatRead.point state d sh (f (.here PUnit.unit)) s

noncomputable def stageRoundAnswer (f : Full state d sh) (s : Fin d)
    (j : Fin 4) : K × K :=
  let a := stageState state d sh f s
  roundAnswer (batch a.claim (stageWeights state d sh f s)).weights
    (stageMessage state d sh f s) j
    (AdaptiveSwitch.earlier (stagePoint state d sh f s) j)

noncomputable def stageQuery (f : Full state d sh) (s : Fin d) :
    Finset (Fin (stageState state d sh f s).O.n) := by
  let Q := SwitchFlatSchedule.queryVal state d sh f.challenges s
  exact Q.val.map (Fin.castOrderIso
    (stateAt_n state d sh f s (claimsOf state d sh f s)).symm).toEmbedding

noncomputable def stageHonestStep (f : Full state d sh) (s : Fin d) :
    Step (stageState state d sh f s) :=
  honestStep (stageState state d sh f s)
    (stageMessage state d sh f s)
    (shapeOracle state d sh s) (shapePlace state d sh f s)
    (stageWeights state d sh f s) (stagePoint state d sh f s)
    (stageQuery state d sh f s)

/-- The child disclosed at the last stage and encoded at earlier stages. -/
noncomputable def stageChildMessage (f : Full state d sh) (s : Fin d) :
    Message K (sh.childShape s).code.k 16 := by
  let a := stageState state d sh f s
  let template := shapeOracle state d sh s
  let I := shapePlace state d sh f s
  let r := SwitchFlatRead.point state d sh (f (.here PUnit.unit)) s
  exact nextMessage a (stageMessage state d sh f s) template I r

noncomputable def stageChildColumns (f : Full state d sh) (s : Fin d) :
    Fin (sh.childShape s).n → Fin 16 → K := by
  let template := shapeOracle state d sh s
  exact fun col row =>
    (template.encode (stageChildMessage state d sh f s)).table row col

theorem stageHonestStep_complete (f : Full state d sh) (s : Fin d)
    (h : baseAccepts (stageState state d sh f s)
      (stageMessage state d sh f s)) :
    baseAccepts (stageHonestStep state d sh f s).out
      (stageChildMessage state d sh f s) := by
  exact honest_next (stageState state d sh f s)
    (stageMessage state d sh f s)
    (shapeOracle state d sh s) (shapePlace state d sh f s)
    (stageWeights state d sh f s) (stagePoint state d sh f s)
    (stageQuery state d sh f s) h

variable [Fintype K]

theorem allRoundNonempty (i : Fin (11 * d + 1)) :
    Nonempty ((spec state d sh).Type i) := by
  classical
  simp only [spec]
  split
  · infer_instance
  · split
    · split <;> (first | infer_instance | (split <;> infer_instance))
    · infer_instance

/-- Future transcript cells are filled with fixed defaults. An answer at
round `i` can inspect every previous verifier coin and prover response,
but receives no information from later rounds. -/
noncomputable def fullOfPrefix
    (i : (spec state d sh).MessageIdx)
    (tr : (spec state d sh).Transcript i.1.castSucc) : Full state d sh :=
  fun _ j => if h : j.val < i.1.val then tr ⟨j.val, h⟩
    else Classical.choice (allRoundNonempty state d sh j)

/-- An actual online response at every prover round. The root is fixed by
the supplied message. Later responses are computed from the already received
prefix; invalid commitments use the decoder's fixed zero fallback. -/
noncomputable def reply (M : Message K state.O.code.k 16)
    (i : (spec state d sh).MessageIdx)
    (tr : (spec state d sh).Transcript i.1.castSucc) :
    (spec state d sh).Type i.1 := by
  classical
  let f := fullOfPrefix state d sh i tr
  by_cases hz : i.1.val = 0
  · have hzero : i.1 = 0 := Fin.ext hz
    have ht : (spec state d sh).Type i.1 =
        SwitchTerminalProtocol.ParentColumns state := by
      simp [hzero, spec]
    exact ht.symm ▸ (fun col row => (state.O.encode M).table row col)
  · have hs : stageOf d i.1 < d := stageOf_lt d i.1 hz
    let s : Fin d := ⟨stageOf d i.1, hs⟩
    have hnot : i.1 ≠ 0 := fun he => hz (congrArg Fin.val he)
    have hslot : slotOf d i.1 = 1 ∨ slotOf d i.1 = 3 ∨
        slotOf d i.1 = 5 ∨ slotOf d i.1 = 7 ∨ slotOf d i.1 = 9 := by
      have hb : slotOf d i.1 < 11 := Nat.mod_lt _ (by decide)
      have hd : ¬ (slotOf d i.1 = 0 ∨ slotOf d i.1 = 2 ∨
          slotOf d i.1 = 4 ∨ slotOf d i.1 = 6 ∨
          slotOf d i.1 = 8 ∨ slotOf d i.1 = 10) := by
        simpa [spec, hnot] using i.2
      omega
    by_cases h1 : slotOf d i.1 = 1
    · have ht : (spec state d sh).Type i.1 = (K × K) := by
        simp [spec, hnot, hs, h1]
      exact ht.symm ▸ stageRoundAnswer state d sh f s 0
    by_cases h3 : slotOf d i.1 = 3
    · have ht : (spec state d sh).Type i.1 = (K × K) := by
        simp [spec, hnot, hs, h3]
      exact ht.symm ▸ stageRoundAnswer state d sh f s 1
    by_cases h5 : slotOf d i.1 = 5
    · have ht : (spec state d sh).Type i.1 = (K × K) := by
        simp [spec, hnot, hs, h5]
      exact ht.symm ▸ stageRoundAnswer state d sh f s 2
    by_cases h7 : slotOf d i.1 = 7
    · have ht : (spec state d sh).Type i.1 = (K × K) := by
        simp [spec, hnot, hs, h7]
      exact ht.symm ▸ stageRoundAnswer state d sh f s 3
    · have h9 : slotOf d i.1 = 9 := by omega
      by_cases hlast : s.val + 1 = d
      · have ht : (spec state d sh).Type i.1 =
            Message K sh.finalK 16 := by
          simp [spec, hnot, hs, h9, s, hlast]
        exact ht.symm ▸ fun q row =>
          stageChildMessage state d sh f s
            (Fin.cast (ShapeChain.last_child_k sh s hlast).symm q) row
      · have hnext : s.val + 1 < d := by have := s.isLt; omega
        have ht : (spec state d sh).Type i.1 =
            (Fin (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) → Fin 16 → K) := by
          simp [spec, hnot, hs, h9, s, hlast]
        exact ht.symm ▸ fun col row =>
          stageChildColumns state d sh f s
            (Fin.cast (ShapeChain.childShape_n state.O.n sh s).symm col) row

/-- The flat prover is defined on every prefix, including prefixes that do
not arise on an honest run. -/
noncomputable def prover (M : Message K state.O.code.k 16) :
    GordieHowe.IOP.Prover (spec state d sh) Unit :=
  fun i _ tr => reply state d sh M i tr

/-- The transcript family is generated by the online prover, so its
causality and exact challenge positions hold for arbitrary depth. -/
noncomputable def family (M : Message K state.O.code.k 16) :
    GordieHowe.IOP.CausalTranscript (spec state d sh) where
  transcript c := (prover state d sh M).run () c
  challenge c i := GordieHowe.IOP.Prover.run_challenge (prover state d sh M) () c i
  causal i c c' h :=
    GordieHowe.IOP.Prover.run_message_congr (prover state d sh M) () i h

theorem reply_root (M : Message K state.O.code.k 16)
    (tr : (spec state d sh).Transcript (0 : Fin (11 * d + 1)).castSucc) :
    reply state d sh M ⟨0, rfl⟩ tr =
      (fun col row => (state.O.encode M).table row col) := by
  simp [reply, spec]
  rfl

theorem family_root (M : Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges) :
    (family state d sh M).transcript c ⟨0, by simp⟩ =
      (fun col row => (state.O.encode M).table row col) := by
  change (prover state d sh M).run () c ⟨0, by simp⟩ = _
  rw [GordieHowe.IOP.Prover.run_apply]
  simp [GordieHowe.IOP.Prover.runTo, GordieHowe.IOP.ProtocolSpec.concat,
    prover, reply, spec]
  rfl

theorem prover_run_message (M : Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (i : (spec state d sh).MessageIdx) :
    (prover state d sh M).run () c i.1 =
      reply state d sh M i
        ((prover state d sh M).runTo () c i.1.val (by omega)) := by
  rw [GordieHowe.IOP.Prover.run_apply,
    GordieHowe.IOP.Prover.runTo_succ_of_message]
  exact (spec state d sh).concat_apply_last _ _

private theorem cast_cancel_any {A B : Type} (h : A = B) (h' : B = A) (x : A) :
    h' ▸ (h ▸ x) = x := by
  cases h
  cases h'
  rfl

theorem reply_roundMsg (M : Message K state.O.code.k 16)
    (s : Fin d) (j : Fin 4)
    (tr : (spec state d sh).Transcript
      (SwitchFlatRead.roundMsgIndex state d sh s j).1.castSucc) :
    (SwitchFlatRead.roundMsg_type state d sh s j) ▸
      reply state d sh M (SwitchFlatRead.roundMsgIndex state d sh s j) tr =
        stageRoundAnswer state d sh
          (fullOfPrefix state d sh (SwitchFlatRead.roundMsgIndex state d sh s j) tr)
          s j := by
  fin_cases j <;>
    simp [reply, SwitchFlatRead.roundMsgIndex,
      SwitchFlatRead.stageRound_ne_zero, SwitchFlatRead.stageRound_stage,
      SwitchFlatRead.stageRound_slot, SwitchFlatRead.roundMsg_type] <;>
    exact cast_cancel_any _ _ _

/-- Filling future cells does not change any earlier physical round. -/
theorem fullOfPrefix_samePrefix (f : Full state d sh)
    (i : (spec state d sh).MessageIdx)
    (tr : (spec state d sh).Transcript i.1.castSucc)
    (htr : tr = (f (.here PUnit.unit)).take i.1.castSucc (Fin.le_last _)) :
    SwitchFlatPrefix.SamePrefix state d sh f (fullOfPrefix state d sh i tr)
      ⟨i.1.val, by omega⟩ := by
  funext j
  have hj : j.val < i.1.val := j.isLt
  simp [SwitchFlatPrefix.SamePrefix, GordieHowe.IOP.ProtocolSpec.Transcript.take,
    fullOfPrefix, hj, htr]

theorem fullOfPrefix_run_samePrefix (M : Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (i : (spec state d sh).MessageIdx) :
    SwitchFlatPrefix.SamePrefix state d sh
      (fun _ => (prover state d sh M).run () c)
      (fullOfPrefix state d sh i
        ((prover state d sh M).runTo () c i.1.val (by omega)))
      ⟨i.1.val, by omega⟩ := by
  apply fullOfPrefix_samePrefix
  exact ((prover state d sh M).take_runTo () c le_rfl i.1.castSucc (by omega)).symm

theorem stageState_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2))
    (h : SwitchFlatPrefix.SamePrefix state d sh f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 0).val ≤ k.val) :
    stageState state d sh f s = stageState state d sh g s :=
  SwitchFlatLocalCounts.stateAt_eq_of_prefix state d sh f g k h s hs

private theorem decode_congr {a b : State K} (h : a = b) :
    HEq (a.O.decodeMessage.getD (fun _ _ => 0))
      (b.O.decodeMessage.getD (fun _ _ => 0)) := by
  cases h
  rfl

theorem stageMessage_heq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2))
    (h : SwitchFlatPrefix.SamePrefix state d sh f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 0).val ≤ k.val) :
    HEq (stageMessage state d sh f s) (stageMessage state d sh g s) := by
  unfold stageMessage
  exact decode_congr (stageState_eq_of_prefix state d sh f g k h s hs)

private theorem roundAnswer_congr {a b : State K} (hab : a = b)
    {u : Fin a.num → K} {v : Fin b.num → K} (hu : HEq u v)
    {M : Message K a.O.code.k 16} {N : Message K b.O.code.k 16}
    (hM : HEq M N) {j : Fin 4} {p q : Fin j.val → K} (hp : p = q) :
    roundAnswer (batch a.claim u).weights M j p =
      roundAnswer (batch b.claim v).weights N j q := by
  cases hab
  cases hu
  cases hM
  cases hp
  rfl

theorem stageRoundAnswer_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2))
    (h : SwitchFlatPrefix.SamePrefix state d sh f g k)
    (s : Fin d) (j : Fin 4)
    (hs : (SwitchFlatRead.stageRound d s ⟨2*j.val+1, by omega⟩).val ≤ k.val) :
    stageRoundAnswer state d sh f s j = stageRoundAnswer state d sh g s j := by
  have hs0 : (SwitchFlatRead.stageRound d s 0).val ≤ k.val := by
    change 11*s.val+1+0 ≤ k.val
    change 11*s.val+1+(2*j.val+1) ≤ k.val at hs
    omega
  have hb : stageWeights state d sh f s = stageWeights state d sh g s := by
    exact SwitchFlatPrefix.weights_eq_of_prefix state d sh f g k h s (by
      change 11*s.val+1+0 < k.val
      change 11*s.val+1+(2*j.val+1) ≤ k.val at hs
      omega)
  have hp : AdaptiveSwitch.earlier (stagePoint state d sh f s) j =
      AdaptiveSwitch.earlier (stagePoint state d sh g s) j := by
    funext t
    apply SwitchFlatPrefix.point_eq_of_prefix state d sh f g k h s
      ⟨t.val, by omega⟩
    change 11*s.val+1+(2*t.val+2) < k.val
    change 11*s.val+1+(2*j.val+1) ≤ k.val at hs
    have := t.isLt
    omega
  unfold stageRoundAnswer
  exact roundAnswer_congr
    (stageState_eq_of_prefix state d sh f g k h s hs0)
    (heq_of_eq hb)
    (stageMessage_heq_of_prefix state d sh f g k h s hs0)
    hp

/-- Every sumcheck message in the actual online run is the intended
algebraic reply for the full, already committed stage state. -/
theorem family_roundMsg (M : Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges) (s : Fin d) (j : Fin 4) :
    SwitchFlatRead.roundMsg state d sh ((family state d sh M).transcript c) s j =
      stageRoundAnswer state d sh
        (fun _ => (family state d sh M).transcript c) s j := by
  let i := SwitchFlatRead.roundMsgIndex state d sh s j
  let tr := (prover state d sh M).runTo () c i.1.val (by omega)
  let f : Full state d sh := fun _ => (prover state d sh M).run () c
  change SwitchFlatRead.roundMsg state d sh (f (.here PUnit.unit)) s j =
    stageRoundAnswer state d sh f s j
  have hr : SwitchFlatRead.roundMsg state d sh (f (.here PUnit.unit)) s j =
      (SwitchFlatRead.roundMsg_type state d sh s j) ▸
        reply state d sh M i tr := by
    unfold SwitchFlatRead.roundMsg
    exact congrArg (fun x => (SwitchFlatRead.roundMsg_type state d sh s j) ▸ x)
      (prover_run_message state d sh M c i)
  rw [hr, reply_roundMsg state d sh M s j tr]
  exact (stageRoundAnswer_eq_of_prefix state d sh
    f (fullOfPrefix state d sh i tr) ⟨i.1.val, by omega⟩
    (fullOfPrefix_run_samePrefix state d sh M c i) s j (by
      change 11*s.val+1+(2*j.val+1) ≤ 11*s.val+1+(2*j.val+1)
      omega)).symm

private theorem placeFor_congr {a b : State K} (hab : a = b)
    (s : Fin d) (ha : a.O.code.k = sh.nodeK s.castSucc)
    (hb : b.O.code.k = sh.nodeK s.castSucc) :
    HEq (placeFor state d sh s a ha) (placeFor state d sh s b hb) := by
  cases hab
  rfl

theorem shapePlace_heq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2))
    (h : SwitchFlatPrefix.SamePrefix state d sh f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 0).val ≤ k.val) :
    HEq (shapePlace state d sh f s) (shapePlace state d sh g s) := by
  unfold shapePlace
  exact placeFor_congr state d sh
    (stageState_eq_of_prefix state d sh f g k h s hs) s _ _

private theorem nextMessage_congr {a b : State K} (hab : a = b)
    {M : Message K a.O.code.k 16} {N : Message K b.O.code.k 16}
    (hM : HEq M N) (template : Oracle K)
    {I : Placement a.O.code.k template.code.k 16}
    {J : Placement b.O.code.k template.code.k 16} (hI : HEq I J)
    {r t : Fin 4 → K} (hr : r = t) :
    nextMessage a M template I r = nextMessage b N template J t := by
  cases hab
  cases hM
  cases hI
  cases hr
  rfl

theorem stageChildMessage_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2))
    (h : SwitchFlatPrefix.SamePrefix state d sh f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 9).val ≤ k.val) :
    stageChildMessage state d sh f s = stageChildMessage state d sh g s := by
  have hs0 : (SwitchFlatRead.stageRound d s 0).val ≤ k.val := by
    change 11*s.val+1+0 ≤ k.val
    change 11*s.val+1+9 ≤ k.val at hs
    omega
  have hp : stagePoint state d sh f s = stagePoint state d sh g s := by
    funext j
    apply SwitchFlatPrefix.point_eq_of_prefix state d sh f g k h s j
    change 11*s.val+1+(2*j.val+2) < k.val
    change 11*s.val+1+9 ≤ k.val at hs
    have := j.isLt
    omega
  unfold stageChildMessage
  exact nextMessage_congr
    (stageState_eq_of_prefix state d sh f g k h s hs0)
    (stageMessage_heq_of_prefix state d sh f g k h s hs0)
    (shapeOracle state d sh s)
    (shapePlace_heq_of_prefix state d sh f g k h s hs0) hp

theorem stageChildColumns_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2))
    (h : SwitchFlatPrefix.SamePrefix state d sh f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 9).val ≤ k.val) :
    stageChildColumns state d sh f s = stageChildColumns state d sh g s := by
  unfold stageChildColumns
  rw [stageChildMessage_eq_of_prefix state d sh f g k h s hs]

private theorem finalValue_congr (f : Full state d sh)
    {s t : Fin d} (h : s = t) (hs : s.val + 1 = d) (ht : t.val + 1 = d) :
    (fun q row => stageChildMessage state d sh f s
      (Fin.cast (ShapeChain.last_child_k sh s hs).symm q) row) =
    (fun q row => stageChildMessage state d sh f t
      (Fin.cast (ShapeChain.last_child_k sh t ht).symm q) row) := by
  cases h
  rfl

private theorem middleValue_congr (f : Full state d sh)
    {s t : Fin d} (h : s = t) (hs : s.val + 1 < d) (ht : t.val + 1 < d) :
    HEq (fun col row => stageChildColumns state d sh f s
      (Fin.cast (ShapeChain.childShape_n state.O.n sh s).symm col) row)
      (fun col row => stageChildColumns state d sh f t
      (Fin.cast (ShapeChain.childShape_n state.O.n sh t).symm col) row) := by
  cases h
  rfl

theorem reply_child_final (M : Message K state.O.code.k 16)
    (s : Fin d) (hlast : s.val + 1 = d)
    (tr : (spec state d sh).Transcript
      (SwitchFlatRead.finalMsgIndex state d sh s).1.castSucc) :
    HEq (reply state d sh M (SwitchFlatRead.finalMsgIndex state d sh s) tr)
      (fun q row => stageChildMessage state d sh
        (fullOfPrefix state d sh (SwitchFlatRead.finalMsgIndex state d sh s) tr) s
        (Fin.cast (ShapeChain.last_child_k sh s hlast).symm q) row) := by
  have hstage : (⟨stageOf d (SwitchFlatRead.stageRound d s 9),
      stageOf_lt d (SwitchFlatRead.stageRound d s 9)
        (SwitchFlatRead.stageRound_pos d s 9)⟩ : Fin d) = s :=
    Fin.ext (SwitchFlatRead.stageRound_stage d s 9)
  have hlast' : (⟨stageOf d (SwitchFlatRead.stageRound d s 9),
      stageOf_lt d (SwitchFlatRead.stageRound d s 9)
        (SwitchFlatRead.stageRound_pos d s 9)⟩ : Fin d).val + 1 = d := by
    rw [hstage]
    exact hlast
  simp [reply, SwitchFlatRead.finalMsgIndex,
    SwitchFlatRead.stageRound_ne_zero, SwitchFlatRead.stageRound_stage,
    SwitchFlatRead.stageRound_slot, SwitchFlatRead.final_type, hlast, hstage]
  apply HEq.trans (cast_heq _ _)
  exact heq_of_eq (finalValue_congr state d sh _ hstage hlast' hlast)

theorem reply_child_intermediate (M : Message K state.O.code.k 16)
    (s : Fin d) (hnext : s.val + 1 < d)
    (tr : (spec state d sh).Transcript
      (SwitchFlatRead.finalMsgIndex state d sh s).1.castSucc) :
    (SwitchFlatRead.child_type state d sh s hnext) ▸
      reply state d sh M (SwitchFlatRead.finalMsgIndex state d sh s) tr =
      (fun col row => stageChildColumns state d sh
        (fullOfPrefix state d sh (SwitchFlatRead.finalMsgIndex state d sh s) tr) s
        (Fin.cast (ShapeChain.childShape_n state.O.n sh s).symm col) row) := by
  have hn : s.val + 1 ≠ d := by omega
  have hstage : (⟨stageOf d (SwitchFlatRead.stageRound d s 9),
      stageOf_lt d (SwitchFlatRead.stageRound d s 9)
        (SwitchFlatRead.stageRound_pos d s 9)⟩ : Fin d) = s :=
    Fin.ext (SwitchFlatRead.stageRound_stage d s 9)
  have hnext' : (⟨stageOf d (SwitchFlatRead.stageRound d s 9),
      stageOf_lt d (SwitchFlatRead.stageRound d s 9)
        (SwitchFlatRead.stageRound_pos d s 9)⟩ : Fin d).val + 1 < d := by
    rw [hstage]
    exact hnext
  simp [reply, SwitchFlatRead.finalMsgIndex,
    SwitchFlatRead.stageRound_ne_zero, SwitchFlatRead.stageRound_stage,
    SwitchFlatRead.stageRound_slot, SwitchFlatRead.child_type, hn, hstage]
  apply eq_of_heq
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (cast_heq _ _)
  exact middleValue_congr state d sh _ hstage hnext' hnext

theorem family_finalMessage (M : Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (s : Fin d) (hlast : s.val + 1 = d) :
    SwitchFlatRead.finalMessage state d sh ((family state d sh M).transcript c) s hlast =
      (fun q row => stageChildMessage state d sh
        (fun _ => (family state d sh M).transcript c) s
        (Fin.cast (ShapeChain.last_child_k sh s hlast).symm q) row) := by
  let i := SwitchFlatRead.finalMsgIndex state d sh s
  let tr := (prover state d sh M).runTo () c i.1.val (by omega)
  let f : Full state d sh := fun _ => (prover state d sh M).run () c
  change SwitchFlatRead.finalMessage state d sh (f (.here PUnit.unit)) s hlast = _
  have hr : (f (.here PUnit.unit)) i.1 = reply state d sh M i tr :=
    prover_run_message state d sh M c i
  unfold SwitchFlatRead.finalMessage
  change ((SwitchFlatRead.final_type state d sh s hlast) ▸
    f (.here PUnit.unit) i.1) = _
  rw [hr]
  have hp := reply_child_final state d sh M s hlast tr
  have hfirst : HEq
      ((SwitchFlatRead.final_type state d sh s hlast) ▸ reply state d sh M i tr)
      (reply state d sh M i tr) := cast_heq _ _
  have heq := eq_of_heq (HEq.trans hfirst hp)
  rw [heq]
  funext q row
  exact congrFun (congrFun
    (stageChildMessage_eq_of_prefix state d sh f
      (fullOfPrefix state d sh i tr) ⟨i.1.val, by omega⟩
      (fullOfPrefix_run_samePrefix state d sh M c i) s (by
        change 11*s.val+1+9 ≤ 11*s.val+1+9
        omega)).symm (Fin.cast (ShapeChain.last_child_k sh s hlast).symm q)) row

theorem family_childColumns (M : Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (s : Fin d) (hnext : s.val + 1 < d) :
    SwitchFlatRead.childColumns state d sh ((family state d sh M).transcript c) s hnext =
      (fun col row => stageChildColumns state d sh
        (fun _ => (family state d sh M).transcript c) s
        (Fin.cast (ShapeChain.childShape_n state.O.n sh s).symm col) row) := by
  let i := SwitchFlatRead.finalMsgIndex state d sh s
  let tr := (prover state d sh M).runTo () c i.1.val (by omega)
  let f : Full state d sh := fun _ => (prover state d sh M).run () c
  change SwitchFlatRead.childColumns state d sh (f (.here PUnit.unit)) s hnext = _
  have hr : (f (.here PUnit.unit)) i.1 = reply state d sh M i tr :=
    prover_run_message state d sh M c i
  unfold SwitchFlatRead.childColumns
  change ((SwitchFlatRead.child_type state d sh s hnext) ▸
    f (.here PUnit.unit) i.1) = _
  rw [hr, reply_child_intermediate state d sh M s hnext tr]
  funext col row
  exact congrFun (congrFun
    (stageChildColumns_eq_of_prefix state d sh f
      (fullOfPrefix state d sh i tr) ⟨i.1.val, by omega⟩
      (fullOfPrefix_run_samePrefix state d sh M c i) s (by
        change 11*s.val+1+9 ≤ 11*s.val+1+9
        omega)).symm
      (Fin.cast (ShapeChain.childShape_n state.O.n sh s).symm col)) row

theorem family_roundMsg_eq_coeffs (M : Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges) (s : Fin d) (j : Fin 4) :
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    SwitchFlatRead.roundMsg state d sh (f (.here PUnit.unit)) s j =
      PolyTest.Fold.roundCoeffs
        (batch (stageState state d sh f s).claim
          (stageWeights state d sh f s)).weights
        (stageMessage state d sh f s) (stagePoint state d sh f s) j := by
  intro f
  rw [family_roundMsg state d sh M c s j]
  exact roundAnswer_eq_roundCoeffs _ _ _ j

theorem family_root_baseAccepts (M : Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (hclaims : ∀ j, (state.claim j).Holds M) :
    baseAccepts (SwitchFlatCausal.rootState state d sh
      (fun _ => (family state d sh M).transcript c)) M := by
  constructor
  · intro row col
    change (SwitchFlatCausal.rootColumns state d sh
      (fun _ => (family state d sh M).transcript c)) col row = _
    rw [show SwitchFlatCausal.rootColumns state d sh
      (fun _ => (family state d sh M).transcript c) =
        (fun col row => (state.O.encode M).table row col) from
      family_root state d sh M c]
    rfl
  · exact hclaims

end GordieHowe.Folding.SwitchFlatHonest
