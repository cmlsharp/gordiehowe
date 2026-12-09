-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.AggregateNativeGrids
public import GordieHowe.ProofSystem.Folding.AggregateNativeRows
public import GordieHowe.ProofSystem.Folding.AggregationQROM

@[expose] public section

/-!
# The native one-layer programs as an instance of the aggregation theorem

The sparse corners, ordered packet addresses and public linear sites fix the
relation. Both branches route every GKR pad to the program's constrained
zero cell. Any pair of satisfying assignments therefore supplies the honest
prover's entire witness, without additional pad values from the application.
-/
namespace GordieHowe.Folding.AggregateNativeScheme

open GKR GKRClaims SwitchChain SwitchLink SwitchFlatSchedule
  WalletPairGame AggregationProtocol AggregateNativeRows IOP SPBCS QROM
  AggregationFormat AggregationROM
open scoped Classical NNReal ENNReal

noncomputable def oddNodes : Sumcheck.Nodes GoldilocksExt4 where
  point i := algebraMap (ZMod pGold) GoldilocksExt4 (i.val : ZMod pGold)
  injective := by
    intro i j h
    have fit (u : Fin 3) : u.val < pGold := by rw [pGold_eq]; omega
    have he := congrArg ZMod.val (injective_algebraMap_goldilocksExt4 h)
    exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt (fit i),
      ZMod.val_natCast_of_lt (fit j)] using he)
  zero := by simp
  one := by simp

def binaryNodes : Sumcheck.Nodes GF2_256 where
  point := AggregateNativeGrids.binaryGrid (n := 3) (by decide)
  injective := (AggregateNativeGrids.binaryGrid (n := 3) (by decide)).injective
  zero := rfl
  one := rfl

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ}

structure Branch (O : Oracle K) (b m : ℕ) where
  equations : ℕ
  corners : ℕ
  program : Program K O.code.k equations corners (256*m)
  sites : ℕ
  site : Fin sites → ProjectedQuadratics.Site K (Coordinate O.code.k) b
  depth : ℕ
  positive : 0 < depth
  shapes : ShapeChain K O.code.k depth

variable {O : Oracle K} (U : Branch O b m)

noncomputable abbrev batch := U.program.batch U.sites b U.site

def loc (z : WalletBitEquality.Cell m) : Coordinate O.code.k := U.program.bitCell (packetIndex z)

noncomputable def schedule (nodes : Sumcheck.Nodes K) :
    FieldSchedule O (tagged (batch U) (loc U)) where
  presentation := U.program.taggedNative U.sites b U.site
  nodes := nodes
  pad _ := U.program.zeroPad
  depth := U.depth
  positive := U.positive
  shapes := U.shapes

/-- All literal source corner sums, the pad, Boolean bits, and all original
lane applications of every public linear map. -/
def Literal (w : Coordinate O.code.k → K) : Prop :=
  (∀ i, U.program.literal w (U.program.sourceEquation i) = 0) ∧
  w U.program.zeroPad = 0 ∧
  (∀ i, w (U.program.bitCell i) * (w (U.program.bitCell i) - 1) = 0) ∧
  ∀ a l, ProjectedQuadratics.values (U.site a).output w l =
    (U.site a).op (ProjectedQuadratics.values (U.site a).input w l)

theorem literal_iff (w : Coordinate O.code.k → K) :
    (tagged (batch U) (loc U)).Literal w ↔ Literal U w := by
  have hl := (U.program.taggedNative U.sites b U.site).correct w
  change U.program.rows.source.Satisfied (U.program.rows.inputs.input () w) ↔
    (tagged (batch U) (loc U)).localEquations.Holds w at hl
  rw [satisfied_iff_source_pad_bits] at hl
  change ((tagged (batch U) (loc U)).localEquations.Holds w ∧ _) ↔ _
  rw [← hl]
  unfold Literal
  tauto

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (L : Branch A b m) (R : Branch H b m)

noncomputable def pair : Pair A H b m := ⟨batch L,batch R,loc L,loc R⟩

theorem extracted_iff (w : AggregationVerified.Assignments A H) :
    ((),w) ∈ AggregationVerified.relation (pair L R) ↔
      Literal L (assignment w.1) ∧ Literal R (assignment w.2) ∧
        WalletBitClaims.bits (loc L) w.1 = WalletBitClaims.bits (loc R) w.2 := by
  change ( (tagged (batch L) (loc L)).Literal _ ∧ (tagged (batch R) (loc R)).Literal _ ∧ _) ↔ _
  rw [literal_iff,literal_iff]
  rfl

noncomputable def witness (w : AggregationVerified.Assignments A H) : AggregationHonest.Witness (pair L R) :=
  ⟨w.1,w.2,⟨fun _ _ => 0,fun _ => 0,()⟩,⟨fun _ _ => 0,fun _ => 0,()⟩⟩

omit [Fintype K] [DecidableEq K] in
private theorem zero_pads {k : ℕ} (rows : AggregationFieldEvents.Rows K k)
    (z : rows.source.PadIdx) :
    rows.source.padValues ⟨fun _ _ => 0,fun _ => 0,()⟩ z = 0 := by
  obtain ⟨l,u⟩ := z
  have h : l = ⟨0, by change 0 < 1; decide⟩ := Fin.ext (by
    have hl := l.isLt; change l.val < 1 at hl; change l.val = 0; omega)
  subst l
  rcases u with ⟨_,_⟩ | j
  · rfl
  · fin_cases j
    · rfl
    · rfl
    · exact zero_mul _

theorem valid (w : AggregationVerified.Assignments A H)
    (hw : ((),w) ∈ AggregationVerified.relation (pair L R)) :
    AggregationHonest.Valid (pair L R) (schedule L oddNodes) (schedule R binaryNodes)
      (witness L R w) := by
  obtain ⟨hl,hr,_⟩ := (extracted_iff L R w).mp hw
  refine ⟨hw.1,hw.2.1,hw.2.2,?_,?_⟩
  · funext z
    exact hl.2.1.trans (zero_pads L.program.rows z).symm
  · funext z
    exact hr.2.1.trans (zero_pads R.program.rows z).symm

noncomputable def oddSchedule : FieldSchedule A (Odd (pair L R)) := schedule L oddNodes
noncomputable def binarySchedule : FieldSchedule H (Binary (pair L R)) := schedule R binaryNodes

local notation "P" => pair L R
local notation "𝒜" => oddSchedule L R
local notation "ℋ" => binarySchedule L R

noncomputable def prover (w : AggregationVerified.Assignments A H) :=
  AggregationVerified.honest P 𝒜 ℋ (witness L R w)

theorem ideal_complete :
    CausalCompletenessError (AggregationVerified.relation P) (AggregationModel.model P 𝒜 ℋ).V
      (prover L R) 0 := by
  intro x w hw
  cases x
  exact (AggregationVerified.ideal_complete P 𝒜 ℋ) () (witness L R w) (valid L R w hw)

variable (fits : m*256 < 2^32) {B : ℕ} (x : AggregationContext.Block B)
  (lengths : Option (Fin B → Fin (2^64))) (grant : ℕ)

local notation "C" => config P 𝒜 ℋ fits x lengths grant
local notation "v" => verifierBudget P 𝒜 ℋ
local notation "E" => AggregationCompiled.extractor P 𝒜 ℋ (AggregationVerified.decode A H)

theorem compiled_complete :
    (C).model.CompletenessGuarantees (C).encoder (C).queries (prover L R)
      (AggregationVerified.relation P) 0 :=
  (C).model.completenessGuarantees (ideal_complete L R)

theorem knowledge_rom {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (C).L) (Out 32 grant) (Claim Unit (C).model.NIProof) q) :
    Pr[h ← (Query 32 0 0 (C).L → Out 32 grant) :
      (C).model.Accepts h (adv.output h).stmt (adv.output h).proof ((C).queries (adv.output h).stmt) ∧
      (adv.append ((C).model.expansion (C).queries) v).log h (q+v) ∉
        (C).model.extracts (AggregationVerified.relation P) E (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) (C).model.senc.digestsPerInput (Merges.none AggregationModel.T).nJ
        (AggregationSecurity.error P 𝒜 ℋ) :=
  AggregationVerified.knowledge P 𝒜 ℋ fits x lengths grant adv

theorem knowledge_qrom {SideInfo : Type} {q : ℕ}
    (adv : (C).QROMAdversary (Claim Unit (C).model.NIProof × SideInfo) q) :
    adv.OnlineExtracts ((C).model.toQVerifier (C).queries v) NARG.QROM.compressedSim
      (AggregationVerified.relation P) (NARG.QROM.compressedExt ((C).model.dbExtractBits E)) 0
      (knowledgeError 32 grant v (q+v) (C).model.senc.digestsPerInput (Merges.none AggregationModel.T).nJ
        (maxError (AggregationQROM.roundErrors P 𝒜 ℋ))) :=
  AggregationQROM.knowledge P 𝒜 ℋ fits x lengths grant adv

end GordieHowe.Folding.AggregateNativeScheme
