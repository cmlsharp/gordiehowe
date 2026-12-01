-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Honest.HashVal
public import GordieHoweCerts.Applications.MLDSA44.Honest.Select
public import GordieHoweCerts.Applications.MLDSA44.Frontend.SampleRedraw

@[expose] public section

/-!
# GordieHowe: SampleInBall at the honest values of a native ML-DSA program's domain `H`

The honest stream of a native ML-DSA program's domain `H` (the program's views of the trace) is the
honest stream of `GordieHowe.MLDSA44.PoP.Native` (`GordieHowe.MLDSA44.Native.streamOf`, at domain `H`'s `GordieHowe.MLDSA44.PoP.Native` field data
`GordieHowe.MLDSA44.MldsaHNativeData`), so its candidates select the input's positions (`GordieHowe.MLDSA44.Native.selects_honest`), and
the selection gadget passes at the honest low threshold bits (`SelectFirstTau.complete`); the memory
check passes at the honest memory trace (`SampleInBall.checks_honestCells`). Stated at any
environment reading the honest committed values of domain `H` (`GordieHowe.RealizedProgram.ReadsCells`), so the facts
hold at the source environment of each native program and, read through the renaming, of each
emulated one. The committed cells of SampleInBall are program facts (`MldsaHSelHonest`), decided per
program.
-/

namespace GordieHowe.MLDSA44

open GordieHowe.Bits GordieHowe.Keccak GordieHowe.KeccakTrace

/-- **An honest input of an ML-DSA-44 proof of possession**: a message of at most `32` bytes, its
key, `c̃`, positions and signature (`MLDSA44.PoP.HonestInput`), valid. -/
structure _root_.GordieHowe.MLDSA44.HonestInput where
  /-- The message length. -/
  L : ℕ
  /-- At most `32` bytes. -/
  hL : L ≤ 32
  /-- The input. -/
  y : MLDSA44.PoP.HonestInput 0 L
  /-- The input is valid. -/
  valid : y.Valid

/-- **The honest input of a pair of the paper's relation** `MLDSA44.PoP.relUpTo 32`: the
witness's message length and the honest input `MLDSA44.PoP.HonestInput.ofWitness` of the
statement and the witness, valid by `MLDSA44.PoP.HonestInput.valid_ofWitness`.

Running time: that of `MLDSA44.PoP.HonestInput.ofWitness`. -/
def _root_.GordieHowe.MLDSA44.HonestInput.ofRel (x : MLDSA44.PoP.Statement 0)
    (w : MLDSA44.PoP.VarWitness 32) (h : (x, w) ∈ MLDSA44.PoP.relUpTo 32) : MLDSA44.HonestInput :=
  ⟨w.1, Nat.lt_succ_iff.mp w.1.isLt, MLDSA44.PoP.HonestInput.ofWitness x w.2,
    MLDSA44.PoP.HonestInput.valid_ofWitness h⟩

/-- The honest input of a pair is at the pair's statement. -/
@[simp] theorem _root_.GordieHowe.MLDSA44.HonestInput.ofRel_pk (x : MLDSA44.PoP.Statement 0)
    (w : MLDSA44.PoP.VarWitness 32) (h : (x, w) ∈ MLDSA44.PoP.relUpTo 32) :
    (MLDSA44.HonestInput.ofRel x w h).y.pk = x :=
  rfl

/-- **The program facts of SampleInBall's honest cells** (`MldsaHShuffle` and): the selection's
committed threshold words (`selectThresholdWords`, their bit view `selectThreshold`) and selected
bytes (`selectJ`), and the memory check's committed cells (`memCells`), in domain `H`'s field with
their sizes. Each native program instantiates it from its generated facts. -/
class MldsaHSelHonest (program : RealizedProgram) [N : MldsaNNames program] : Prop where
  /-- The selection's committed cells. -/
  sel_cells : program.isBitsB N.selectThreshold N.selectThresholdWords N.thresholdWordsViewIdx =
      true ∧
    program.privCellB N.selectThresholdWords = true ∧ program.valueField N.selectThreshold = 1 ∧
    program.valueField N.selectThresholdWords = 1 ∧ (program.value N.selectThreshold).size = 1584 ∧
    (program.value N.selectThresholdWords).size = 99 ∧
    (program.value N.selectThresholdWords).type.nodeName = some "GF(2^16)" ∧
    RealizedProgram.IndexMap.size N.thresholdWordsViewIdx = 99 ∧
    (∀ i < 99, N.thresholdWordsViewIdx.entry i = i) ∧ program.privCellB N.selectJ = true ∧
    program.valueField N.selectJ = 1 ∧ (program.value N.selectJ).size = 312
  /-- The memory check's committed cells. -/
  mem_cells : (∀ v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit,
      N.memOrigin],
      program.privCellB v = true ∧ program.valueField v = 1) ∧
    (program.value N.memReadValue).size = 39 ∧ (program.value N.memReadOrigin).size = 234 ∧
    (program.value N.memCEnc).size = 256 ∧ (program.value N.memFinalOrigin).size = 256 ∧
    (program.value N.memUnit).size = 39 ∧ (program.value N.memOrigin).size = 39
  /-- The memory check's committed cells are distinct. -/
  memCells_ne : (N.memReadOrigin : ℕ) ≠ N.memReadValue ∧
    (N.memCEnc : ℕ) ≠ N.memReadValue ∧
    (N.memCEnc : ℕ) ≠ N.memReadOrigin ∧
    (N.memFinalOrigin : ℕ) ≠ N.memReadValue ∧
    (N.memFinalOrigin : ℕ) ≠ N.memReadOrigin ∧
    (N.memFinalOrigin : ℕ) ≠ N.memCEnc ∧
    (N.memUnit : ℕ) ≠ N.memReadValue ∧
    (N.memUnit : ℕ) ≠ N.memReadOrigin ∧
    (N.memUnit : ℕ) ≠ N.memCEnc ∧
    (N.memUnit : ℕ) ≠ N.memFinalOrigin ∧
    (N.memOrigin : ℕ) ≠ N.memReadValue ∧
    (N.memOrigin : ℕ) ≠ N.memReadOrigin ∧
    (N.memOrigin : ℕ) ≠ N.memCEnc ∧
    (N.memOrigin : ℕ) ≠ N.memFinalOrigin ∧
    (N.memOrigin : ℕ) ≠ N.memUnit
  /-- The selection's committed cells are distinct, and none is a memory cell. -/
  selCells_ne : (N.selectThresholdWords : ℕ) ≠ N.selectJ ∧
    ∀ v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit,
        N.memOrigin],
      v ≠ N.selectJ ∧ v ≠ N.selectThresholdWords
  /-- The selection's and the memory check's committed cells are no hash values. -/
  cells_notHash : ¬ IsHashValue (program := program) N.selectJ ∧
    ¬ IsHashValue (program := program) N.selectThresholdWords ∧
    ∀ v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit,
        N.memOrigin],
      ¬ IsHashValue (program := program) v
  /-- Domain `H`'s predicates are `μ`'s rounds, `μ`'s padding, the core's rounds, the selection's
  and the memory check's, in this order. -/
  hPreds_toList : N.hPreds.toList =
    (List.finRange 24).map (N.roundPred 0) ++
    ([N.muPadMonotonePred, N.muPadMaxPred, N.muPadMinPred, N.muPadSuffixPred, N.muPadZerosPred,
      N.muPadOutputPred] : List RealizedProgram.PredId).map RealizedProgram.Id.val ++
    (List.finRange 9).flatMap (fun p => (List.finRange 24).map (N.roundPred p.succ)) ++
    ([N.selectStart, N.selectStep, N.selectRoute, N.memUnitPred, N.memOriginPred, N.memPermutation,
      N.memFresh] : List RealizedProgram.PredId).map RealizedProgram.Id.val
  /-- Domain `H`'s committed word cells other than the rounds' words, by name. -/
  hWordCells_eq : N.hWordCells = [N.w1Words, N.muOutWords, N.selectThresholdWords, N.memReadValue,
    N.memCEnc, N.memFinalOrigin, N.memUnit, N.memOrigin]
  /-- Domain `H`'s committed bit cells, by name. -/
  hBitCells_eq : N.hBitCells = [N.msg, N.msgInMessage, N.selectJ, N.memReadOrigin]
  /-- The memory check's committed cells, by name. -/
  memCells_eq : N.memCells = [N.memReadValue, N.memReadOrigin, N.memCEnc, N.memFinalOrigin,
    N.memUnit, N.memOrigin]

/-- The native program at the ROM parameters has these facts. -/
instance : MldsaHSelHonest Generated.MLDSA44.Native.ROMParams.Program.program where
  sel_cells := Native.ROMParams.HonestWordFacts.sel_cells
  mem_cells := Native.ROMParams.HonestWordFacts.mem_cells
  memCells_ne := Generated.MLDSA44.Native.ROMParams.Names.memCells_ne
  selCells_ne := Generated.MLDSA44.Native.ROMParams.Names.selCells_ne
  cells_notHash := Generated.MLDSA44.Native.ROMParams.Names.cells_notHash
  hPreds_toList := Generated.MLDSA44.Native.ROMParams.Names.hPreds_toList
  hWordCells_eq := Generated.MLDSA44.Native.ROMParams.Names.hWordCells_eq
  hBitCells_eq := Generated.MLDSA44.Native.ROMParams.Names.hBitCells_eq
  memCells_eq := Generated.MLDSA44.Native.ROMParams.Names.memCells_eq

/-- The native program at the ROM parameters draws SampleInBall once. -/
instance : MldsaHCopies Generated.MLDSA44.Native.ROMParams.Program.program := .of_nil rfl

/-- **The nodes of domain `H`'s field** the honest values lie in: the selection subfield and the
packed words lie in the node `GF(2^16)`, and the node `bit` is `{0, 1}`. Facts about the field
interpretation, instantiated for `GF(2^128)` and `GF(2^256)`. -/
class MldsaHNodes (FH : RealizedProgram.FieldInterp) [HField FH] : Prop where
  /-- The selection subfield lies in the node `GF(2^16)`. -/
  node_of_sel : ∀ x ∈ (HField.sel (FH := FH)).E, x ∈ FH.node "GF(2^16)"
  /-- A packed word lies in the node `GF(2^16)`. -/
  pack_mem : ∀ b : Fin (2 ^ 4) → Bool, PackedClaim.pack HField.packing b ∈ FH.node "GF(2^16)"
  /-- The node `bit` is `{0, 1}`. -/
  bit_iff : ∀ x : FH.K, x ∈ FH.node "bit" ↔ x = 0 ∨ x = 1

/-- `GF(2^128)`'s nodes. -/
instance : MldsaHNodes RealizedProgram.gf128 where
  node_of_sel _ h := show _ ∈ RelativePacking.fixedField GF2_128 2 16 from
    (RelativePacking.mem_fixedField_iff_pow).2 (mem_gf2_128Subfield.1 h)
  pack_mem b := show _ ∈ RelativePacking.fixedField GF2_128 2 16 from
    (RelativePacking.mem_fixedField_iff_pow).2 (mem_gf2_128Subfield.1
      (PackedClaim.pack_mem gf2_128PackedBasis b))
  bit_iff x := by
    change x ∈ RealizedProgram.gf2Node "bit" ↔ _
    rw [RealizedProgram.gf2Node, if_neg (by decide), if_pos rfl]
    exact RealizedProgram.mem_fixedField_two_one

/-- `GF(2^256)`'s nodes. -/
instance : MldsaHNodes RealizedProgram.gf256 where
  node_of_sel _ h := show _ ∈ RelativePacking.fixedField GF2_256 2 16 from
    (RelativePacking.mem_fixedField_iff_pow).2 (mem_gf2_256Subfield.1 h)
  pack_mem b := show _ ∈ RelativePacking.fixedField GF2_256 2 16 from
    (RelativePacking.mem_fixedField_iff_pow).2 (mem_gf2_256Subfield.1
      (PackedClaim.pack_mem gf2_256PackedBasis b))
  bit_iff x := by
    change x ∈ RealizedProgram.gf256Node "bit" ↔ _
    rw [RealizedProgram.gf256Node, if_neg (by decide), if_pos rfl]
    exact RealizedProgram.mem_fixedField_two_one_iff

set_option linter.unusedSectionVars false

section Defs

variable {FH : RealizedProgram.FieldInterp} [HField FH] [MldsaHNativeData FH]

variable (FH) in
/-- **`Native`'s honest assignment** of an honest input, at domain `H`'s `Native` field
data (its domain-`H` part is the honest hash trace and selection). -/
-- spec-side
noncomputable abbrev nativeH (i : MLDSA44.HonestInput) :=
  Native.honestAssignment (F := MldsaHNativeData.F FH) (MldsaHNativeData.D (FH := FH)).packing i.y

variable (FH) in
/-- **The honest candidates' naturals**: the candidates of `Native`'s honest stream. -/
-- spec-side
noncomputable def candNat (i : MLDSA44.HonestInput) (k : Fin 264) : ℕ :=
  natOfBits (Native.streamOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i) k)

variable (FH) in
/-- **The honest low threshold bits**, flat: bit `b` of position `k` at `6 k + b`. -/
-- spec-side
noncomputable def lowF (i : MLDSA44.HonestInput) (n : ℕ) : FH.K :=
  if h : n < 1584 then constBit (SelectFirstTau.honestThr 39 (candNat FH i) ⟨n / 6, by omega⟩) (n % 6)
  else 0

variable (FH) in
/-- **The honest selected bytes' bits**, flat: bit `b` of step `t` at `8 t + b`. -/
-- spec-side
def jF (i : MLDSA44.HonestInput) (n : ℕ) : FH.K :=
  if h : n < 312 then constBit (i.y.positions ⟨n / 8, by change n / 8 < 39; omega⟩) (n % 8) else 0

end Defs

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHHonest program] [MldsaHShuffle
    program]
  [MldsaHSelHonest program] {F0 FH : RealizedProgram.FieldInterp} [HField FH] [MldsaHConsts program FH]
  [MldsaHNativeData FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

variable (program F0 FH) in
/-- SampleInBall's step count is the signature's `τ`. -/
theorem samM_τ_eq : (samM program F0 FH).τ = mldsa44.τ := rfl

variable (program F0 FH) in
/-- **The honest signs**: bits `0 … 38` of `Native`'s honest stream, indexed by SampleInBall's
steps. -/
-- spec-side
noncomputable def sgB (i : MLDSA44.HonestInput) (t : Fin (samM program F0 FH).τ) : Bool :=
  decide (Native.signsOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i)
    (Fin.cast (samM_τ_eq program F0 FH) t) = 1)

variable (program F0 FH) in
/-- **The input's positions**, indexed by SampleInBall's steps. -/
-- spec-side
def posN (i : MLDSA44.HonestInput) (t : Fin (samM program F0 FH).τ) : ℕ :=
  i.y.positions (Fin.cast (samM_τ_eq program F0 FH) t)

variable (program F0 FH) in
/-- **The honest memory trace** of SampleInBall's shuffle (`MemoryShuffle.honestWit`) on the
input's positions and the honest signs. -/
-- spec-side
noncomputable def honestMemW (i : MLDSA44.HonestInput) :
    MemoryShuffle.Wit (interp 1).K (samM program F0 FH).N
      (samM program F0 FH).τ :=
  MemoryShuffle.honestWit (samM program F0 FH).field
    (samM program F0 FH).Θ (posN program F0 FH i) (sgB program F0 FH i)

variable (program F0 FH) in
/-- **The honest cells of SampleInBall's memory check**, flat per value (`memCells`): the read
values, the read origins' bits, the final cells, the final origins, the units, the origins. -/
-- spec-side
noncomputable def memF (i : MLDSA44.HonestInput) (v n : ℕ) : (interp 1).K :=
  if v = N.memReadValue then (if h : n < 39 then ((honestMemW program F0 FH i).read ⟨n, h⟩).value
      else 0)
  else if v = N.memReadOrigin then
    (if h : n < 234 then ((honestMemW program F0 FH i).read ⟨n / 6, by change n / 6 < 39; omega⟩).origin ⟨n % 6, by omega⟩ else 0)
  else if v = N.memCEnc then (if h : n < 256 then (honestMemW program F0 FH i).cEnc ⟨n, h⟩ else 0)
  else if v = N.memFinalOrigin then (if h : n < 256 then (honestMemW program F0 FH i).finalOrigin
      ⟨n, h⟩ else 0)
  else if v = N.memUnit then (if h : n < 39 then
      MemoryShuffle.unit (samM program F0 FH).Θ ((honestMemW program F0 FH i).signs ⟨n, h⟩)
      else 0)
  else if v = N.memOrigin then (if h : n < 39 then (samM program F0 FH).originOf
      ((honestMemW program F0 FH i).read ⟨n, h⟩).origin else 0)
  else 0

/-- **The `read_value` source reads its semantic memory trace column.** -/
theorem memF_read_value (i : MLDSA44.HonestInput) (n : Nat) :
    memF program F0 FH i N.memReadValue n =
      (if h : n < 39 then ((honestMemW program F0 FH i).read ⟨n, h⟩).value else 0) := by
  have hne := MldsaHSelHonest.memCells_ne (program := program)
  simp only [memF, hne, ↓reduceIte]

/-- **The `read_origin` source reads its semantic memory trace column.** -/
theorem memF_read_origin (i : MLDSA44.HonestInput) (n : Nat) :
    memF program F0 FH i N.memReadOrigin n =
      (if h : n < 234 then ((honestMemW program F0 FH i).read ⟨n / 6,
          by change n / 6 < 39; omega⟩).origin ⟨n % 6, by omega⟩ else 0) := by
  have hne := MldsaHSelHonest.memCells_ne (program := program)
  simp only [memF, hne, ↓reduceIte]

/-- **The `encoded` source reads its semantic memory trace column.** -/
theorem memF_encoded (i : MLDSA44.HonestInput) (n : Nat) :
    memF program F0 FH i N.memCEnc n =
      (if h : n < 256 then (honestMemW program F0 FH i).cEnc ⟨n, h⟩ else 0) := by
  have hne := MldsaHSelHonest.memCells_ne (program := program)
  simp only [memF, hne, ↓reduceIte]

/-- **The `final_origin` source reads its semantic memory trace column.** -/
theorem memF_final_origin (i : MLDSA44.HonestInput) (n : Nat) :
    memF program F0 FH i N.memFinalOrigin n =
      (if h : n < 256 then (honestMemW program F0 FH i).finalOrigin ⟨n, h⟩ else 0) := by
  have hne := MldsaHSelHonest.memCells_ne (program := program)
  simp only [memF, hne, ↓reduceIte]

/-- **The `unit` source reads its semantic memory trace column.** -/
theorem memF_unit (i : MLDSA44.HonestInput) (n : Nat) :
    memF program F0 FH i N.memUnit n =
      (if h : n < 39 then MemoryShuffle.unit (samM program F0 FH).Θ ((honestMemW program F0 FH
          i).signs ⟨n, h⟩) else 0) := by
  have hne := MldsaHSelHonest.memCells_ne (program := program)
  simp only [memF, hne, ↓reduceIte]

/-- **The `origin` source reads its semantic memory trace column.** -/
theorem memF_origin (i : MLDSA44.HonestInput) (n : Nat) :
    memF program F0 FH i N.memOrigin n =
      (if h : n < 39 then (samM program F0 FH).originOf ((honestMemW program F0 FH i).read ⟨n,
          h⟩).origin else 0) := by
  have hne := MldsaHSelHonest.memCells_ne (program := program)
  simp only [memF, hne, ↓reduceIte]


/-- The honest trace's final cells encode the shuffle (`MemoryShuffle.memoryTrace_cell_eq_shuffle`). -/
theorem honestWit_cEnc {K : Type*} [Field K] [DecidableEq K] [CharP K 2] {S N τ : ℕ}
    (F : SelectionField K S) (Θ : MemoryShuffle.Theta K) (pos : Fin τ → ℕ) (sg : Fin τ → Bool)
    (k : Fin N) :
    (MemoryShuffle.honestWit (N := N) F Θ pos sg).cEnc k =
      MemoryShuffle.encode Θ (MemoryShuffle.shuffle N τ pos sg k) :=
  MemoryShuffle.memoryTrace_cell_eq_shuffle Θ pos sg k

section Agree

variable {i : MLDSA44.HonestInput} {e : program.Env interp} {val : program.Valuation interp}
  (hr : program.ReadsCells 1 e val)
  (hh : ∀ v, IsHashValue (program := program) v → val v = hashVal (program := program) (F0 := F0)
      (FH := FH) i.y v)

set_option hygiene false in
local notation "RD" => program.reader e

include hr hh

/-- **The honest candidates are `Native`'s honest stream's.** -/
theorem candBits_honest (k : Fin 264) (b : Fin 8) :
    candBits RD k b = Native.streamOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i) k b := by
  have hk := k.isLt
  have hb := b.isLt
  have hs := sibBits_honest hr hh ⟨8 * (8 + k) + b, by omega⟩
  unfold candBits HashCircuit.candidates sibByte Falcon512.HashCircuit.byteWires
  rw [hs]
  unfold Native.streamOf HashCircuit.candidates Native.sibBytes nativeH
  rw [Native.honestAssignment, sibOut_honest_bit i.y i.hL ⟨8 + k, by change _ < 272; omega⟩ b]
  simp only
  by_cases h136 : 8 + (k : ℕ) < 136
  · rw [if_pos (show 8 * (8 + (k : ℕ)) + b < 1088 by omega), if_pos h136,
      show (8 * (8 + (k : ℕ)) + b) % 1088 = 8 * ((8 + (k : ℕ)) % 136) + b by omega]
  · rw [if_neg (show ¬ (8 * (8 + (k : ℕ)) + b < 1088) by omega), if_neg h136,
      show (8 * (8 + (k : ℕ)) + b) % 1088 = 8 * ((8 + (k : ℕ)) % 136) + b by omega]

/-- **SampleInBall's selection gadget passes at honest values at every challenge value** `δ`: the
hash values, the selected bytes the input's positions (`jF`) and the threshold words the honest low
threshold bits packed (`lowF`). -/
theorem run_honest
    (h557 : ∀ v, v = N.selectJ → ∀ n < 312, RealizedProgram.castElt (b := 1) (val v n) = jF FH i n)
    (h558 : ∀ v, v = N.selectThresholdWords → ∀ w < 99, RealizedProgram.castElt (b := 1) (val v w) =
      packWord (FH := FH) (lowF FH i) w)
    (δ : (interp 1).K) :
    SelectFirstTau.run selF 39 (candBits RD) (jBits RD) (lowThr RD) δ = true := by
  obtain ⟨hb9, hp8, hf9, hf8, hs9, hs8, hn8, hsel, he, hp7, hf7, hs7⟩ := MldsaHSelHonest.sel_cells (program := program)
  have hc : candBits RD = Native.streamOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i) :=
    funext fun k => funext fun b => candBits_honest hr hh k b
  have hj : jBits RD = (nativeH FH i).j := by
    funext t b
    have ht := t.isLt
    have hb := b.isLt
    unfold jBits
    rw [RealizedProgram.evalE_leaf, hr hp7 hf7 (by rw [hs7]; omega),
      h557 _ rfl _ (by omega)]
    unfold jF
    rw [dif_pos (by omega)]
    change constBit _ _ = constBit _ _
    congr 2
    · exact Fin.ext (show (8 * (t : ℕ) + b) / 8 = t by omega)
    · omega
  have hlow : lowThr RD = SelectFirstTau.honestLow 39 fun k => natOfBits (candBits RD k) := by
    funext k b
    have hk := k.isLt
    have hb : (b : ℕ) < 6 := b.isLt
    unfold lowThr
    have hbool : ∀ n, lowF FH i n = 0 ∨ lowF FH i n = 1 := fun n => by
      unfold lowF
      split_ifs
      · exact constBit_bool _ _
      · exact Or.inl rfl
    rw [evalE_bitview hr hbool hb9 hp8 hf9 hf8 (by rw [hs9]) hs8 hn8 hsel he
      (fun w hw =>
          by
          rw [← RealizedProgram.castElt_castElt_of_eq (I := interp) hf8 (val N.selectThresholdWords
            w)]; exact congrArg _ (h558 _ rfl w hw)) (by omega)]
    unfold lowF SelectFirstTau.honestLow
    rw [dif_pos (by omega)]
    rw [hc]
    congr 2
    · exact Fin.ext (show (6 * (k : ℕ) + b) / 6 = k by omega)
    · omega
  have hsel' := Native.selects_honest (MldsaHNativeData.D (FH := FH)) i.valid
  rw [hlow]
  refine SelectFirstTau.complete selF (by norm_num) (by decide) (fun k => ?_) (fun t => ?_) ?_ δ
  · rw [hc]
    exact hsel'.streamBool k
  · rw [hj]
    exact hsel'.outBool t
  · rw [hc, hj]
    exact hsel'.first

/-- **The selected positions' fingerprint check passes at honest values at every challenge value**
`δ` (`run_honest`). -/
theorem fingerprintOk_honest
    (h557 : ∀ v, v = N.selectJ → ∀ n < 312, RealizedProgram.castElt (b := 1) (val v n) = jF FH i n)
    (h558 : ∀ v, v = N.selectThresholdWords → ∀ w < 99, RealizedProgram.castElt (b := 1) (val v w) =
      packWord (FH := FH) (lowF FH i) w)
    (δ : (interp 1).K) :
    SelectFirstTau.fingerprintOk selF 39 (candBits RD) (jBits RD) (thrBits RD) δ = true := by
  have h := run_honest hr hh h557 h558 δ
  have hthr : (fun k => SelectFirstTau.decode 39 (lowThr RD k)) = thrBits RD :=
    funext fun k => (thrBits_eq _ k).symm
  unfold SelectFirstTau.run at h
  simp only [hthr, Bool.and_eq_true] at h
  exact h.1.2

/-- **SampleInBall's selection predicates hold at honest values** (`run_honest`). -/
theorem select_holds_honest
    (h557 : ∀ v, v = N.selectJ → ∀ n < 312, RealizedProgram.castElt (b := 1) (val v n) = jF FH i n)
    (h558 : ∀ v, v = N.selectThresholdWords → ∀ w < 99, RealizedProgram.castElt (b := 1) (val v w) =
      packWord (FH := FH) (lowF FH i) w)
    {q : RealizedProgram.PredId} (hq : q ∈ [N.selectStart, N.selectStep, N.selectRoute]) :
    program.HoldsWith RD (program.predicate q).body :=
  select_holds_of_run _ (run_honest hr hh h557 h558 _) hq

/-- **The honest signs are `Native`'s honest stream's.** -/
theorem signsH_honest (t : Fin 39) :
    signsH RD t = Native.signsOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i) t := by
  have ht : (t : ℕ) < 39 := t.isLt
  have hs := sibBits_honest hr hh ⟨8 * ((t : ℕ) / 8) + (t : ℕ) % 8, by omega⟩
  unfold signsH HashCircuit.signWires sibByte Falcon512.HashCircuit.byteWires
  rw [hs]
  unfold Native.signsOf HashCircuit.signWires Native.sibBytes nativeH
  rw [Native.honestAssignment, sibOut_honest_bit i.y i.hL ⟨(t : ℕ) / 8, by change _ < 272; omega⟩
    ⟨(t : ℕ) % 8, by omega⟩]
  simp only
  rw [if_pos (show 8 * ((t : ℕ) / 8) + (t : ℕ) % 8 < 1088 by omega),
    if_pos (show (t : ℕ) / 8 < 136 by omega),
    show (8 * ((t : ℕ) / 8) + (t : ℕ) % 8) % 1088 = 8 * ((t : ℕ) / 8 % 136) + (t : ℕ) % 8 by omega]

/-- **SampleInBall's memory check passes at honest values at every challenge value** `δ`
(`SampleInBall.Checks`): the hash values, the selected bytes, and the memory cells the honest
trace's (`memF`). -/
theorem checks_honest (h557 : ∀ v, v = N.selectJ → ∀ n < 312, RealizedProgram.castElt (b := 1)
    (val v n) = jF FH i n)
    (hm : ∀ v, v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit,
        N.memOrigin] → ∀ n < (program.value v).size,
      RealizedProgram.castElt (b := 1) (val v n) = memF program F0 FH i v n)
    (δ : (interp 1).K) :
    (samM program F0 FH).Checks (samLowered e) δ := by
  obtain ⟨hcell, h1, h2, h3, h4, h5, h6⟩ := MldsaHSelHonest.mem_cells (program := program)
  obtain ⟨-, -, -, -, -, -, -, -, -, hp7, hf7, hs7⟩ := MldsaHSelHonest.sel_cells (program := program)
  have rd : ∀ v, v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit,
      N.memOrigin] → ∀ n < (program.value v).size,
      program.evalE RD 1 (.leaf v) n = memF program F0 FH i v n := fun v hv n hn => by
    rw [RealizedProgram.evalE_leaf, hr (hcell v hv).1 (hcell v hv).2 hn]
    exact hm v hv n hn
  have hjb : ∀ (t : Fin 39) (b : Fin 8), jBits RD t b = constBit (i.y.positions t) b := by
    intro t b
    have ht := t.isLt
    have hb := b.isLt
    unfold jBits
    rw [RealizedProgram.evalE_leaf, hr hp7 hf7 (by rw [hs7]; omega),
      h557 _ rfl _ (by omega)]
    unfold jF
    rw [dif_pos (by omega)]
    congr 2
    · exact Fin.ext (show (8 * (t : ℕ) + b) / 8 = t by omega)
    · omega
  have hlt := fun t => (MLDSA44.acceptedCandidates_le mldsa44 i.valid.positions t)
  have hpos : ∀ t : Fin 39, natOfBits (jBits RD t) = i.y.positions t := fun t => by
    rw [show jBits RD t = fun b : Fin 8 => constBit (K := (interp 1).K) (i.y.positions t) b from
      funext (hjb t),
      natOfBits_constBit, Nat.mod_eq_of_lt]
    have ha := hlt t
    have hb : (t : ℕ) < 39 := t.isLt
    change i.y.positions t ≤ 256 - 39 + (t : ℕ) at ha
    change i.y.positions t < 256
    omega
  have hsgb : ∀ t : Fin 39, Native.signsOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i) t = 0 ∨
      Native.signsOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i) t = 1 := fun t =>
    (Native.hashConstraints_honest (MldsaHNativeData.D (FH := FH)).packing i.y).sibOut_allBool _ _
  have hsg : ∀ t : Fin (samM program F0 FH).τ,
      (samM program F0 FH).signs e t =
        if sgB program F0 FH i t then 1 else 0 := fun t => by
    rw [samM_signs]
    change signsH RD (Fin.cast (samM_τ_eq program F0 FH) t) = _
    rw [signsH_honest hr hh (Fin.cast (samM_τ_eq program F0 FH) t), sgB]
    have key : ∀ z : (interp 1).K, (z = 0 ∨ z = 1) → z = if decide (z = 1) = true then 1 else 0 := by
      intro z hz
      rcases hz with rfl | rfl
      · simp
      · simp
    exact key _ (hsgb (Fin.cast (samM_τ_eq program F0 FH) t))
  have hB : SampleInBall.signBoolsOf
      ((samM program F0 FH).signs e) =
      sgB program F0 FH i := by
    funext t
    unfold SampleInBall.signBoolsOf
    rw [hsg t]
    cases sgB program F0 FH i t <;> simp
  have hP : (fun t => natOfBits
      ((samM program F0 FH).positions e t)) =
      posN program F0 FH i := by
    funext t
    rw [samM_positions]
    exact hpos (Fin.cast (samM_τ_eq program F0 FH) t)
  have hTr : (samM program F0 FH).honestTrace
      e = honestMemW program F0 FH i := by
    unfold SampleInBall.honestTrace honestMemW SampleInBall.signBools
    rw [hP, hB]
  have hL : samLowered e =
      (samM program F0 FH).honestCells e := by
    unfold samLowered SampleInBall.honestCells
    rw [hTr, SampleInBall.Lowered.mk.injEq]
    refine ⟨rfl, funext fun t => ?_, funext fun t => funext fun b => ?_, funext fun k => ?_,
      funext fun k => ?_, funext fun t => ?_, funext fun t => ?_⟩
    · have ht : (t : ℕ) < 39 := t.isLt
      rw [rd N.memReadValue (by simp) t (by rw [h1]; exact ht), memF_read_value, dif_pos ht]
    · have ht : (t : ℕ) < 39 := t.isLt
      have hb : (b : ℕ) < 6 := b.isLt
      rw [rd N.memReadOrigin (by simp) _ (by rw [h2]; omega), memF_read_origin, dif_pos (by omega)]
      have e1 : (⟨(6 * (t : ℕ) + b) / 6, by change _ < 39; omega⟩ : Fin (samM program F0 FH).τ) = t := Fin.ext (by simp only; omega)
      have e2 : (⟨(6 * (t : ℕ) + b) % 6, by omega⟩ : Fin 6) = b := Fin.ext (by simp only; omega)
      rw [e1, e2]
    · have hk : (k : ℕ) < 256 := k.isLt
      rw [rd N.memCEnc (by simp) k (by rw [h3]; exact hk), memF_encoded, dif_pos hk]
    · have hk : (k : ℕ) < 256 := k.isLt
      rw [rd N.memFinalOrigin (by simp) k (by rw [h4]; exact hk), memF_final_origin, dif_pos hk]
    · have ht : (t : ℕ) < 39 := t.isLt
      rw [rd N.memUnit (by simp) t (by rw [h5]; exact ht), memF_unit, dif_pos ht]
      change _ = MemoryShuffle.unit _
        ((samM program F0 FH).signs e t)
      rw [hsg t]
      rfl
    · have ht : (t : ℕ) < 39 := t.isLt
      rw [rd N.memOrigin (by simp) t (by rw [h6]; exact ht), memF_origin, dif_pos ht]
  have hpz : SampleInBall.Positioned 256
      ((samM program F0 FH).positions e)
      ((samM program F0 FH).signs e) := by
    refine ⟨fun t b => ?_, fun t => ?_, fun t => ?_⟩
    · rw [samM_positions, hjb t b]
      exact constBit_bool _ _
    · rw [samM_positions, hpos t]
      exact hlt t
    · rw [hsg t]
      cases sgB program F0 FH i t
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hS : (samM program F0 FH).HonestShuffles
      e := by
    refine ⟨hpz, fun k => ?_⟩
    have hd := decodeRow (program := program) (F0 := F0) (FH := FH)
      e k
    rw [samLowered_base] at hd
    have hk : (k : ℕ) < 256 := k.isLt
    have hce : (samLowered e).cEnc k = (honestMemW program F0 FH i).cEnc k := by
      rw [samLowered_cEnc, rd N.memCEnc (by simp) k (by rw [h3]; exact hk), memF_encoded, dif_pos
          hk]
    have hsh : (samM program F0 FH).shuffle e =
        MemoryShuffle.shuffle _ _ (posN program F0 FH i) (sgB program F0 FH i) := by
      unfold SampleInBall.shuffle SampleInBall.shuffleOf
      rw [hP, hB]
    rw [hd, hce, honestMemW, honestWit_cEnc, hsh]
  rw [hL]
  exact SampleInBall.checks_honestCells _ hS δ

/-- **SampleInBall's memory check predicates hold at honest values** (`checks_honest`). -/
theorem mem_holds_honest (h557 : ∀ v, v = N.selectJ → ∀ n < 312, RealizedProgram.castElt (b := 1)
    (val v n) = jF FH i n)
    (hm : ∀ v, v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit,
        N.memOrigin] → ∀ n < (program.value v).size,
      RealizedProgram.castElt (b := 1) (val v n) = memF program F0 FH i v n)
    {q : RealizedProgram.PredId} (hq : q ∈ [N.memUnitPred, N.memOriginPred, N.memPermutation,
        N.memFresh]) :
    program.HoldsWith RD (program.predicate q).body := by
  obtain ⟨hcell, -, h2, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  refine mem_holds_of_checks (program := program) (F0 := F0) (FH := FH)
    e (checks_honest hr hh h557 hm _) (fun t ht b hb => ?_) hq
  have hv : (N.memReadOrigin : ℕ) ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc,
      N.memFinalOrigin, N.memUnit, N.memOrigin] := by simp
  have hn : t * 6 + b < (program.value N.memReadOrigin).size := by rw [h2]; omega
  rw [RealizedProgram.evalE_leaf, hr (hcell _ hv).1 (hcell _ hv).2 hn, hm _ hv _ hn,
    memF_read_origin, dif_pos (by omega)]
  exact constBit_bool _ _

end Agree

/-! ## The honest committed values of domain `H` -/

variable (program F0 FH) in
/-- **The honest committed values of domain `H`** on an honest input: the hash's inputs
(`hashVal`), the selected bytes' bits (`selectJ`), the threshold words (`selectThresholdWords`) and
the
memory cells (`memCells`); `0` elsewhere.

Running time: a prover computing these values would take the time of `hashVal` (ten Keccak-f
permutations) and of SampleInBall's honest memory trace (`39` steps over `256` cells).
This running time is argued here, not proved in Lean. -/
-- spec-side
noncomputable def hVal (i : MLDSA44.HonestInput) (v j : ℕ) : (interp (program.valueField v)).K :=
  if IsHashValue (program := program) v then hashVal (program := program) (F0 := F0) (FH := FH) i.y
      v j
  else if v = N.selectJ then RealizedProgram.castElt (a := 1) (jF FH i j)
  else if v = N.selectThresholdWords then RealizedProgram.castElt (a := 1) (packWord (FH := FH)
      (lowF FH i) j)
  else if v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit,
      N.memOrigin] then RealizedProgram.castElt (a := 1) (memF program F0 FH i v j)
  else 0

section HVal

variable (i : MLDSA44.HonestInput)

theorem hVal_hash : ∀ v, IsHashValue (program := program) v →
    hVal program F0 FH i v = hashVal (program := program) (F0 := F0) (FH := FH) i.y v :=
  fun v hv => funext fun j => by
    unfold hVal
    rw [if_pos hv]

/-- **The selected bytes' honest values** are the input's positions' bits (`jF`). -/
theorem hVal_selectJ : ∀ v, v = N.selectJ → ∀ n,
    RealizedProgram.castElt (b := 1) (hVal program F0 FH i v n) = jF FH i n := by
  rintro v rfl n
  obtain ⟨nJ, -, -⟩ := MldsaHSelHonest.cells_notHash (program := program)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfJ, -⟩ := MldsaHSelHonest.sel_cells (program := program)
  unfold hVal
  rw [if_neg nJ, if_pos rfl]
  exact RealizedProgram.castElt_castElt_of_eq hfJ.symm _

/-- **The threshold words' honest values** pack the honest low threshold bits (`lowF`). -/
theorem hVal_selectThresholdWords : ∀ v, v = N.selectThresholdWords → ∀ w,
    RealizedProgram.castElt (b := 1) (hVal program F0 FH i v w) = packWord (FH := FH) (lowF FH i) w
        := by
  rintro v rfl w
  obtain ⟨-, nW, -⟩ := MldsaHSelHonest.cells_notHash (program := program)
  obtain ⟨hWJ, -⟩ := MldsaHSelHonest.selCells_ne (program := program)
  obtain ⟨-, -, -, hfW, -⟩ := MldsaHSelHonest.sel_cells (program := program)
  unfold hVal
  rw [if_neg nW, if_neg hWJ, if_pos rfl, RealizedProgram.castElt_castElt_of_eq hfW.symm]

/-- **The memory cells' honest values** are the honest memory trace's (`memF`). -/
theorem hVal_mem : ∀ v, v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin,
    N.memUnit, N.memOrigin] → ∀ n,
    RealizedProgram.castElt (b := 1) (hVal program F0 FH i v n) = memF program F0 FH i v n := by
  intro v hv n
  obtain ⟨-, -, nm⟩ := MldsaHSelHonest.cells_notHash (program := program)
  obtain ⟨-, hsel⟩ := MldsaHSelHonest.selCells_ne (program := program)
  obtain ⟨hcell, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  obtain ⟨-, hf⟩ := hcell v hv
  obtain ⟨hJ, hW⟩ := hsel v hv
  unfold hVal
  rw [if_neg (nm v hv), if_neg hJ, if_neg hW, if_pos hv, RealizedProgram.castElt_castElt_of_eq
      hf.symm]

end HVal

/-! ## The honest values of domain `H` in their nodes -/

/-- A bit lies in every subfield. -/
theorem bit_mem_subfield {K : Type*} [Field K] {E : Subfield K} {x : K} (h : x = 0 ∨ x = 1) :
    x ∈ E := by
  rcases h with rfl | rfl
  · exact E.zero_mem
  · exact E.one_mem

section Nodes

variable [MldsaHNodes FH] (i : MLDSA44.HonestInput)

theorem mem_castElt_of_eqH {a b : ℕ} (h : a = b) {S : String} {z : (interp a).K}
    (hz : z ∈ (interp a).node S) : (RealizedProgram.castElt z : (interp b).K) ∈ (interp b).node S := by
  subst h
  rwa [RealizedProgram.castElt_self]

/-- **SampleInBall's honest memory cells lie in `GF(2^16)`.** -/
theorem memF_mem {v : ℕ} (n : ℕ) (hv : v ∈ [(N.memReadValue : ℕ), N.memCEnc, N.memFinalOrigin,
    N.memUnit, N.memOrigin]) :
    memF program F0 FH i v n ∈ (interp 1).node "GF(2^16)" := by
  have hθ := (samM program F0 FH).θ_mem
  have zero : (0 : (interp 1).K) ∈ (interp 1).node "GF(2^16)" := zero_mem _
  have sel : ∀ z ∈ (samM program F0 FH).field.E, z ∈ (interp 1).node "GF(2^16)" := by
    rw [samM_field]
    exact MldsaHNodes.node_of_sel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [memF_read_value]
    split_ifs
    · exact sel _ (MemoryShuffle.honestWit_read_value_mem _ _ _ _ hθ _)
    · exact zero
  · rw [memF_encoded]
    split_ifs
    · exact sel _ (MemoryShuffle.honestWit_cEnc_mem _ _ _ _ hθ _)
    · exact zero
  · rw [memF_final_origin]
    split_ifs
    · exact sel _ (MemoryShuffle.honestWit_finalOrigin_mem _ _ _ _ _)
    · exact zero
  · rw [memF_unit]
    split_ifs
    · refine sel _ ?_
      unfold MemoryShuffle.unit
      refine Subfield.add_mem _ (Subfield.one_mem _) (Subfield.mul_mem _
        (Subfield.add_mem _ hθ (Subfield.one_mem _)) ?_)
      change (if sgB program F0 FH i _ then 1 else 0) ∈ _
      split_ifs
      · exact Subfield.one_mem _
      · exact Subfield.zero_mem _
    · exact zero
  · rw [memF_origin]
    split_ifs
    · refine sel _ ?_
      unfold SampleInBall.originOf SelectionField.embedBits
      refine Subfield.sum_mem _ fun k _ => Subfield.mul_mem _ ?_ (SelectionField.e_mem _ _)
      exact bit_mem_subfield (constBit_bool _ _)
    · exact zero

/-- **The honest values of domain `H` read as words lie in `GF(2^16)`**: the trace words, `w1`'s
and `μ`'s words, the threshold words and the memory cells. -/
theorem hVal_mem_gf16 {v : ℕ} (hf : program.valueField v = 1)
    (hv : (N.wordsOwner? v).isSome ∨ v ∈ N.hWordCells.map RealizedProgram.Id.val) (j : ℕ) :
    hVal program F0 FH i v j ∈ (interp (program.valueField v)).node "GF(2^16)" := by
  rw [MldsaHSelHonest.hWordCells_eq (program := program)] at hv
  obtain ⟨-, nW, nm⟩ := MldsaHSelHonest.cells_notHash (program := program)
  obtain ⟨hWJ, hsel⟩ := MldsaHSelHonest.selCells_ne (program := program)
  obtain ⟨-, wMsg, wFlags, wW1, wMu⟩ := MldsaHHonest.wordsOwner_checks (program := program)
  have pack := MldsaHNodes.pack_mem (FH := FH)
  rcases hv with hw | hw
  · have hH : IsHashValue (program := program) v := Or.inr (Or.inr (Or.inr (Or.inr hw)))
    rw [hVal_hash i v hH]
    have hne : v ≠ N.msg ∧ v ≠ N.msgInMessage ∧ v ≠ N.w1Words ∧ v ≠ N.muOutWords := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [wMsg, wFlags, wW1, wMu] at hw
    unfold hashVal
    rw [if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2.1, if_neg hne.2.2.2]
    split
    · exact mem_castElt_of_eqH (a := 1) hf.symm (pack _)
    · exact zero_mem _
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | hm
    · rw [hVal_hash i _ (Or.inr (Or.inr (Or.inl rfl))), hashVal_w1]
      exact mem_castElt_of_eqH (a := 1) hf.symm (pack _)
    · rw [hVal_hash i _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hashVal_mu]
      exact mem_castElt_of_eqH (a := 1) hf.symm (pack _)
    · unfold hVal
      rw [if_neg nW, if_neg hWJ, if_pos rfl]
      exact mem_castElt_of_eqH (a := 1) hf.symm (pack _)
    · have hm' : v ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit,
          N.memOrigin] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hm with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      unfold hVal
      rw [if_neg (nm v hm'), if_neg (hsel v hm').1, if_neg (hsel v hm').2, if_pos hm']
      exact mem_castElt_of_eqH (a := 1) hf.symm (memF_mem i j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hm))

/-- **The honest values of domain `H` read as bits lie in the node `bit`**: the buffer, the flags,
the selected bytes' bits and the read origins' bits. -/
theorem hVal_mem_bit {v : ℕ} (hf : program.valueField v = 1)
    (hv : v ∈ N.hBitCells.map RealizedProgram.Id.val) (j : ℕ) :
    hVal program F0 FH i v j ∈ (interp (program.valueField v)).node "bit" := by
  rw [MldsaHSelHonest.hBitCells_eq (program := program)] at hv
  obtain ⟨nJ, -, nm⟩ := MldsaHSelHonest.cells_notHash (program := program)
  obtain ⟨-, hsel⟩ := MldsaHSelHonest.selCells_ne (program := program)
  have bit : ∀ z : (interp 1).K, z = 0 ∨ z = 1 → z ∈ (interp 1).node "bit" :=
    fun z h => (MldsaHNodes.bit_iff (FH := FH) z).2 h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [hVal_hash i _ (Or.inl rfl), hashVal_buffer]
    exact mem_castElt_of_eqH (a := 1) hf.symm (bit _ ((honestData_bool i.y).buf j))
  · rw [hVal_hash i _ (Or.inr (Or.inl rfl)), hashVal_flags]
    refine mem_castElt_of_eqH (a := 1) hf.symm (bit _ ?_)
    unfold flagNat
    split_ifs
    · exact Or.inr Nat.cast_one
    · exact Or.inl Nat.cast_zero
  · unfold hVal
    rw [if_neg nJ, if_pos rfl]
    refine mem_castElt_of_eqH (a := 1) hf.symm (bit _ ?_)
    unfold jF
    split_ifs
    · exact constBit_bool _ _
    · exact Or.inl rfl
  · have hm : (N.memReadOrigin : ℕ) ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc,
        N.memFinalOrigin, N.memUnit, N.memOrigin] := by simp
    unfold hVal
    rw [if_neg (nm _ hm), if_neg (hsel _ hm).1, if_neg (hsel _ hm).2, if_pos hm]
    refine mem_castElt_of_eqH (a := 1) hf.symm (bit _ ?_)
    rw [memF_read_origin]
    split_ifs
    · exact constBit_bool _ _
    · exact Or.inl rfl

end Nodes

/-! ## Domain `H`'s predicates at the honest values -/

section Holds

variable (i : MLDSA44.HonestInput) {e : program.Env interp} (hr : program.ReadsCells 1 e (hVal program F0 FH i))
  (htr : ∀ j < 512, (RealizedProgram.castElt (b := 1) (e.stmt N.tr j) : (interp 1).K) =
    (honestData (K := FH.K) i.y).tr j)

include hr htr

omit htr in
/-- **SampleInBall's predicates hold** at the honest values: the selection's and the memory
check's. -/
theorem sample_holds {q : RealizedProgram.PredId} (hq : q ∈ [N.selectStart, N.selectStep,
    N.selectRoute, N.memUnitPred, N.memOriginPred, N.memPermutation, N.memFresh]) :
    program.HoldsWith (program.reader e) (program.predicate q).body := by
  have hh := hVal_hash (program := program) (F0 := F0) (FH := FH) i
  by_cases hs : q ∈ [N.selectStart, N.selectStep, N.selectRoute]
  · exact select_holds_honest hr hh (fun v hv n _ => hVal_selectJ i v hv n)
      (fun v hv w _ => hVal_selectThresholdWords i v hv w) hs
  · have hm : q ∈ [N.memUnitPred, N.memOriginPred, N.memPermutation, N.memFresh] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hs ⊢
      tauto
    exact mem_holds_honest hr hh (fun v hv n _ => hVal_selectJ i v hv n)
      (fun v hv n _ => hVal_mem i v hv n) hm

omit htr in
/-- **The second SampleInBall draw's predicates hold** at the honest values (`MldsaHCopies`): a
route by `fingerprintOk_honest`, a memory check by `checks_honest`, each at its value. -/
theorem copies_holds [MldsaHCopies program] {q : RealizedProgram.PredId}
    (hq : q ∈ N.secondDrawPreds) :
    program.HoldsWith (program.reader e) (program.predicate q).body := by
  have hh := hVal_hash (program := program) (F0 := F0) (FH := FH) i
  have h557 := fun v hv n (_ : n < 312) =>
    hVal_selectJ (program := program) (F0 := F0) (FH := FH) i v hv n
  rcases MldsaHCopies.copy_body q hq with ⟨v, hb⟩ | ⟨v, hb⟩
  · exact selectRoute_of e hb (fingerprintOk_honest hr hh h557
      (fun v hv w _ => hVal_selectThresholdWords i v hv w) _)
  · exact memPermutation_of e hb
      (checks_honest hr hh h557 (fun v hv n _ => hVal_mem i v hv n) _).perm

/-- **Domain `H`'s predicates hold** at the honest values: the hash's rounds, `μ`'s padding and
SampleInBall's. -/
theorem hPreds_holds {q : ℕ} (h1 : (N.hPreds.lo : ℕ) ≤ q) (h2 : q ≤ N.hPreds.hi) :
    program.HoldsWith (program.reader e) (program.predicate q).body := by
  have hh := hVal_hash (program := program) (F0 := F0) (FH := FH) i
  have hq : q ∈ N.hPreds.toList := RealizedProgram.IdRange.mem_toList.2 ⟨h1, h2⟩
  rw [MldsaHSelHonest.hPreds_toList] at hq
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hq
  rcases hq with ((⟨t, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨p, t, rfl⟩) | ⟨a, ha, rfl⟩
  · exact rounds_holds_honest hr hh htr 0 t
  · exact pad_holds_hashVal hr hh i.hL htr ha
  · exact rounds_holds_honest hr hh htr p.succ t
  · exact sample_holds i hr ha

end Holds

/-! ## Domain `H`'s crossing operand at the honest values -/

section Crossing

variable (i : MLDSA44.HonestInput)

/-- **The honest shuffle is the challenge**: SampleInBall's shuffle on the input's positions and
the honest signs. -/
theorem shuffle_honest (k : Fin 256) :
    MemoryShuffle.shuffle 256 (samM program F0 FH).τ (posN program F0 FH i) (sgB program F0 FH i) k =
      i.y.c k := by
  have hy := i.valid
  have hsign : SampleInBall.signBoolsOf
      (Native.signsOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i)) =
      fun s : Fin mldsa44.τ => MLDSA44.sampleInBallSign (MLDSA44.PoP.stream i.y.ctilde) s := by
    rw [Native.signsOf, Native.signBoolsOf_signWires
      (out := Native.sibBytes (MldsaHNativeData.D (FH := FH)) (nativeH FH i))
      ((Native.hashConstraints_honest (MldsaHNativeData.D (FH := FH)).packing i.y).sibOut_allBool),
      Native.sibStream_honest (MldsaHNativeData.D (FH := FH)) hy]
  have hsh : SampleInBall.shuffleOf 256 (nativeH FH i).j
      (Native.signsOf (MldsaHNativeData.D (FH := FH)) (nativeH FH i)) = i.y.c := by
    rw [SampleInBall.shuffleOf, hsign,
      funext (Native.natOfBits_positions (D := MldsaHNativeData.D (FH := FH)) hy)]
    rfl
  have hk := congrFun hsh k
  rw [← hk]
  unfold SampleInBall.shuffleOf
  congr 1
  funext t
  exact (Native.natOfBits_positions (D := MldsaHNativeData.D (FH := FH)) hy
    (Fin.cast (samM_τ_eq program F0 FH) t)).symm

/-- The challenge's degree is `256`. -/
theorem cdeg : (256 : ℕ) = mldsa44.N := rfl

/-- **The final cells encode the challenge** at the honest memory trace. -/
theorem honestMemW_cEnc (k : ℕ) (hk : k < 256) :
    (honestMemW program F0 FH i).cEnc ⟨k, hk⟩ =
      MemoryShuffle.encode (samM program F0 FH).Θ (i.y.c (Fin.cast cdeg ⟨k, hk⟩)) := by
  have h1 := honestWit_cEnc (samM program F0 FH).field (samM program F0 FH).Θ
    (posN program F0 FH i) (sgB program F0 FH i) (⟨k, hk⟩ : Fin (samM program F0 FH).N)
  have h2 := shuffle_honest (program := program) (F0 := F0) (FH := FH) i ⟨k, hk⟩
  exact h1.trans (congrArg _ h2)

/-- **H's decoded challenge** is `decodeTernary` of the final cell (`decodeRow`, read at natural
coordinates). -/
theorem chalPair_eq (e : program.Env interp) (k : Fin 256) :
    chalPair (program.reader e) k = MemoryShuffle.decodeTernary (samM program F0 FH).Θ
      (program.evalE (program.reader e) 1 (.leaf N.memCEnc) k) := by
  obtain ⟨c, -, he, hc0⟩ := MldsaHConsts.theta (program := program) (FH := FH)
  have hc : (interp 1).decode c = (samM program F0 FH).Θ.θ + 1 := hc0
  unfold chalPair MemoryShuffle.decodeTernary
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _
      (memExpr_lt (program := program) (by simp)),
    he, RealizedProgram.evalE_add, RealizedProgram.evalE_scale_const, hc,
    RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _
      (memExpr_lt (program := program) (by simp)),
    MldsaHShuffle.decodedSign_eq, RealizedProgram.evalE_add, RealizedProgram.evalE_mul, sq]

/-- **H's decoded challenge is the challenge's ternary bits** at the honest values. -/
theorem chalPair_honest {e : program.Env interp}
    (hr : program.ReadsCells 1 e (hVal program F0 FH i)) (k : Fin 256) :
    chalPair (program.reader e) k =
      HashCircuit.ternaryBits (K := (interp 1).K) (i.y.c (Fin.cast cdeg k)) := by
  obtain ⟨hcell, -, -, h3, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  have hm : (N.memCEnc : ℕ) ∈ [(N.memReadValue : ℕ), N.memReadOrigin, N.memCEnc, N.memFinalOrigin,
      N.memUnit, N.memOrigin] := by simp
  obtain ⟨hp, hf⟩ := hcell _ hm
  rw [chalPair_eq, RealizedProgram.evalE_leaf, hr hp hf (by rw [h3]; exact k.isLt), hVal_mem i _ hm,
    memF_encoded, dif_pos k.isLt, honestMemW_cEnc]
  exact MemoryShuffle.decodeTernary_encode _ _ (Native.c_ternary i.y _)

/-- The integer reading of a bit constant in domain `H`'s field. -/
theorem toNatH_ite (p : Prop) [Decidable p] :
    (interp 1).toNat (if p then (1 : (interp 1).K) else 0) = if p then 1 else 0 := by
  split_ifs
  · exact HField.toNat_one (FH := FH)
  · exact HField.toNat_zero (FH := FH)

theorem tern1_H (z : ℤ) : (interp 1).toNat (HashCircuit.ternaryBits (K := (interp 1).K) z).1 =
    if z = 0 then 0 else 1 := by
  rw [show (HashCircuit.ternaryBits (K := (interp 1).K) z).1 = if z = 0 then 0 else 1 from rfl]
  split_ifs
  · exact HField.toNat_zero (FH := FH)
  · exact HField.toNat_one (FH := FH)

theorem tern2_H (z : ℤ) : (interp 1).toNat (HashCircuit.ternaryBits (K := (interp 1).K) z).2 =
    if z = -1 then 1 else 0 := by
  rw [show (HashCircuit.ternaryBits (K := (interp 1).K) z).2 = if z = -1 then 1 else 0 from rfl]
  split_ifs
  · exact HField.toNat_one (FH := FH)
  · exact HField.toNat_zero (FH := FH)

variable {e : program.Env interp} (hr : program.ReadsCells 1 e (hVal program F0 FH i))
include hr

/-- **The crossing's H operand below `6144`** is the bit of `w1Encode(w1)` at the honest values. -/
theorem xH_lo
    (htr : ∀ j < 512, (RealizedProgram.castElt (b := 1) (e.stmt N.tr j) : (interp 1).K) =
      (honestData (K := FH.K) i.y).tr j) {j : ℕ} (hj : j < 6144) :
    program.evalE (program.reader e) 1 (.ref N.macEqualLeft) j =
      constBit (K := (interp 1).K) (w1Nat i.y (j / 8)) (j % 8) := by
  have hia := inputsAgree_of_hashVal hr (hVal_hash (program := program) (F0 := F0) (FH := FH) i) htr
  rw [x_lo _ hj, hia.w1 j hj]
  rfl

/-- **The crossing's H operand at `6144 + 2 k`** is the support bit of the challenge's
coefficient `k` at the honest values. -/
theorem xH_even {k : ℕ} (hk : k < 256) :
    program.evalE (program.reader e) 1 (.ref N.macEqualLeft) (6144 + 2 * k) =
      (HashCircuit.ternaryBits (K := (interp 1).K) (i.y.c (Fin.cast cdeg ⟨k, hk⟩))).1 := by
  rw [x_even _ hk]
  have hp := congrArg Prod.fst (chalPair_honest i hr ⟨k, hk⟩)
  unfold chalPair at hp
  exact hp

/-- **The crossing's H operand at `6144 + 2 k + 1`** is the sign bit of the challenge's
coefficient `k` at the honest values. -/
theorem xH_odd {k : ℕ} (hk : k < 256) :
    program.evalE (program.reader e) 1 (.ref N.macEqualLeft) (6144 + (2 * k + 1)) =
      (HashCircuit.ternaryBits (K := (interp 1).K) (i.y.c (Fin.cast cdeg ⟨k, hk⟩))).2 := by
  rw [x_odd _ hk]
  have hp := congrArg Prod.snd (chalPair_honest i hr ⟨k, hk⟩)
  unfold chalPair at hp
  exact hp

/-- **The crossing's H operand reads bits** at the honest values. -/
theorem xH_bits {j : ℕ} (hj : j < 6656) :
    program.evalE (program.reader e) 1 (.ref N.macEqualLeft) j = 0 ∨
      program.evalE (program.reader e) 1 (.ref N.macEqualLeft) j = 1 := by
  by_cases hlo : j < 6144
  · rw [x_lo _ hlo]
    exact w1H_bool _ j
  · obtain ⟨k, hk, rfl | rfl⟩ : ∃ k < 256, j = 6144 + 2 * k ∨ j = 6144 + (2 * k + 1) :=
      ⟨(j - 6144) / 2, by omega, by omega⟩
    · rw [xH_even i hr hk, show (HashCircuit.ternaryBits (K := (interp 1).K)
        (i.y.c (Fin.cast cdeg ⟨k, hk⟩))).1 = if i.y.c (Fin.cast cdeg ⟨k, hk⟩) = 0 then 0 else 1
          from rfl]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [xH_odd i hr hk, show (HashCircuit.ternaryBits (K := (interp 1).K)
        (i.y.c (Fin.cast cdeg ⟨k, hk⟩))).2 = if i.y.c (Fin.cast cdeg ⟨k, hk⟩) = -1 then 1 else 0
          from rfl]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl

end Crossing

end GordieHowe.MLDSA44
