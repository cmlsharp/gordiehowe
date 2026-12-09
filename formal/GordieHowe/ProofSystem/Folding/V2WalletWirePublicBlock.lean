-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePublicRunReader
public import GordieHowe.ProofSystem.Folding.WalletBlockLengthHeader

@[expose] public section

/-! The signed-V2 public statement is the original 1344 wallet bytes followed
by the canonical writer-order control header. The outer block input binds this
entire statement before the common projection challenge. Packet cells are
read from the ordered, length-framed lanes. -/

namespace GordieHowe.Folding.V2WalletWirePublicBlock

open GordieHowe.QROM
open V2WalletWirePublicLayout V2WalletWirePublicControls
open V2WalletWirePublicRunReader WalletBlockRouting
open scoped Classical

abbrev Byte := GordieHowe.QROM.Byte

def statementBytes (wallet : Fin 1344 → Byte) (c : Controls) : List Byte :=
  List.ofFn wallet ++ c.auxList

theorem statementBytes_length (wallet : Fin 1344 → Byte) (c : Controls) :
    (statementBytes wallet c).length = 1344 + c.auxBytes := by
  simp only [statementBytes, List.length_append, List.length_ofFn,
    Controls.auxList_length]

theorem statementBytes_prefix (wallet : Fin 1344 → Byte) (c : Controls) :
    (statementBytes wallet c).take 1344 = List.ofFn wallet := by
  change (List.ofFn wallet ++ c.auxList).take 1344 = _
  simpa only [List.length_ofFn] using
    (List.take_append_length (l₁ := List.ofFn wallet) (l₂ := c.auxList))

theorem statementBytes_controls (wallet : Fin 1344 → Byte) (c : Controls) :
    (statementBytes wallet c).drop 1344 = c.auxList := by
  change (List.ofFn wallet ++ c.auxList).drop 1344 = _
  simpa only [List.length_ofFn] using
    (List.drop_append_length (l₁ := List.ofFn wallet) (l₂ := c.auxList))

def statement (wallet : Fin 1344 → Byte) (c : Controls)
    (hsize : 1344 + c.auxBytes < 2^64) : WalletBlockBytes.Packet :=
  ⟨statementBytes wallet c, by rw [statementBytes_length]; exact hsize⟩

def PublicProfile {B : ℕ} (x : AggregationContext.Block B)
    (wallet : Fin B → Fin 1344 → Byte) (controls : Fin B → Controls) : Prop :=
  x.version = .v2 ∧ x.identities = none ∧
    ∀ j, (x.statements j).val = statementBytes (wallet j) (controls j)

theorem inner_statement_prefix {B : ℕ}
    (x : AggregationContext.Block B)
    (wallet : Fin B → Fin 1344 → Byte) (controls : Fin B → Controls)
    (h : PublicProfile x wallet controls) (j : Fin B) :
    (x.statements j).val.take 1344 = List.ofFn (wallet j) := by
  rw [h.2.2 j]
  exact statementBytes_prefix (wallet j) (controls j)

theorem public_statement_header {B : ℕ}
    (x : AggregationContext.Block B)
    (wallet : Fin B → Fin 1344 → Byte) (controls : Fin B → Controls)
    (h : PublicProfile x wallet controls) (j : Fin B) :
    (x.statements j).val.drop 1344 = (controls j).auxList := by
  rw [h.2.2 j]
  exact statementBytes_controls (wallet j) (controls j)

theorem seed41_statement_length (wallet : Fin 1344 → Byte) :
    (statementBytes wallet seed41Controls).length = 1376 := by
  rw [statementBytes_length]
  exact (congrArg (fun n => 1344 + n)
    seed41_geometry.2.2.2.2.2).trans (by decide)

/-- Equality of the pre-FS length-header input binds each original wallet
statement wallet and each appended control byte in ordered lane position. -/
theorem public_input_binds_headers {B : ℕ}
    (n n' : Fin B → Fin (2^64))
    (x y : AggregationContext.Block B)
    (wallet wallet' : Fin B → Fin 1344 → Byte)
    (controls controls' : Fin B → Controls)
    (hx : PublicProfile x wallet controls)
    (hy : PublicProfile y wallet' controls')
    (hinput : WalletBlockLengthHeader.input n x =
      WalletBlockLengthHeader.input n' y) :
    n = n' ∧
      ∀ j : Fin B, wallet j = wallet' j ∧
        (controls j).auxList = (controls' j).auxList := by
  obtain ⟨hn, hxy⟩ := WalletBlockLengthHeader.binding hinput
  refine ⟨hn, ?_⟩
  intro j
  have hst : statementBytes (wallet j) (controls j) =
      statementBytes (wallet' j) (controls' j) := by
    rw [← hx.2.2 j, hxy, hy.2.2 j]
  change List.ofFn (wallet j) ++ (controls j).auxList =
    List.ofFn (wallet' j) ++ (controls' j).auxList at hst
  obtain ⟨hp, hc⟩ := List.append_inj hst (by simp only [List.length_ofFn] :
    (List.ofFn (wallet j)).length = (List.ofFn (wallet' j)).length)
  exact ⟨List.ofFn_injective hp, hc⟩

/-- `prefixBytes` is the actual public transcript prefix before the two
commitment roots. Replacing both roots with the same fixed value lets the
existing injective full-input codec prove statement binding at that point. -/
theorem fs_prefix_binds_statements {B : ℕ}
    (x y : AggregationContext.Block B)
    (h : AggregationContext.prefixBytes x =
      AggregationContext.prefixBytes y) :
    x.statements = y.statements := by
  let x₀ : AggregationContext.Block B :=
    { x with oddRoot := 0, binaryRoot := 0 }
  let y₀ : AggregationContext.Block B :=
    { y with oddRoot := 0, binaryRoot := 0 }
  have hx : AggregationContext.prefixBytes x₀ =
      AggregationContext.prefixBytes x := by rfl
  have hy : AggregationContext.prefixBytes y₀ =
      AggregationContext.prefixBytes y := by rfl
  have hi : AggregationContext.input x₀ = AggregationContext.input y₀ := by
    rw [← AggregationContext.prefix_then_roots x₀,
      ← AggregationContext.prefix_then_roots y₀]
    rw [hx, hy, h]
  have he := AggregationContext.input_injective B hi
  have hs : x₀.statements = y₀.statements :=
    congrArg (fun z : AggregationContext.Block B => z.statements) he
  exact hs

def fsPublicInput {B : ℕ} (n : Fin B → Fin (2^64))
    (x : AggregationContext.Block B) : List Byte :=
  WalletBlockLengthHeader.domain ++ WalletBlockLengthHeader.lengths n ++
    AggregationContext.prefixBytes x

theorem fsPublicInput_binds_statements {B : ℕ}
    (n n' : Fin B → Fin (2^64))
    (x y : AggregationContext.Block B)
    (h : fsPublicInput n x = fsPublicInput n' y) :
    n = n' ∧ x.statements = y.statements := by
  simp only [fsPublicInput, List.append_assoc] at h
  have hsplit := List.append_cancel_left h
  obtain ⟨hn, hp⟩ := List.append_inj hsplit (by simp only [WalletBlockLengthHeader.size])
  exact ⟨WalletBlockLengthHeader.lengths_injective hn,
    fs_prefix_binds_statements x y hp⟩

def decodedSlots {F : Type} [Field F] [DecidableEq F]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (a : (Slot len × Fin 8) → F) : Slot len → Byte :=
  fun slot => WalletBlockReader.packByte
    (fun bit => decide (a (slot, bit) = 1))

def laneCells {F : Type} [Field F]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (a : (Slot len × Fin 8) → F) (j : Fin B) :
    (Fin (len j).val × Fin 8) → F :=
  fun z => a (⟨j, z.1⟩, z.2)

theorem decodedSlots_lane {F : Type} [Field F] [DecidableEq F]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (a : (Slot len × Fin 8) → F) (j : Fin B) :
    (fun i : Fin (len j).val => decodedSlots len a ⟨j, i⟩) =
      decodedPacket (len j).val (laneCells len a j) := by
  rfl

noncomputable def laneCircuit (F : Type) [Field F]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (j : Fin B) [NeZero (len j).val] (c : Controls) :
    QuadraticSystem F (Slot len × Fin 8) :=
  (circuit F (len j).val c).rename
    (fun z => (⟨j, z.1⟩, z.2))

theorem laneCircuit_parts {F : Type} [Field F]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (j : Fin B) [NeZero (len j).val] (c : Controls)
    (a : (Slot len × Fin 8) → F)
    (h : (laneCircuit F len j c).Holds a) :
    (circuit F (len j).val c).Holds (laneCells len a j) := by
  exact (QuadraticSystem.holds_rename _ _ _).mp h

theorem walletProof_decoded_eq_local {F : Type} [Field F] [DecidableEq F]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (a : (Slot len × Fin 8) → F) (j : Fin B) :
    V2WalletWireBlockPorts.walletProof len (decodedSlots len a) j =
      localProof (decodedPacket (len j).val (laneCells len a j)) 0 := by
  rfl

/-- The public control equations are renamed onto the actual ordered lane's
bit cells. Decoding those cells into packet bytes is deterministic, so this
version has no free physical-bit binding hypothesis. -/
theorem lane_domain_starts {F : Type} [Field F] [DecidableEq F]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (j : Fin B) [NeZero (len j).val] (c : Controls)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ (len j).val)
    (a : (Slot len × Fin 8) → F)
    (hcircuit : (laneCircuit F len j c).Holds a)
    (haPlan : RunPlan 1470 c.aRuns)
    (hhPlan : RunPlan 1836 c.hRuns)
    (packet : V2WalletWireSystem.Packet 32)
    (hparse : V2WalletWireSigned.readNativeSignedProof
      (V2WalletWireBlockPorts.walletProof len (decodedSlots len a) j) =
        some packet) :
    (len j).val = c.packetBytes ∧
      ∃ ia : Fin packet.domains.length,
        ∃ ih : Fin packet.domains.length,
          ia.val = 0 ∧ ih.val = 1 ∧
          V2WalletWireBlockPorts.domainStart packet ia = c.aStart ∧
          V2WalletWireBlockPorts.domainStart packet ih = c.hStart := by
  have hlocal := laneCircuit_parts len j c a hcircuit
  rw [walletProof_decoded_eq_local] at hparse
  exact native_signed_domain_starts_decoded (len j).val c hbound
    (laneCells len a j) hlocal haPlan hhPlan packet hparse

/-- A bounded, canonical reader of public u32 run controls. The known row
total determines where each run list ends. The C++ reader also checks zero
runs and sibling-count ranges; those public validity checks are separate. -/
def readHeaderRuns : (fuel remaining : ℕ) → List Byte →
    Option (List (Fin (2^32)) × List Byte)
  | _, 0, s => some ([], s)
  | 0, _ + 1, _ => none
  | fuel + 1, remaining + 1, s => do
      let (n, tail) ← V2WalletWire.readU32 s
      if n > remaining + 1 then none else
        let (runs, rest) ← readHeaderRuns fuel (remaining + 1 - n) tail
        pure (Fin.ofNat (2^32) n :: runs, rest)

theorem readHeaderRuns_ser (remaining : ℕ)
    (runs : List (Fin (2^32))) (plan : RunPlan remaining runs)
    (fuel : ℕ) (hfuel : runs.length ≤ fuel) (tail : List Byte) :
    readHeaderRuns fuel remaining ((runs.map u32Bytes).flatten ++ tail) =
      some (runs, tail) := by
  induction plan generalizing fuel with
  | done => simp [readHeaderRuns]
  | step remaining r rs hpositive hle next ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
          cases remaining with
          | zero => omega
          | succ rem =>
              have hf : rs.length ≤ f := by simpa using hfuel
              simp only [List.map_cons, List.flatten_cons, List.append_assoc]
              simp [readHeaderRuns, u32Bytes_read, hle, ih f hf, Fin.ofNat]
              apply Fin.ext
              exact Nat.mod_eq_of_lt r.isLt

def readHeader (s : List Byte) : Option (Controls × List Byte) := do
  let (aRuns, s) ← readHeaderRuns 1471 1470 s
  let (aSiblings, s) ← V2WalletWire.readU32 s
  let (hRuns, s) ← readHeaderRuns 1837 1836 s
  let (hSiblings, s) ← V2WalletWire.readU32 s
  pure (⟨aRuns, Fin.ofNat (2^32) aSiblings,
    hRuns, Fin.ofNat (2^32) hSiblings⟩, s)

theorem readHeader_auxList (c : Controls)
    (haPlan : RunPlan 1470 c.aRuns) (hhPlan : RunPlan 1836 c.hRuns)
    (haBound : c.aRuns.length ≤ 1471)
    (hhBound : c.hRuns.length ≤ 1837)
    (tail : List Byte) :
    readHeader (c.auxList ++ tail) = some (c, tail) := by
  simp [readHeader, Controls.auxList, List.append_assoc,
    readHeaderRuns_ser 1470 c.aRuns haPlan 1471 haBound,
    readHeaderRuns_ser 1836 c.hRuns hhPlan 1837 hhBound,
    u32Bytes_read, Fin.ofNat]
  cases c with
  | mk ar ac hr hc =>
      congr 1 <;> apply Fin.ext <;> simp

theorem auxList_injective (c d : Controls)
    (hca : RunPlan 1470 c.aRuns) (hch : RunPlan 1836 c.hRuns)
    (hda : RunPlan 1470 d.aRuns) (hdh : RunPlan 1836 d.hRuns)
    (hcaBound : c.aRuns.length ≤ 1471)
    (hchBound : c.hRuns.length ≤ 1837)
    (hdaBound : d.aRuns.length ≤ 1471)
    (hdhBound : d.hRuns.length ≤ 1837)
    (h : c.auxList = d.auxList) : c = d := by
  have hc := readHeader_auxList c hca hch hcaBound hchBound []
  have hd := readHeader_auxList d hda hdh hdaBound hdhBound []
  simp only [List.append_nil] at hc hd
  rw [h] at hc
  exact congrArg Prod.fst (Option.some.inj (hc.symm.trans hd))

def noLateZero (runs : List (Fin (2^32))) : Prop :=
  (runs.drop 1).all (fun r => r.val != 0) = true

/-- Public checks made by the native controls-only layout reader after its
u32 loop. `readHeader` enforces the two row totals and finite loop budgets. -/
def HeaderChecks (c : Controls) (packetBytes : ℕ) : Prop :=
  c.packetBytes = packetBytes ∧
  noLateZero c.aRuns ∧ noLateZero c.hRuns ∧
  49 ≤ c.aSiblings.val ∧ c.aSiblings.val ≤ 49 * 13 ∧
  34 ≤ c.hSiblings.val ∧ c.hSiblings.val ≤ 34 * 15 ∧
  ∀ q ∈ controlWords c, q.1 + 4 ≤ packetBytes

theorem seed41_header_checks : HeaderChecks seed41Controls 126828 := by
  refine ⟨seed41_geometry.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [noLateZero, seed41Controls]
  · norm_num [noLateZero, seed41Controls]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact seed41_control_bounds

theorem statement_header_decodes (wallet : Fin 1344 → Byte) (c : Controls)
    (haPlan : RunPlan 1470 c.aRuns) (hhPlan : RunPlan 1836 c.hRuns)
    (haBound : c.aRuns.length ≤ 1471)
    (hhBound : c.hRuns.length ≤ 1837) :
    readHeader ((statementBytes wallet c).drop 1344) = some (c, []) := by
  rw [statementBytes_controls]
  simpa using readHeader_auxList c haPlan hhPlan haBound hhBound []

theorem public_input_binds_controls {B : ℕ}
    (n n' : Fin B → Fin (2^64))
    (x y : AggregationContext.Block B)
    (wallet wallet' : Fin B → Fin 1344 → Byte)
    (controls controls' : Fin B → Controls)
    (hx : PublicProfile x wallet controls)
    (hy : PublicProfile y wallet' controls')
    (hplans : ∀ j, RunPlan 1470 (controls j).aRuns ∧
      RunPlan 1836 (controls j).hRuns ∧
      (controls j).aRuns.length ≤ 1471 ∧
      (controls j).hRuns.length ≤ 1837)
    (hplans' : ∀ j, RunPlan 1470 (controls' j).aRuns ∧
      RunPlan 1836 (controls' j).hRuns ∧
      (controls' j).aRuns.length ≤ 1471 ∧
      (controls' j).hRuns.length ≤ 1837)
    (hinput : WalletBlockLengthHeader.input n x =
      WalletBlockLengthHeader.input n' y) :
    n = n' ∧ wallet = wallet' ∧ controls = controls' := by
  obtain ⟨hn, h⟩ := public_input_binds_headers n n' x y
    wallet wallet' controls controls' hx hy hinput
  refine ⟨hn, ?_, ?_⟩
  · funext j
    exact (h j).1
  · funext j
    exact auxList_injective (controls j) (controls' j)
      (hplans j).1 (hplans j).2.1
      (hplans' j).1 (hplans' j).2.1
      (hplans j).2.2.1 (hplans j).2.2.2
      (hplans' j).2.2.1 (hplans' j).2.2.2 (h j).2

/-- The exact pre-root FS prefix, including public packet lengths, already
determines the typed control layout of every lane. The later roots may vary. -/
theorem fsPublicInput_binds_controls {B : ℕ}
    (n n' : Fin B → Fin (2^64))
    (x y : AggregationContext.Block B)
    (wallet wallet' : Fin B → Fin 1344 → Byte)
    (controls controls' : Fin B → Controls)
    (hx : PublicProfile x wallet controls)
    (hy : PublicProfile y wallet' controls')
    (hplans : ∀ j, RunPlan 1470 (controls j).aRuns ∧
      RunPlan 1836 (controls j).hRuns ∧
      (controls j).aRuns.length ≤ 1471 ∧
      (controls j).hRuns.length ≤ 1837)
    (hplans' : ∀ j, RunPlan 1470 (controls' j).aRuns ∧
      RunPlan 1836 (controls' j).hRuns ∧
      (controls' j).aRuns.length ≤ 1471 ∧
      (controls' j).hRuns.length ≤ 1837)
    (hinput : fsPublicInput n x = fsPublicInput n' y) :
    n = n' ∧ wallet = wallet' ∧ controls = controls' := by
  obtain ⟨hn, hs⟩ := fsPublicInput_binds_statements n n' x y hinput
  have hpoint (j : Fin B) : wallet j = wallet' j ∧
      (controls j).auxList = (controls' j).auxList := by
    have hst : statementBytes (wallet j) (controls j) =
        statementBytes (wallet' j) (controls' j) := by
      rw [← hx.2.2 j, hs, hy.2.2 j]
    change List.ofFn (wallet j) ++ (controls j).auxList =
      List.ofFn (wallet' j) ++ (controls' j).auxList at hst
    obtain ⟨hw, hc⟩ := List.append_inj hst
      (by simp only [List.length_ofFn])
    exact ⟨List.ofFn_injective hw, hc⟩
  refine ⟨hn, ?_, ?_⟩
  · funext j
    exact (hpoint j).1
  · funext j
    exact auxList_injective (controls j) (controls' j)
      (hplans j).1 (hplans j).2.1
      (hplans' j).1 (hplans' j).2.1
      (hplans j).2.2.1 (hplans j).2.2.2
      (hplans' j).2.2.1 (hplans' j).2.2.2 (hpoint j).2

set_option maxRecDepth 4096 in
theorem public_profile_header_decodes {B : ℕ}
    (x : AggregationContext.Block B)
    (wallet : Fin B → Fin 1344 → Byte) (controls : Fin B → Controls)
    (hprofile : PublicProfile x wallet controls)
    (hplans : ∀ j, RunPlan 1470 (controls j).aRuns ∧
      RunPlan 1836 (controls j).hRuns ∧
      (controls j).aRuns.length ≤ 1471 ∧
      (controls j).hRuns.length ≤ 1837)
    (j : Fin B) :
    readHeader ((x.statements j).val.drop 1344) =
      some (controls j, []) := by
  rw [public_statement_header x wallet controls hprofile j]
  exact statement_header_decodes (wallet j) (controls j)
    (hplans j).1 (hplans j).2.1
    (hplans j).2.2.1 (hplans j).2.2.2

noncomputable def slotPosition {B m : ℕ}
    (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (slot : Slot len) : Fin (m * 32) :=
  Classical.choose (V2WalletWireBlockPorts.slot_location_exists len fits slot)

theorem slotPosition_spec {B m : ℕ}
    (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (slot : Slot len) :
    WalletBlockRouting.locations len fits (slotPosition len fits slot) =
      .inr slot :=
  Classical.choose_spec (V2WalletWireBlockPorts.slot_location_exists len fits slot)

noncomputable def blockSlotCell {B m : ℕ}
    (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32) :
    (Slot len × Fin 8) → (Fin (m * 32) × Fin 8) :=
  fun z => (slotPosition len fits z.1, z.2)

theorem blockSlotCell_location {B m : ℕ}
    (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (z : Slot len × Fin 8) :
    WalletBlockRouting.locations len fits (blockSlotCell len fits z).1 =
      .inr z.1 :=
  slotPosition_spec len fits z.1

noncomputable def blockLaneCircuit (F : Type) [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (j : Fin B) [NeZero (len j).val] (c : Controls) :
    QuadraticSystem F (Fin (m * 32) × Fin 8) :=
  (laneCircuit F len j c).rename (blockSlotCell len fits)

theorem blockLaneCircuit_parts {F : Type} [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (j : Fin B) [NeZero (len j).val] (c : Controls)
    (a : (Fin (m * 32) × Fin 8) → F)
    (h : (blockLaneCircuit F len fits j c).Holds a) :
    (laneCircuit F len j c).Holds (a ∘ blockSlotCell len fits) := by
  exact (QuadraticSystem.holds_rename _ _ _).mp h

theorem blockLaneCircuit_equation_count (F : Type) [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (j : Fin B) [NeZero (len j).val] (c : Controls) :
    Fintype.card (blockLaneCircuit F len fits j c).Eq =
      32 * (controlWords c).length := by
  exact circuit_equation_count F (len j).val c

theorem checked_lane_positive {B : ℕ}
    (len : Fin B → Fin (2^64)) (controls : Fin B → Controls)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val)
    (j : Fin B) : 0 < (len j).val := by
  have h := (hchecks j).1
  dsimp [Controls.packetBytes, Controls.hStart, Controls.aStart] at h
  omega

noncomputable def checkedLaneCircuit (F : Type) [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (controls : Fin B → Controls)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val)
    (j : Fin B) : QuadraticSystem F (Fin (m * 32) × Fin 8) := by
  letI : NeZero (len j).val := ⟨Nat.ne_of_gt (checked_lane_positive len controls hchecks j)⟩
  exact blockLaneCircuit F len fits j (controls j)

/-- One finite quadratic system checks all published controls in the ordered
block. Its equation index records the lane and one of that lane's 32 bit
equations per public u32. The system's shape depends only on public lengths
and headers, never on private packet bytes. -/
noncomputable def blockControlsCircuit (F : Type) [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (controls : Fin B → Controls)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val) :
    QuadraticSystem F (Fin (m * 32) × Fin 8) where
  Eq := Σ j : Fin B, (checkedLaneCircuit F len fits controls hchecks j).Eq
  finiteEq := inferInstance
  polynomial e := (checkedLaneCircuit F len fits controls hchecks e.1).polynomial e.2
  degree e := (checkedLaneCircuit F len fits controls hchecks e.1).degree e.2

theorem blockControlsCircuit_parts {F : Type} [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (controls : Fin B → Controls)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val)
    (a : (Fin (m * 32) × Fin 8) → F)
    (h : (blockControlsCircuit F len fits controls hchecks).Holds a)
    (j : Fin B) :
    (checkedLaneCircuit F len fits controls hchecks j).Holds a := by
  intro e
  exact h ⟨j, e⟩

theorem blockControlsCircuit_iff {F : Type} [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (controls : Fin B → Controls)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val)
    (a : (Fin (m * 32) × Fin 8) → F) :
    (blockControlsCircuit F len fits controls hchecks).Holds a ↔
      ∀ j, (checkedLaneCircuit F len fits controls hchecks j).Holds a := by
  constructor
  · intro h j
    exact blockControlsCircuit_parts len fits controls hchecks a h j
  · intro h e
    exact h e.1 e.2

def honestBlockBits (F : Type) [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (v : Slot len → Byte) : (Fin (m * 32) × Fin 8) → F :=
  fun z => V2SHA256GateCore.boolVal (WalletBlockRouting.bit
    (WalletBlockRouting.readRef len v
      (WalletBlockRouting.locations len fits z.1)) z.2)

theorem honestBlockBits_slot {F : Type} [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (v : Slot len → Byte) (j : Fin B)
    (z : Fin (len j).val × Fin 8) :
    honestBlockBits F len fits v
      (blockSlotCell len fits (⟨j, z.1⟩, z.2)) =
      packetBits (len j).val (fun i => v ⟨j, i⟩) z := by
  simp only [honestBlockBits, packetBits, WalletBlockRouting.bit,
    blockSlotCell]
  rw [slotPosition_spec]
  simp only [WalletBlockRouting.readRef, Sum.elim_inr]
  rw [BitVec.ofNat_finVal]

/-- The actual ordered padded byte tape gives an honest satisfying assignment
whenever its raw u32 controls match the public header. -/
theorem blockControlsCircuit_honest {F : Type} [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (controls : Fin B → Controls)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val)
    (v : Slot len → Byte)
    (hwire : ∀ j, by
      let : NeZero (len j).val :=
        ⟨Nat.ne_of_gt (checked_lane_positive len controls hchecks j)⟩
      exact OnWire (len j).val (controls j) (fun i => v ⟨j, i⟩)) :
    (blockControlsCircuit F len fits controls hchecks).Holds
      (honestBlockBits F len fits v) := by
  rw [blockControlsCircuit_iff]
  intro j
  let : NeZero (len j).val :=
    ⟨Nat.ne_of_gt (checked_lane_positive len controls hchecks j)⟩
  apply (QuadraticSystem.holds_rename
    (laneCircuit F len j (controls j)) (blockSlotCell len fits)
    (honestBlockBits F len fits v)).mpr
  apply (QuadraticSystem.holds_rename
    (circuit F (len j).val (controls j))
    (fun z => (⟨j, z.1⟩, z.2))
    (honestBlockBits F len fits v ∘ blockSlotCell len fits)).mpr
  have heq : (honestBlockBits F len fits v ∘ blockSlotCell len fits) ∘
      (fun z : Fin (len j).val × Fin 8 => (⟨j, z.1⟩, z.2)) =
      packetBits (len j).val (fun i => v ⟨j, i⟩) := by
    funext z
    exact honestBlockBits_slot len fits v j z
  rw [heq]
  exact honest_holds (K := F) (len j).val (controls j)
    (fun i => v ⟨j, i⟩) (hwire j)

theorem blockControlsCircuit_equation_count (F : Type) [Field F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (controls : Fin B → Controls)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val) :
    Fintype.card (blockControlsCircuit F len fits controls hchecks).Eq =
      ∑ j : Fin B, 32 * (controlWords (controls j)).length := by
  change Fintype.card (Σ j : Fin B,
      (checkedLaneCircuit F len fits controls hchecks j).Eq) = _
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  let : NeZero (len j).val := ⟨Nat.ne_of_gt (checked_lane_positive len controls hchecks j)⟩
  exact blockLaneCircuit_equation_count F len fits j (controls j)

/-- Every source cell used by the public u32 circuit is a selected position
of the ordered, length-framed block tape. -/
theorem block_lane_domain_starts {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (j : Fin B) [NeZero (len j).val] (c : Controls)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ (len j).val)
    (a : (Fin (m * 32) × Fin 8) → F)
    (hcircuit : (blockLaneCircuit F len fits j c).Holds a)
    (haPlan : RunPlan 1470 c.aRuns)
    (hhPlan : RunPlan 1836 c.hRuns)
    (packet : V2WalletWireSystem.Packet 32)
    (hparse : V2WalletWireSigned.readNativeSignedProof
      (V2WalletWireBlockPorts.walletProof len
        (decodedSlots len (a ∘ blockSlotCell len fits)) j) = some packet) :
    (len j).val = c.packetBytes ∧
      ∃ ia : Fin packet.domains.length,
        ∃ ih : Fin packet.domains.length,
          ia.val = 0 ∧ ih.val = 1 ∧
          V2WalletWireBlockPorts.domainStart packet ia = c.aStart ∧
          V2WalletWireBlockPorts.domainStart packet ih = c.hStart := by
  exact lane_domain_starts len j c hbound (a ∘ blockSlotCell len fits)
    (blockLaneCircuit_parts len fits j c a hcircuit)
    haPlan hhPlan packet hparse

/-- A satisfying assignment for the one block control system fixes the
actual parser's A and H starts in every lane, using decoded bytes from the
same ordered block cells. -/
theorem block_all_domain_starts {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (controls : Fin B → Controls)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val)
    (hplans : ∀ j, RunPlan 1470 (controls j).aRuns ∧
      RunPlan 1836 (controls j).hRuns)
    (a : (Fin (m * 32) × Fin 8) → F)
    (hcircuit : (blockControlsCircuit F len fits controls hchecks).Holds a)
    (packet : Fin B → V2WalletWireSystem.Packet 32)
    (hparse : ∀ j, V2WalletWireSigned.readNativeSignedProof
      (V2WalletWireBlockPorts.walletProof len
        (decodedSlots len (a ∘ blockSlotCell len fits)) j) = some (packet j))
    (j : Fin B) :
    (len j).val = (controls j).packetBytes ∧
      ∃ ia : Fin (packet j).domains.length,
        ∃ ih : Fin (packet j).domains.length,
          ia.val = 0 ∧ ih.val = 1 ∧
          V2WalletWireBlockPorts.domainStart (packet j) ia = (controls j).aStart ∧
          V2WalletWireBlockPorts.domainStart (packet j) ih = (controls j).hStart := by
  let : NeZero (len j).val :=
    ⟨Nat.ne_of_gt (checked_lane_positive len controls hchecks j)⟩
  have hlocal : (blockLaneCircuit F len fits j (controls j)).Holds a :=
    blockControlsCircuit_parts len fits controls hchecks a hcircuit j
  exact block_lane_domain_starts len fits j (controls j)
    (hchecks j).2.2.2.2.2.2.2 a hlocal
    (hplans j).1 (hplans j).2 (packet j) (hparse j)

/-- Combined public-statement and ordered-block front end for one wallet.
The only native hypothesis is successful parsing of bytes decoded from the
same committed block positions used by the finite control circuit. -/
theorem public_profile_lane_sound {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (x : AggregationContext.Block B)
    (wallet : Fin B → Fin 1344 → Byte) (controls : Fin B → Controls)
    (hprofile : PublicProfile x wallet controls)
    (hplans : ∀ j, RunPlan 1470 (controls j).aRuns ∧
      RunPlan 1836 (controls j).hRuns ∧
      (controls j).aRuns.length ≤ 1471 ∧
      (controls j).hRuns.length ≤ 1837)
    (hchecks : ∀ j, HeaderChecks (controls j) (len j).val)
    (j : Fin B) [NeZero (len j).val]
    (a : (Fin (m * 32) × Fin 8) → F)
    (hcircuit : (blockLaneCircuit F len fits j (controls j)).Holds a)
    (packet : V2WalletWireSystem.Packet 32)
    (hparse : V2WalletWireSigned.readNativeSignedProof
      (V2WalletWireBlockPorts.walletProof len
        (decodedSlots len (a ∘ blockSlotCell len fits)) j) = some packet) :
    readHeader ((x.statements j).val.drop 1344) =
      some (controls j, []) ∧
    (len j).val = (controls j).packetBytes ∧
      ∃ ia : Fin packet.domains.length,
        ∃ ih : Fin packet.domains.length,
          ia.val = 0 ∧ ih.val = 1 ∧
          V2WalletWireBlockPorts.domainStart packet ia = (controls j).aStart ∧
          V2WalletWireBlockPorts.domainStart packet ih = (controls j).hStart := by
  have hheader := public_profile_header_decodes x wallet controls hprofile hplans j
  rcases hchecks j with ⟨_, _, _, _, _, _, _, hbounds⟩
  exact ⟨hheader, block_lane_domain_starts len fits j (controls j)
    hbounds a hcircuit (hplans j).1 (hplans j).2.1 packet hparse⟩

theorem layout_length {B : ℕ} (len : Fin B → Fin (2^64)) :
    (WalletBlockRouting.layout len).length =
      (List.ofFn fun j : Fin B => 8 + (len j).val).sum := by
  simp [WalletBlockRouting.layout, List.length_flatten,
    Function.comp_def]

def seed41Lengths : Fin 1 → Fin (2^64) := fun _ => 126828

set_option maxRecDepth 4096 in
theorem seed41_framed_bytes :
    (WalletBlockRouting.layout seed41Lengths).length = 126836 := by
  rw [layout_length]
  norm_num [seed41Lengths]

theorem seed41_fits :
    (WalletBlockRouting.layout seed41Lengths).length ≤ 3964 * 32 := by
  rw [seed41_framed_bytes]
  norm_num

instance seed41_neZero : NeZero (seed41Lengths (0 : Fin 1)).val :=
  ⟨by decide +kernel⟩

theorem seed41_block_control_equations (F : Type) [Field F] :
    Fintype.card (blockLaneCircuit F seed41Lengths seed41_fits 0
      seed41Controls).Eq = 256 := by
  rw [blockLaneCircuit_equation_count, seed41_control_count]

end GordieHowe.Folding.V2WalletWirePublicBlock
