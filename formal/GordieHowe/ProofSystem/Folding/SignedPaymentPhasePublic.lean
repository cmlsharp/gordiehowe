-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript
public import GordieHowe.ProofSystem.Folding.V2ResponseReplay
public import GordieHowe.ProofSystem.Program.Transcript.FieldReaders
public import GordieHowe.ProofSystem.FieldProof.OutsideReader
public import GordieHowe.Foundations.Fields.GoldilocksCoords

@[expose] public section

/-!
# Signed V2 phase-one public circuit inputs

`system.h::challenges` visits seven challenge nodes in declaration order at
one main transcript point. `mac.beta` is a vector of 52 independent keys;
`mac.powers` copies it directly. Both `alpha:A` draws reject the union of
range tables `[0,645)`. The phase messages, in order, are H's MAC value,
A's bounded quotient (not a public circuit input), and A's carry array.
-/

namespace GordieHowe.Folding.SignedPaymentPhasePublic

open GordieHowe GordieHowe.SPBCS GordieHowe.FieldProof GordieHowe.QROM
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWire
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletHash

def excluded : List ℕ := List.range 645

theorem default_not_excluded :
    (645 : GoldilocksExt2) ∉ outsideSet GoldilocksExt2 excluded := by
  simp only [outsideSet, List.mem_toFinset, List.mem_map, excluded,
    List.mem_range, not_exists, not_and]
  intro n hn he
  have hc := congrArg (fun x : GoldilocksExt2 => goldilocksExt2Coords x 0) he
  change goldilocksExt2Coords (n : GoldilocksExt2) 0 =
    goldilocksExt2Coords ((645 : ℕ) : GoldilocksExt2) 0 at hc
  rw [goldilocksExt2Coords_natCast, goldilocksExt2Coords_natCast] at hc
  have hm := (ZMod.natCast_eq_natCast_iff' n 645 pGold).mp hc
  rw [Nat.mod_eq_of_lt (by rw [pGold_eq]; omega),
    Nat.mod_eq_of_lt (by rw [pGold_eq]; omega)] at hm
  omega

theorem cast_injective_on_excluded {n m : ℕ} (hn : n < 645) (hm : m < 645)
    (h : (n : GoldilocksExt2) = (m : GoldilocksExt2)) : n = m := by
  have hc := congrArg (fun x : GoldilocksExt2 => goldilocksExt2Coords x 0) h
  rw [goldilocksExt2Coords_natCast, goldilocksExt2Coords_natCast] at hc
  have hz := (ZMod.natCast_eq_natCast_iff' n m pGold).mp hc
  rw [Nat.mod_eq_of_lt (by rw [pGold_eq]; omega),
    Nat.mod_eq_of_lt (by rw [pGold_eq]; omega)] at hz
  exact hz

theorem excluded_load : OutsideLoadOk CReader.goldilocksExt2 excluded := by
  have hload : CReader.goldilocksExt2.load = ⟨2, 8⟩ := by
    change (CReader.ext (CReader.zmod pGold) goldilocksExt2Coords.symm).load = _
    rw [CReader.ext_load]
    change (CReader.prime (Nat.pos_of_ne_zero (NeZero.ne pGold))
      (ZMod.finEquiv pGold).toEquiv).load.nsmul 2 = _
    rw [CReader.prime_load]
    simp [Load.nsmul, Rejection.byteLen, pGold_eq, Nat.size]
    decide +kernel
  apply OutsideLoadOk.of_length_le (n := 645)
  · simp [excluded]
  · simp [hload, goldilocksExt2_card, pGold_eq]

theorem large_coordinate_not_excluded (x : GoldilocksExt2)
    (h : 645 ≤ (goldilocksExt2Coords x 0).val) :
    x ∉ outsideSet GoldilocksExt2 excluded := by
  intro hx
  simp only [outsideSet, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨n, hn, he⟩ := hx
  have hn' : n < 645 := by simpa [excluded] using hn
  have hc := congrArg (fun y : GoldilocksExt2 => (goldilocksExt2Coords y 0).val) he
  rw [goldilocksExt2Coords_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by rw [pGold_eq]; omega)] at hc
  omega

/-- A fast membership branch for the native 645-value exclusion table.
The fallback retains the generic reader's exact behavior for the rare
case where the prime-field coordinate is below 645. -/
def outsideMapFast (x : GoldilocksExt2) :
    Option (Outside (outsideSet GoldilocksExt2 excluded)) :=
  if h : 645 ≤ (goldilocksExt2Coords x 0).val then
    some ⟨x, large_coordinate_not_excluded x h⟩
  else CReader.avoidMap (outsideSet GoldilocksExt2 excluded) x

theorem outsideMapFast_eq (x : GoldilocksExt2) :
    outsideMapFast x = CReader.avoidMap (outsideSet GoldilocksExt2 excluded) x := by
  by_cases h : 645 ≤ (goldilocksExt2Coords x 0).val
  · simp [outsideMapFast, h, CReader.avoidMap, large_coordinate_not_excluded x h]
    rfl
  · simp [outsideMapFast, h]
    rfl

/-- The extension reader's executable `R` branch without constructing a
`Fintype` enumeration of the 64-bit prime field. -/
def goldReaderFast (attempts : ℕ) : Reader GoldilocksExt2 :=
  (Reader.pi fun _ : Fin 2 => (CReader.zmod pGold).R attempts).map
    goldilocksExt2Coords.symm

theorem goldReaderFast_eq (attempts : ℕ) :
    goldReaderFast attempts = CReader.goldilocksExt2.R attempts := by
  rfl

def excludedReaderFast (attempts : ℕ) :
    Reader (Outside (outsideSet GoldilocksExt2 excluded)) :=
  (goldReaderFast attempts).retry outsideMapFast attempts

theorem excludedReaderFast_eq (attempts : ℕ) :
    excludedReaderFast attempts =
      (outsideReader CReader.goldilocksExt2 excluded excluded_load
        ⟨645, default_not_excluded⟩).R attempts := by
  change (goldReaderFast attempts).retry outsideMapFast attempts =
    (CReader.goldilocksExt2.R attempts).retry
      (CReader.avoidMap (outsideSet GoldilocksExt2 excluded)) attempts
  rw [goldReaderFast_eq]
  rw [show outsideMapFast = CReader.avoidMap (outsideSet GoldilocksExt2 excluded) from
    funext outsideMapFast_eq]
  rfl

structure Draws where
  selectDelta : GF2_128
  memDelta : GF2_128
  macKeys : Fin 52 → GF2_128
  alpha : GoldilocksExt2
  memDelta2 : GF2_128
  selectDelta2 : GF2_128
  alpha2 : GoldilocksExt2

/-- The native default SHA-256 challenge-point budget. `system.h` extends
the point by the bytes each preceding challenge node actually read, hence
each of the seven nodes may consume at most this many fresh bytes. -/
def phaseNodeBytes : ℕ := 32 + 206848

def phaseStreamBytes : ℕ := 7 * phaseNodeBytes

def readNode {α : Type} (reader : Reader α) (stream : List QROM.Byte) :
    Option (α × List QROM.Byte) := do
  let (value, rest) ← reader.run stream
  if stream.length - rest.length ≤ phaseNodeBytes then some (value, rest)
  else none

theorem readNode_budget {α : Type} (reader : Reader α)
    (stream rest : List QROM.Byte) (value : α)
    (h : readNode reader stream = some (value, rest)) :
    stream.length - rest.length ≤ phaseNodeBytes := by
  cases hr : reader.run stream with
  | none => simp [readNode, hr] at h
  | some pair =>
    rcases pair with ⟨v, tail⟩
    simp [readNode, hr] at h
    rcases h with ⟨hle, _, htail⟩
    rw [← htail]
    omega

def drawsFromKeyOn (streamBytes attempts : ℕ)
    (key seed : Fin 32 → QROM.Byte) :
    Option Draws := do
  let stream := List.ofFn
    (fsXof (m := streamBytes) key seed)
  let (selectDelta, stream) ← readNode (CReader.gf2_128.R attempts) stream
  let (memDelta, stream) ← readNode (CReader.gf2_128.R attempts) stream
  let (macKeys, stream) ← readNode
    (Reader.pi fun _ : Fin 52 => CReader.gf2_128.R attempts) stream
  let (alpha, stream) ← readNode (excludedReaderFast attempts) stream
  let (memDelta2, stream) ← readNode (CReader.gf2_128.R attempts) stream
  let (selectDelta2, stream) ← readNode (CReader.gf2_128.R attempts) stream
  let (alpha2, _) ← readNode (excludedReaderFast attempts) stream
  pure ⟨selectDelta, memDelta, macKeys, alpha.val, memDelta2,
    selectDelta2, alpha2.val⟩

def drawsOn (streamBytes : ℕ) (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option Draws := do
  let ps ← prefixes packet statement system
  let before ← ps[4]?
  drawsFromKeyOn streamBytes phaseNodeBytes (SHA256.digest before) packet.seed

/-- The exact native seven-node point, large enough for every legal
per-node budget. Shorter `drawsOn` calls are useful for positive fixture
checks when their consumed prefix fits that shorter stream. -/
def draws (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option Draws :=
  drawsOn phaseStreamBytes packet statement system

def messages (packet : Packet 32) :
    Option (GF2_128 × (Fin 128 → GoldilocksExt2)) := do
  if readPhaseMessages packet.messages != some [] then none else
  let raw := packet.messages
  let (mac, afterMac) ←
    (rawFieldArray Codec.FieldBytes.gf2_128 1).parse raw
  let afterQuot ← readQuotients 128 afterMac
  let (carry, rest) ←
    readElements Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2 true 128 afterQuot
  if !rest.isEmpty then none else
  if h : carry.length = 128 then
    pure (mac 0, fun i => carry[i.val]'(by rw [h]; exact i.isLt))
  else none

/-- The 1,934 A circuit public inputs in `Plan.coords` order. The one
phase-zero range constant is `80` (`Program.p.hint_weight.weight`, whose
bound is 81). Table weights use `range.h::inverse_table`. -/
def aPublic (d : Draws) (m : GF2_128 × (Fin 128 → GoldilocksExt2))
    (i : Fin 1934) : GoldilocksExt2 :=
  if i.val = 0 then 1
  else if h : i.val < 129 then m.2 ⟨i.val - 1, by omega⟩
  else if i.val = 129 then 80
  else if i.val = 130 then d.alpha
  else if i.val < 387 then (d.alpha - (i.val - 131 : ℕ))⁻¹
  else if i.val < 1032 then (d.alpha - (i.val - 387 : ℕ))⁻¹
  else if i.val = 1032 then d.alpha2
  else if i.val < 1289 then (d.alpha2 - (i.val - 1033 : ℕ))⁻¹
  else (d.alpha2 - (i.val - 1289 : ℕ))⁻¹

/-- The 58 H circuit public inputs. Independent `mac.beta` is copied
directly to `mac.powers`, as in `mac.h::chunk_keys`. -/
def hPublic (d : Draws) (m : GF2_128 × (Fin 128 → GoldilocksExt2))
    (i : Fin 58) : GF2_128 :=
  if i.val = 0 then 1
  else if i.val = 1 then d.selectDelta
  else if i.val = 2 then d.memDelta
  else if h : i.val < 55 then d.macKeys ⟨i.val - 3, by omega⟩
  else if i.val = 55 then m.1
  else if i.val = 56 then d.memDelta2
  else d.selectDelta2

/-- Both circuit public vectors come from one physical signed packet,
statement, system header and main phase point. -/
def publics (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option
      ((Fin 1934 → GoldilocksExt2) × (Fin 58 → GF2_128)) := do
  let d ← draws packet statement system
  let m ← messages packet
  pure (aPublic d m, hPublic d m)

theorem h_public_mac (d : Draws)
    (m : GF2_128 × (Fin 128 → GoldilocksExt2)) :
    hPublic d m ⟨55, by decide⟩ = m.1 := by
  simp [hPublic]

theorem a_public_alphas (d : Draws)
    (m : GF2_128 × (Fin 128 → GoldilocksExt2)) :
    aPublic d m ⟨130, by decide⟩ = d.alpha ∧
    aPublic d m ⟨1032, by decide⟩ = d.alpha2 := by
  simp [aPublic]

theorem h_public_mac_keys (d : Draws)
    (m : GF2_128 × (Fin 128 → GoldilocksExt2)) (j : Fin 52) :
    hPublic d m ⟨j.val + 3, by omega⟩ = d.macKeys j := by
  simp [hPublic]

end GordieHowe.Folding.SignedPaymentPhasePublic
