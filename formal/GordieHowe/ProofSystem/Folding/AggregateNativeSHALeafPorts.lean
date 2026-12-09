-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHALeafPhysical
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateOuter

@[expose] public section

/-! Physical inputs of the signed H leaf. The 512 private nonce bits and
7,168 canonical field bits determine every input to all 16 SHA blocks.
The claim includes the public role byte, the FIPS delimiter, every zero
and the big-endian 64-bit length. -/

namespace GordieHowe.Folding.AggregateNativeSHALeafPorts

open AggregateNativeSHALeaf AggregateNativeSHASchedule
open AggregateNativeSHAGenericSchedule AggregateNativeSHAEmitter
open GordieHowe.QROM

def payload (nonce : Nonce) (rows : Rows) : List Byte :=
  List.ofFn nonce ++ columnBytes rows

private theorem payload_length (nonce : Nonce) (rows : Rows) :
    (payload nonce rows).length = 960 := by
  simp [payload, columnBytes_length]

private def suffix : List Byte :=
  [128] ++ List.replicate 54 0 ++ [0, 0, 0, 0, 0, 0, 30, 8]

private theorem padded_eq (nonce : Nonce) (rows : Rows) :
    padded nonce rows = (message nonce rows ++ suffix).toArray := by
  simp only [padded, padded_bytes, suffix, List.append_assoc]

private theorem source_wire (p : ℕ) (hp : p < 7688) :
    leafSlot p = if p < 8 then lit (p = 0) else p - 6 := by
  simp only [leafSlot, paddedSlot, leafSource_size, hp, ↓reduceIte]
  have hin : p < (List.range 7688 |>.map fun n =>
      if n < 8 then lit (n = 0) else n-6).length := by simpa using hp
  rw [leafSource, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, List.getElem?_eq_getElem hin]
  simp

private theorem literal_value (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hzero : v 1 = 0) (b : Bool) : extractedBits v (lit b) = b := by
  cases b <;> simp [lit, extractedBits, hone, hzero]

private def suffixWireBit (p : ℕ) : Bool :=
  if p / 8 = 961 then decide (p % 8 = 7)
  else if 1016 ≤ p / 8 ∧ p / 8 < 1024 then
    (7688 : ℕ).testBit (8 * (1023 - p / 8) + p % 8)
  else false

private theorem suffix_wire (p : ℕ) (hp : 7688 ≤ p) :
    leafSlot p = lit (suffixWireBit p) := by
  simp only [leafSlot, paddedSlot, leafSource_size, Nat.not_lt.mpr hp, ↓reduceIte,
    suffixWireBit, Nat.reduceDiv, Nat.reduceSub]
  split_ifs <;> rfl

private theorem suffix_table : ∀ j : Fin 504,
    suffixWireBit (7688 + j.val) =
      (BitVec.ofNat 8 (suffix.getD (j.val / 8) 0).val).getLsbD (j.val % 8) := by
  decide +kernel

private theorem tag_table : ∀ j : Fin 8, decide (j.val = 0) =
    (BitVec.ofNat 8 1).getLsbD j.val := by decide

/-- Copying the data wires determines every padded input wire, uniformly in
the nonce, the 56 field encodings and the extracted outer assignment. -/
theorem padded_slots_of_payload
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (nonce : Nonce) (rows : Rows)
    (hdata : ∀ i : Fin 7680, extractedBits v (i.val + 2) =
      (BitVec.ofNat 8 ((payload nonce rows).getD (i.val / 8) 0).val).getLsbD
        (i.val % 8))
    (z : Fin (8 * (padded nonce rows).size)) :
    extractedBits v (leafSlot z.val) =
      (BitVec.ofNat 8 (padded nonce rows)[z.val / 8].val).getLsbD (z.val % 8) := by
  have hz : z.val < 8192 := by
    exact lt_of_lt_of_le z.isLt (by rw [padded_length])
  have hpad (i : ℕ) (hi : i < (padded nonce rows).size) :
      (padded nonce rows)[i] = (message nonce rows ++ suffix).getD i 0 := by
    have hindex : i < (message nonce rows ++ suffix).length := by
      simpa only [padded_eq, List.size_toArray] using hi
    simp only [padded_eq, List.getElem_toArray, List.getD_eq_getElem _ _ hindex]
  rw [hpad]
  by_cases htag : z.val < 8
  · have hbyte : z.val / 8 = 0 := by omega
    simp only [source_wire _ (Nat.lt_trans htag (by decide)), htag, ↓reduceIte,
      literal_value v hone hzero, hbyte, Nat.mod_eq_of_lt htag]
    change decide (z.val = 0) = (BitVec.ofNat 8 1).getLsbD z.val
    exact tag_table ⟨z.val, htag⟩
  by_cases hdataRange : z.val < 7688
  · let i : Fin 7680 := ⟨z.val - 8, by omega⟩
    have hw : z.val - 6 = i.val + 2 := by dsimp [i]; omega
    have hbyte : z.val / 8 = i.val / 8 + 1 := by dsimp [i]; omega
    have hbit : z.val % 8 = i.val % 8 := by dsimp [i]; omega
    have hindex : i.val / 8 < (payload nonce rows).length := by
      rw [payload_length]
      have := i.isLt
      omega
    simp only [source_wire _ hdataRange, htag, ↓reduceIte, hw, hbyte, hbit]
    have hhead : (message nonce rows ++ suffix).getD (i.val / 8 + 1) 0 =
        (payload nonce rows).getD (i.val / 8) 0 := by
      change (1 :: (payload nonce rows ++ suffix)).getD (i.val / 8 + 1) 0 = _
      have hm : i.val / 8 < (payload nonce rows ++ suffix).length := by
        simpa only [List.length_append] using Nat.lt_add_right suffix.length hindex
      rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hm, List.getElem_append_left hindex,
        List.getD_eq_getElem _ _ hindex]
    rw [hhead]
    exact hdata i
  · let j : Fin 504 := ⟨z.val - 7688, by omega⟩
    have hpos : z.val = 7688 + j.val := by dsimp [j]; omega
    have hmsg : (message nonce rows).length ≤ z.val / 8 := by
      rw [message_length]
      omega
    rw [suffix_wire _ (by omega), literal_value v hone hzero,
      List.getD_append_right _ _ _ _ hmsg, message_length, hpos,
      suffix_table j]
    rw [show (7688 + j.val) / 8 - 961 = j.val / 8 by omega,
      show (7688 + j.val) % 8 = j.val % 8 by omega]

open V2SignedPrivateOuter

/-- Full-width row bytes fed to SHA even when the wire encoder uses a
two-byte subfield representation. -/
def encodedRows (bits : PayloadBits) : Rows :=
  fun row => SPBCS.Codec.FieldBytes.gf2_128.toBytes (payloadValue bits row)

/-- The physical nonce and word copy ports in the normalized 7682-base
trace supply all source data. All 512 other bits are public SHA inputs. -/
theorem padded_slots_of_ports
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (nonce : Nonce) (words : PayloadBits)
    (hnonce : ∀ j : Fin 512, extractedBits v (2 + j.val) =
      (BitVec.ofNat 8 (nonce ⟨j.val / 8, by omega⟩).val).getLsbD (j.val % 8))
    (hwords : ∀ (r : Fin 56) (b : Fin 128),
      extractedBits v (514 + 128 * r.val + b.val) = words r b) :
    ∀ z : Fin (8 * (padded nonce (encodedRows words)).size),
      extractedBits v (leafSlot z.val) =
        (BitVec.ofNat 8 (padded nonce (encodedRows words))[z.val / 8].val).getLsbD
          (z.val % 8) := by
  apply padded_slots_of_payload v hone hzero
  intro i
  have hplen : i.val / 8 < (payload nonce (encodedRows words)).length := by
    rw [payload_length]
    have := i.isLt
    omega
  rw [List.getD_eq_getElem _ _ hplen]
  by_cases hn : i.val < 512
  · let j : Fin 512 := ⟨i.val, hn⟩
    have hi : i.val / 8 < (List.ofFn nonce).length := by
      simp only [List.length_ofFn]
      omega
    simp only [payload, List.getElem_append_left hi, List.getElem_ofFn]
    simpa only [j, Nat.add_comm 2] using hnonce j
  · let r : Fin 56 := ⟨(i.val - 512) / 128, by have := i.isLt; omega⟩
    let byte : Fin 16 := ⟨((i.val - 512) / 8) % 16, Nat.mod_lt _ (by decide)⟩
    let b : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    let pos := V2ResponseCells.gf128ByteBitEquiv (byte, b)
    have hpos : pos.val = b.val + 8 * byte.val := by rfl
    have hwire : i.val + 2 = 514 + 128 * r.val + pos.val := by
      rw [hpos]
      dsimp only [r, byte, b]
      omega
    have hstart : (List.ofFn nonce).length ≤ i.val / 8 := by
      rw [List.length_ofFn]
      omega
    have hrow : (i.val / 8 - 64) / 16 = r.val := by dsimp [r]; omega
    have hbyte : (i.val / 8 - 64) % 16 = byte.val := by dsimp [byte]; omega
    simp only [payload, List.getElem_append_right hstart, List.length_ofFn,
      columnBytes, List.getElem_ofFn, hrow, hbyte, encodedRows, hwire,
      hwords, BitVec.getLsbD_ofNat, Nat.mod_lt _ (by decide : 0 < 8),
      decide_true, Bool.true_and]
    exact payload_native_byte_bit words r byte b

/-- An arbitrary satisfying native assignment hashes the extracted nonce and
field words. Only the actual 7,680 source copies appear as circuit ports. -/
theorem digest_of_word_ports
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array Wire)
    (htrace : trace.shapeCheck = true) (hcheck : leafCheck trace outputs = true)
    (hfinal : leafFinalFeedCheck = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hgates : ∀ i : Fin trace.gateCount, termSum v (trace.row i.val) = 0)
    (nonce : Nonce) (words : PayloadBits)
    (hnonce : ∀ j : Fin 512, extractedBits v (2 + j.val) =
      (BitVec.ofNat 8 (nonce ⟨j.val / 8, by omega⟩).val).getLsbD (j.val % 8))
    (hwords : ∀ (r : Fin 56) (b : Fin 128),
      extractedBits v (514 + 128 * r.val + b.val) = words r b)
    (i : Fin 256) :
    extractedBits v (outputs[i.val]!) =
      (BitVec.ofNat 8 (V2WalletHash.SHA256.digest
        (message nonce (encodedRows words)) ⟨i.val / 8, by omega⟩).val).getLsbD
        (i.val % 8) :=
  AggregateNativeSHALeafPhysical.physical_digest_bit trace outputs htrace hcheck
    hfinal v hone hzero hbase hgates nonce (encodedRows words)
    (padded_slots_of_ports v hone hzero nonce words hnonce hwords) i

def nonceOfBytes (bs : List ℕ) : Nonce :=
  fun i => Fin.ofNat 256 (bs.getD i.val 0)

def rowsOfBytes (bs : List ℕ) : Rows :=
  rowsOfList (bs.map (Fin.ofNat 256))

private theorem payload_of_bytes (ns cs : List ℕ)
    (hn : ns.length = 64) (hc : cs.length = 896) :
    payload (nonceOfBytes ns) (rowsOfBytes cs) = (ns ++ cs).map (Fin.ofNat 256) := by
  rw [payload, rowsOfBytes, columnBytes_rowsOfList _ (by simpa using hc), List.map_append]
  congr 1
  apply List.ext_getElem
  · simp [hn]
  · intro i h₁ h₂
    have hi : i < ns.length := by simpa using h₂
    simp only [nonceOfBytes, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem _ _ hi]

private theorem extracted_value (x : AggregateNativeSHALeafTrace.LeafTrace) (i : ℕ) :
    extractedBits (fun j => AggregateNativeSHAGates.bit (x.trace.value j)) i =
      x.trace.value i := by
  cases hi : x.trace.value i <;> simp [extractedBits, hi, AggregateNativeSHAGates.bit]

/-- On a successful imported fixture the input ports are recovered from
the two hex strings. Even for the digest value on this witness the proof
uses the gate theorem, without assuming a padded-source correspondence. -/
theorem checked_source_digest_bit
    (x : AggregateNativeSHALeafTrace.LeafTrace)
    (hcheck : AggregateNativeSHALeafTrace.check x = true)
    (hfinal : leafFinalFeedCheck = true) (ns cs : List ℕ)
    (hns : AggregateNativeSHATrace.hexBytes x.nonce.toList = some ns)
    (hcs : AggregateNativeSHATrace.hexBytes x.column.toList = some cs)
    (i : Fin 256) :
    x.trace.value (x.digestWires[i.val]!) =
      (BitVec.ofNat 8 (V2WalletHash.SHA256.digest
        (message (nonceOfBytes ns) (rowsOfBytes cs)) ⟨i.val / 8, by omega⟩).val).getLsbD
        (i.val % 8) := by
  have hall := hcheck
  simp only [AggregateNativeSHALeafTrace.check, Bool.and_eq_true] at hall
  have hsrc := hall.1.2
  unfold AggregateNativeSHALeafTrace.sourceCheck at hsrc
  rw [hns, hcs] at hsrc
  cases ht : AggregateNativeSHATrace.hexBytes x.top.toList with
  | none => simp [ht] at hsrc
  | some top =>
    rw [ht] at hsrc
    simp only [decide_eq_true_eq] at hsrc
    obtain ⟨hn, hc, _, _, _, _, hdata, _, _⟩ := hsrc
    let v := fun j => AggregateNativeSHAGates.bit (x.trace.value j)
    have hw := hall.1.1.2
    simp only [AggregateNativeSHATrace.Trace.witnessCheck, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    have hone : v 0 = 1 := by simp [v, hw.1.1.2, AggregateNativeSHAGates.bit]
    have hfalse : x.trace.value 1 = false := by simpa using hw.1.2
    have hzero : v 1 = 0 := by simp [v, hfalse, AggregateNativeSHAGates.bit]
    rw [← extracted_value x]
    apply AggregateNativeSHALeafPhysical.checked_fixture_digest_bit x hcheck hfinal
    apply padded_slots_of_payload v hone hzero
    intro z
    rw [extracted_value, hdata z, payload_of_bytes _ _ hn hc]
    have hz : z.val / 8 < (ns ++ cs).length := by
      rw [List.length_append, hn, hc]
      have := z.isLt
      omega
    have hm : z.val / 8 < ((ns ++ cs).map (Fin.ofNat 256)).length := by simpa using hz
    rw [List.getElem?_eq_getElem hz, List.getD_eq_getElem _ _ hm, List.getElem_map]
    change ((ns ++ cs)[z.val / 8]).testBit (z.val % 8) =
      (BitVec.ofNat 8 (((ns ++ cs)[z.val / 8]) % 2^8)).getLsbD (z.val % 8)
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
      Nat.mod_lt _ (by decide : 0 < 8), decide_true, Bool.true_and]

end GordieHowe.Folding.AggregateNativeSHALeafPorts
