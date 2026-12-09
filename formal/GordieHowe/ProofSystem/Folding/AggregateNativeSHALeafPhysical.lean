-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericState
public import GordieHowe.ProofSystem.Folding.V2SHA256OutputPacking

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHALeafPhysical

open AggregateNativeSHASchedule AggregateNativeSHAGenericSchedule
open AggregateNativeSHAGenericState AggregateNativeSHALeaf
open AggregateNativeSHAWordRefine

theorem finRange16 :
    (List.finRange 16) = (List.range 16).map (Fin.ofNat 16) := by
  decide

theorem prefix_digest_state (nonce : Nonce) (rows : Rows)
    :
    let p := padded nonce rows
    referencePrefix p 16 =
      (List.finRange (p.size/64)).foldl
        (fun h j => V2WalletHash.SHA256.compress h
          (V2WalletHash.SHA256.wordAt p j))
        V2WalletHash.SHA256.iv := by
  dsimp only
  have hlen : (List.finRange ((padded nonce rows).size/64)).length = 16 := by
    simp [block_count]
  unfold referencePrefix
  rw [← hlen, List.take_length]

theorem prefix_digest (nonce : Nonce) (rows : Rows)
    (i : Fin 32) :
    let p := padded nonce rows
    V2SHA256TwoBlock.stateDigest (referencePrefix p 16) i =
      V2WalletHash.SHA256.digest (message nonce rows) i := by
  dsimp only
  unfold V2WalletHash.SHA256.digest
  change V2SHA256TwoBlock.stateDigest (referencePrefix (padded nonce rows) 16) i =
    V2SHA256TwoBlock.stateDigest
      ((List.finRange ((padded nonce rows).size / 64)).foldl
        (fun h j => V2WalletHash.SHA256.compress h
          (V2WalletHash.SHA256.wordAt (padded nonce rows) j))
        V2WalletHash.SHA256.iv) i
  exact congrArg (fun s => V2SHA256TwoBlock.stateDigest s i)
    (prefix_digest_state nonce rows)

theorem digest_bit_from_state (b : Builder) (out digestWires : Array Wire)
    (v : ℕ → GF2_256) (s : V2WalletHash.SHA256.State)
    (hstate : AggregateNativeSHARoundReplay.recordedStateBV v
      (b.feeds[15]!).out = AggregateNativeSHAStateRefine.stateBV s)
    (hwire : ∀ i : Fin 256, out[i.val]! =
      ((b.feeds[15]!).out[i.val/32]!)[8*(3-(i.val/8)%4)+i.val%8]!)
    (houtput : ∀ i : Fin 256, out[i.val]! = digestWires[i.val]!)
    (i : Fin 256) :
    AggregateNativeSHAEmitter.extractedBits v (digestWires[i.val]!) =
      (BitVec.ofNat 8
        (V2SHA256TwoBlock.stateDigest s
          ⟨i.val/8, by have hi := i.isLt; omega⟩).val).getLsbD
        (i.val%8) := by
  let wi : Fin 8 := ⟨i.val/32, by have hi := i.isLt; omega⟩
  let byte : Fin 32 := ⟨i.val/8, by have hi := i.isLt; omega⟩
  let bj : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  let bit : Fin 32 :=
    ⟨8*(3-(i.val/8)%4)+i.val%8,
      by have hi := i.isLt; omega⟩
  have hword := congrArg (fun a : Array (BitVec 32) => a[wi.val]!) hstate
  rw [AggregateNativeSHABlockRefine.recordedStateBV_get,
      AggregateNativeSHABlockRefine.stateBV_get] at hword
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD bit.val) hword
  simp only [wireBV, wordBV_bit, bitsOf, arrayWire] at hbit
  change AggregateNativeSHAEmitter.extractedBits v
    (((b.feeds[15]!).out[wi.val]!)[bit.val]!) =
      (V2SHA256RoundGates.stateWord s wi).toBitVec.getLsbD bit.val at hbit
  have hd := V2SHA256OutputPacking.stateDigest_bit s byte bj
  have hwi : (⟨byte.val/4, by have hb := byte.isLt; omega⟩ : Fin 8) = wi := by
    apply Fin.ext
    dsimp [byte, wi]
    omega
  rw [hwi] at hd
  rw [← houtput i, hwire i]
  simpa [wi, byte, bj, bit] using hbit.trans hd.symm

set_option maxHeartbeats 1000000 in
theorem physical_digest_bit
    (trace : AggregateNativeSHATrace.Trace)
    (digestWires : Array Wire)
    (htrace : trace.shapeCheck = true)
    (hcheck : leafCheck trace digestWires = true)
    (hfinal : leafFinalFeedCheck = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0)
    (nonce : Nonce) (rows : Rows)
    (hslot : ∀ z : Fin (8*(padded nonce rows).size),
      AggregateNativeSHAEmitter.extractedBits v (leafSlot z.val) =
        (BitVec.ofNat 8 (padded nonce rows)[z.val/8].val).getLsbD
          (z.val%8))
    (i : Fin 256) :
    AggregateNativeSHAEmitter.extractedBits v (digestWires[i.val]!) =
      (BitVec.ofNat 8
        (V2WalletHash.SHA256.digest (message nonce rows)
          ⟨i.val/8, by have hi := i.isLt; omega⟩).val).getLsbD
        (i.val%8) := by
  have hc := leafCheck_sound trace digestWires hcheck
  let p := padded nonce rows
  have hp : p.size/64 = 16 := block_count nonce rows
  letI : NeZero (p.size/64) := ⟨by rw [hp]; decide⟩
  have hstate := physical_prefix leafSlot 16 leafReplay.2 trace
    htrace hc.2.1 hc.2.2.1 hc.2.2.2.2
    v hone hzero hbase hrows p hp (by decide) hslot 15 (by decide)
  have hb := digest_bit_from_state leafReplay.2 leafReplay.1 digestWires v
    (referencePrefix p 16) (by simpa only [Nat.reduceAdd] using hstate)
    (leafFinalFeedCheck_sound hfinal) hc.2.2.2.1.2.2.2 i
  let byte : Fin 32 := ⟨i.val/8, by have hi := i.isLt; omega⟩
  rw [prefix_digest nonce rows byte] at hb
  simpa [byte] using hb

end GordieHowe.Folding.AggregateNativeSHALeafPhysical
