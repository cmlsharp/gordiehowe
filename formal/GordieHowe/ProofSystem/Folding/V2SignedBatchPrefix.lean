-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedBatchDigest
public import GordieHowe.ProofSystem.Folding.V2SHA256FlatDigest
public import GordieHowe.ProofSystem.Folding.V2WalletWireMainLength

@[expose] public section

/-!
# Physical signed batching SHA preimages

The first batch digest hashes the main transcript after both physical roots.
The second additionally hashes the native close of that prefix and the 529
physical A H-response words. The typed initial prefix contains the public
1344-byte `pk || id` statement, compiled circuit IDs and system digest, and
the proof's seed. These definitions share the strict packet's original domain
sections; there are no independent preimage byte witnesses.
-/

namespace GordieHowe.Folding.V2SignedBatchPrefix

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireOuter
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletHash

/-- Native public statement node: ML-DSA-44 public key followed by the
32-byte payment ID. The statement codec is the same byte serialization
read by `initial`; its length is fixed before either root is read. -/
def pkIdStatement (pk : Fin 1312 → Byte) (id : Fin 32 → Byte) : ByteArray :=
  ByteArray.mk (((List.ofFn pk ++ List.ofFn id).map UInt8.ofFin).toArray)

theorem pkIdStatement_size (pk : Fin 1312 → Byte) (id : Fin 32 → Byte) :
    (pkIdStatement pk id).size = nativeSeed41StatementBytes := by
  simp only [pkIdStatement, ByteArray.size, List.size_toArray,
    List.length_map, List.length_append, List.length_ofFn,
    nativeSeed41StatementBytes]

theorem initial_pkId (packet : Packet 32) (system : SystemMeta)
    (pk : Fin 1312 → Byte) (id : Fin 32 → Byte) :
    initial packet (pkIdStatement pk id) system = some
      (initialMain "aggregation-signed-payment" packet
        [system.aCircuitId, system.hCircuitId]
        [List.ofFn pk ++ List.ofFn id] system.systemDigest) := by
  unfold initial
  rw [pkIdStatement_size]
  simp only [pkIdStatement, ByteArray.data, List.toList_toArray,
    List.map_map, UInt8.toFin_ofFin, List.map_id]
  have hs : (nativeSeed41StatementBytes != nativeSeed41StatementBytes) = false := by
    decide
  rw [hs]
  have hcomp : (UInt8.toFin ∘ UInt8.ofFin : Byte → Byte) = _root_.id := by
    funext b
    exact UInt8.toFin_ofFin b
  rw [hcomp]
  simp only [List.map_id, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Prefix before drawing A's row-batching coefficients. The option fails if
the public statement is malformed or either physical root is unavailable. -/
def aPreimage (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option (List Byte) := do
  let (_, _, pH) ← roots packet statement system
  return pH

/-- Prefix before drawing H's row-batching coefficients. In addition to the
two roots, it contains the close of A's pending point and the actual 529
response words read from A's physical domain section. -/
def hPreimage (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option (List Byte) := do
  let pH ← aPreimage packet statement system
  afterAH packet pH

theorem aPreimage_length (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (pH : List Byte)
    (h : aPreimage packet statement system = some pH) :
    pH.length = 1823 := by
  unfold aPreimage at h
  cases hr : roots packet statement system with
  | none => simp [hr] at h
  | some triple =>
    rcases triple with ⟨p0, pA, pH'⟩
    simp [hr] at h
    subst pH'
    exact (V2WalletWireMainLength.roots_lengths packet statement system p0 pA pH hr).2.2

theorem hPreimage_length (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (pAH : List Byte)
    (h : hPreimage packet statement system = some pAH) :
    pAH.length = 10337 := by
  unfold hPreimage at h
  cases ha : aPreimage packet statement system with
  | none => simp [ha] at h
  | some pH =>
    have hAH : afterAH packet pH = some pAH := by simpa [ha] using h
    have hH := aPreimage_length packet statement system pH ha
    have hd := V2WalletWireMainLength.afterAH_length packet pH pAH hAH
    omega

theorem aPreimage_physical (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (a h : List Byte) (p0 aRoot hRoot : List Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (hi : initial packet statement system = some p0)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some aRoot)
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some hRoot) :
    aPreimage packet statement system =
      some (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) := by
  simp [aPreimage, roots, ha, hh, hi, har, hhr]

/-- First digest preimage with the exact public `pk || id` value, so there is
no separate well-formed-statement premise at this entry point. -/
theorem aPreimage_pkId (packet : Packet 32) (system : SystemMeta)
    (pk : Fin 1312 → Byte) (id : Fin 32 → Byte)
    (a h aRoot hRoot : List Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some aRoot)
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some hRoot) :
    aPreimage packet (pkIdStatement pk id) system = some
      (initialMain "aggregation-signed-payment" packet
        [system.aCircuitId, system.hCircuitId]
        [List.ofFn pk ++ List.ofFn id] system.systemDigest ++
        aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) := by
  exact aPreimage_physical packet (pkIdStatement pk id) system a h
    (initialMain "aggregation-signed-payment" packet
      [system.aCircuitId, system.hCircuitId]
      [List.ofFn pk ++ List.ofFn id] system.systemDigest)
    aRoot hRoot ha hh (initial_pkId packet system pk id) har hhr

theorem hPreimage_physical (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (a h : List Byte) (p0 aRoot hRoot response : List Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (hi : initial packet statement system = some p0)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some aRoot)
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some hRoot)
    (hresp : checkedSlice a (before 16 aOuter) (529 * 16) = some response)
    (hlen : response.length = 529 * 16) :
    hPreimage packet statement system =
      some ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        closePoint packet.seed
          (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        (tagArray :: le64 529 ++ response)) := by
  rw [hPreimage, aPreimage_physical packet statement system a h p0 aRoot hRoot
    ha hh hi har hhr]
  simp [afterAH, ha, hresp, arrayWrite, hlen]

/-- Successful later stages do not change either batch prefix. Thus the
shortcut's digest ports are the SHA digests of these physical preimages. -/
theorem physicalDigests_of_stages (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta)
    (p0 pA pH pAH pHH pPhase : List Byte)
    (hr : roots packet statement system = some (p0, pA, pH))
    (hah : afterAH packet pH = some pAH)
    (hhh : afterHH packet pAH = some pHH)
    (hp : afterPhase packet pHH = some pPhase) :
    V2SignedBatchDigest.physicalDigests packet statement system =
      some (SHA256.digest pH, SHA256.digest pAH) := by
  simp [V2SignedBatchDigest.physicalDigests, prefixes, hr, hah, hhh, hp]

/-- The checked finite quadratic SHA circuit binds the first digest bit to
the public statement, metadata, seed, and the two packet root slices. -/
theorem aDigestCircuit_sound_bit {K : Type} [Field K]
    (packet : Packet 32) (statement : ByteArray) (system : SystemMeta)
    (a h : List Byte) (p0 aRoot hRoot : List Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (hi : initial packet statement system = some p0)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some aRoot)
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some hRoot)
    (v : Option (V2SHA256FlatDigest.Cell
      (SHA256.pad (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++
        bstrWrite hRoot)).toArray) → K)
    (hv : (V2SHA256FlatDigest.fixedDigestCircuit K
      (SHA256.pad (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++
        bstrWrite hRoot)).toArray).Holds v)
    (i : Fin 32) (j : Fin 8) :
    aPreimage packet statement system =
      some (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ∧
    v (V2SHA256FlatDigest.gateCell
      (SHA256.pad (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++
        bstrWrite hRoot)).toArray
      (V2SHA256OutputPacking.digestGate
        (V2SHA256FlatDigest.symbolicState
          (SHA256.pad (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++
            bstrWrite hRoot)).toArray) i j)) =
      V2SHA256GateCore.boolVal ((BitVec.ofNat 8
        (SHA256.digest (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++
          bstrWrite hRoot) i).val).getLsbD j.val) := by
  exact ⟨aPreimage_physical packet statement system a h p0 aRoot hRoot
    ha hh hi har hhr,
    V2SHA256FlatDigest.fixedDigestCircuit_sound_bit
      (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) v hv i j⟩

/-- The second fixed quadratic SHA circuit sees the physical A response
slice and the deterministic close output of the first prefix. -/
theorem hDigestCircuit_sound_bit {K : Type} [Field K]
    (packet : Packet 32) (statement : ByteArray) (system : SystemMeta)
    (a h : List Byte) (p0 aRoot hRoot response : List Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (hi : initial packet statement system = some p0)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some aRoot)
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some hRoot)
    (hresp : checkedSlice a (before 16 aOuter) (529 * 16) = some response)
    (hlen : response.length = 529 * 16)
    (v : Option (V2SHA256FlatDigest.Cell
      (SHA256.pad ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        closePoint packet.seed
          (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        (tagArray :: le64 529 ++ response))).toArray) → K)
    (hv : (V2SHA256FlatDigest.fixedDigestCircuit K
      (SHA256.pad ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        closePoint packet.seed
          (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        (tagArray :: le64 529 ++ response))).toArray).Holds v)
    (i : Fin 32) (j : Fin 8) :
    hPreimage packet statement system =
      some ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        closePoint packet.seed
          (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        (tagArray :: le64 529 ++ response)) ∧
    v (V2SHA256FlatDigest.gateCell
      (SHA256.pad ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        closePoint packet.seed
          (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        (tagArray :: le64 529 ++ response))).toArray
      (V2SHA256OutputPacking.digestGate
        (V2SHA256FlatDigest.symbolicState
          (SHA256.pad ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
            closePoint packet.seed
              (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
            (tagArray :: le64 529 ++ response))).toArray) i j)) =
      V2SHA256GateCore.boolVal ((BitVec.ofNat 8
        (SHA256.digest ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
          closePoint packet.seed
            (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
          (tagArray :: le64 529 ++ response)) i).val).getLsbD j.val) := by
  exact ⟨hPreimage_physical packet statement system a h p0 aRoot hRoot response
    ha hh hi har hhr hresp hlen,
    V2SHA256FlatDigest.fixedDigestCircuit_sound_bit _ v hv i j⟩

/-- The two digest ports in the batching shortcut are fixed by public data
and physical packet slices. Only success of the later H-response and phase
readers is needed to access the full native `prefixes` list. -/
theorem physicalDigests_physical (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta)
    (a h : List Byte) (p0 aRoot hRoot response pHH pPhase : List Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (hi : initial packet statement system = some p0)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some aRoot)
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some hRoot)
    (hresp : checkedSlice a (before 16 aOuter) (529 * 16) = some response)
    (hlen : response.length = 529 * 16)
    (hhh : afterHH packet
      ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        closePoint packet.seed
          (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        (tagArray :: le64 529 ++ response)) = some pHH)
    (hp : afterPhase packet pHH = some pPhase) :
    V2SignedBatchDigest.physicalDigests packet statement system = some
      (SHA256.digest (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot),
       SHA256.digest
        ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
          closePoint packet.seed
            (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
          (tagArray :: le64 529 ++ response))) := by
  have hr : roots packet statement system = some
      (p0, p0 ++ aBind ++ bstrWrite aRoot,
        p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) := by
    simp [roots, ha, hh, hi, har, hhr]
  have hah : afterAH packet
      (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) =
      some ((p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        closePoint packet.seed
          (p0 ++ aBind ++ bstrWrite aRoot ++ hBind ++ bstrWrite hRoot) ++
        (tagArray :: le64 529 ++ response)) := by
    simp [afterAH, ha, hresp, arrayWrite, hlen]
  exact physicalDigests_of_stages packet statement system _ _ _ _ pHH pPhase
    hr hah hhh hp

end GordieHowe.Folding.V2SignedBatchPrefix
