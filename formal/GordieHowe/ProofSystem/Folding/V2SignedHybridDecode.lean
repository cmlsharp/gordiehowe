-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedHybridAcceptance
public import GordieHowe.ProofSystem.Folding.V2SignedSurrogateDecode

@[expose] public section

/-! Exact local reader certificates for the public H omission plan. -/

namespace GordieHowe.Folding.V2SignedHybridDecode

open GordieHowe.Folding.V2SignedSurrogate
open GordieHowe.Folding.V2SignedSurrogateDecode
open GordieHowe.Folding.V2SignedHybridAcceptance
open GordieHowe.Folding.V2WalletWirePublicLayout
open GordieHowe.Folding.V2WalletWirePublicControls
open GordieHowe.Folding.V2SignedPrivateLeaf
open GordieHowe.Folding.V2OpeningPrivateLeaf
open GordieHowe.Folding.V2OpeningEquations
open GordieHowe.Folding.V2AuthenticatedOpening
open GordieHowe.Folding.V2SignedSolvePart
open GordieHowe.Folding.V2OpeningSolvePart
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.SPBCS
open GordieHowe.QROM

abbrev Byte := GordieHowe.QROM.Byte
abbrev K := GF2_128

def selected (hidden : ℕ) (j : Fin 34) : Bool := decide (j.val < hidden)

theorem unselected_iff (hidden : ℕ) (j : Fin 34) :
    selected hidden j = false ↔ hidden ≤ j.val := by
  simp [selected]

/-- Every unselected native readRuns value is attached to its own physical
full/short row decoder on both the true packet and the surrogate. The start
and representation flag are public run geometry. -/
structure RowPorts (c : Controls) (hidden : ℕ)
    (original : List Byte) (actual surrogate : HSent) where
  start : Fin 54 → Fin 34 → ℕ
  short : Fin 54 → Fin 34 → Bool
  trueRow : ∀ i j, PhysicalRow original (start i j) (short i j)
  workRow : ∀ i j,
    PhysicalRow (bytes c hidden original) (start i j) (short i j)
  source : ∀ j, hidden ≤ j.val → ∀ i,
    ∀ b : Fin (width (short i j)),
      UnselectedRowByte hidden (hRunStart c) false 0 c.hRuns
        (start i j + b.val)
  trueValue : ∀ i j,
    (trueRow i j).row.value = sourceWords actual j i
  workValue : ∀ i j,
    (workRow i j).row.value = sourceWords surrogate j i

theorem RowPorts.word_eq (c : Controls) (hidden : ℕ)
    (original : List Byte) (actual surrogate : HSent)
    (P : RowPorts c hidden original actual surrogate)
    (hhidden : hidden ≤ 34) (j : Fin 34) (hj : hidden ≤ j.val)
    (i : Fin 54) :
    sourceWords surrogate j i = sourceWords actual j i := by
  have h := value_eq_of_unselected c hidden hhidden original
    (P.start i j) (P.short i j) (P.source j hj i)
    (P.trueRow i j) (P.workRow i j)
  exact (P.workValue i j).symm.trans (h.symm.trans (P.trueValue i j))

theorem RowPorts.entries_eq (c : Controls) (hidden : ℕ)
    (original : List Byte) (actual surrogate : HSent)
    (P : RowPorts c hidden original actual surrogate)
    (hhidden : hidden ≤ 34) :
    (∀ j : Fin 34, selected hidden j = false →
      surrogate.rPrime j = actual.rPrime j) ∧
    (∀ j : Fin 34, selected hidden j = false → ∀ i : Fin 53,
      surrogate.witness i j = actual.witness i j) := by
  constructor
  · intro j hj
    have hw := P.word_eq c hidden original actual surrogate hhidden j
      ((unselected_iff hidden j).mp hj) 0
    simpa [sourceWords, wordsOf] using hw
  · intro j hj i
    have hw := P.word_eq c hidden original actual surrogate hhidden j
      ((unselected_iff hidden j).mp hj) i.succ
    simpa [sourceWords, wordsOf] using hw

/-- Physical nonce bytes in the two parsed packets. These identities are
the local parser-extraction obligations; the packet-copy circuit supplies
the source tape, while `unselected_nonce` proves its byte equality. -/
structure NoncePorts (c : Controls) (hidden : ℕ)
    (original : List Byte) (truePacket workPacket : HParsed) where
  bound : ∀ j : Fin 34, ∀ k : Fin 64,
    c.hStart + 28496 + 64 * j.val + k.val < original.length
  trueSource : ∀ j : Fin 34, ∀ k : Fin 64,
    (Codec.chunks 34 64 truePacket.nonces) j k =
      (original[c.hStart + 28496 + 64 * j.val + k.val]?).getD 0
  workSource : ∀ j : Fin 34, ∀ k : Fin 64,
    (Codec.chunks 34 64 workPacket.nonces) j k =
      ((bytes c hidden original)[c.hStart + 28496 + 64 * j.val + k.val]?).getD 0

theorem NoncePorts.unselected_eq (c : Controls) (hidden : ℕ)
    (original : List Byte) (truePacket workPacket : HParsed)
    (P : NoncePorts c hidden original truePacket workPacket)
    (j : Fin 34) (hj : selected hidden j = false) :
    (Codec.chunks 34 64 workPacket.nonces) j =
      (Codec.chunks 34 64 truePacket.nonces) j := by
  funext k
  have hpos := P.bound j k
  have hpos' : c.hStart + 28496 + 64 * j.val + k.val <
      (bytes c hidden original).length := by rw [bytes_length]; exact hpos
  calc
    (Codec.chunks 34 64 workPacket.nonces) j k =
        ((bytes c hidden original)[c.hStart + 28496 + 64 * j.val + k.val]?).getD 0 :=
      P.workSource j k
    _ = (original[c.hStart + 28496 + 64 * j.val + k.val]?).getD 0 := by
      rw [List.getElem?_eq_getElem hpos', List.getElem?_eq_getElem hpos]
      exact congrArg (fun x : Option Byte => x.getD 0)
        (congrArg some (unselected_nonce c hidden original j k
          ((unselected_iff hidden j).mp hj) hpos))
    _ = (Codec.chunks 34 64 truePacket.nonces) j k := (P.trueSource j k).symm

/-- Physical source rows and nonce slots discharge every unselected-copy
premise of the hybrid H theorem. The remaining inputs are the selected
private affine rows, solved E/H equations, and a checked mixed multiproof. -/
theorem h_check_of_physical_surrogate {cap extra : ℕ}
    (c : Controls) (hidden : ℕ) (hhidden : hidden ≤ 34)
    (original : List Byte)
    (I : HInput) (surrogate : HParsed)
    (sentSurrogate actual placeholder : HSent)
    (hsent : sentRows (q := 34) 53 I.packet.columns = some actual)
    (eExt hExt : Fin 9795 → K)
    (P : SelectedRows (selected hidden) I placeholder actual eExt hExt)
    (rows : RowPorts c hidden original actual sentSurrogate)
    (nonces : NoncePorts c hidden original I.packet surrogate)
    (v : HPort → K)
    (hbound : Bound v V2WalletGrids.hGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      actual I.ix eExt hExt)
    (hsource : hSource.Satisfied (QuadraticLayer.input v))
    (ro : Query (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).saltBytes 32 cap →
      Out (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes extra)
    (root : Digest (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes)
    (branch : List (Digest (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes))
    (hcap : 56 * 16 ≤ cap)
    (hroot : rootOf 1008
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes I.domain = some root)
    (hpath : path I.packet = some branch)
    (hsub : ∀ i : Fin 53, i.val < 1 → ∀ j : Fin 34,
      nativeBinaryReader.contains (actual.witness i j) = true)
    (hresponse : surrogate.responses = I.packet.responses)
    (hmerkle : Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (hybridLeaves (selected hidden) (P.privateLeaf (cap := cap)) I surrogate
        sentSurrogate eExt hExt) branch) :
    check Codec.FieldBytes.gf2_128 nativeBinaryReader I.packet
      V2WalletGrids.hGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      1 I.ix eExt hExt ro 1008 I.domain = true := by
  obtain ⟨hprime, hwit⟩ := rows.entries_eq c hidden original actual
    sentSurrogate hhidden
  exact h_check_of_rows_and_multiproof (selected hidden) I surrogate
    sentSurrogate actual placeholder hsent eExt hExt P v hbound hsource
    ro root branch hcap hroot hpath hsub hresponse
    (fun j hj => nonces.unselected_eq c hidden original I.packet surrogate j hj)
    hprime hwit hmerkle

end GordieHowe.Folding.V2SignedHybridDecode
