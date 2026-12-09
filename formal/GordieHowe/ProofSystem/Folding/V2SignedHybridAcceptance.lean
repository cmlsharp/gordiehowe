-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedSurrogateSeal
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateLeaf

@[expose] public section

/-! One binary wallet opening with circuit leaves in selected slots and
ordinary native reconstructed leaves everywhere else. -/

namespace GordieHowe.Folding.V2SignedHybridAcceptance

open GordieHowe.QROM GordieHowe.SPBCS
open V2OpeningEquations V2AuthenticatedOpening V2SignedOpeningDisclosure
open V2SignedSolvePart V2SignedPrivateLeaf
open V2WalletWireSigned
open V2OpeningSolvePart
open V2OpeningPrivateLeaf

abbrev K := GF2_128
abbrev HParsed := V2WalletWire.Parsed K
  (V2WalletWireOuter.componentLayout 16 hOuter hLayout)
abbrev HSent := Entries K 53 34

def hybridLeaves {cap : ℕ} (selected : Fin 34 → Bool)
    (privateLeaf : Fin 34 → MerkleLeaf 64 cap)
    (I : HInput) (surrogate : HParsed) (sentSurrogate : HSent)
    (eExt hExt : Fin 9795 → K) : List (MerkleLeaf 64 cap) :=
  List.ofFn fun j =>
    if selected j then privateLeaf j else
      leaf Codec.FieldBytes.gf2_128
        ((Codec.chunks 34 64 surrogate.nonces) j)
        (reconstruct V2WalletGrids.hGrid surrogate.responses I.challenges
          I.prior.batch
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
          sentSurrogate I.ix eExt hExt j) sentSurrogate j

/-- The mixed public/private leaf array is exactly the native array from the
original parsed wallet. The selected equality is provided by the private
54-word/two-row leaf circuit; the other equalities follow from copied bytes. -/
theorem hybridLeaves_eq_native {cap : ℕ}
    (selected : Fin 34 → Bool)
    (privateLeaf : Fin 34 → MerkleLeaf 64 cap)
    (I : HInput) (surrogate : HParsed)
    (sentSurrogate actual : HSent)
    (eExt hExt : Fin 9795 → K)
    (hresponse : surrogate.responses = I.packet.responses)
    (hsalt : ∀ j : Fin 34, selected j = false →
      (Codec.chunks 34 64 surrogate.nonces) j =
        (Codec.chunks 34 64 I.packet.nonces) j)
    (hprime : ∀ j : Fin 34, selected j = false →
      sentSurrogate.rPrime j = actual.rPrime j)
    (hwit : ∀ j : Fin 34, selected j = false → ∀ i : Fin 53,
      sentSurrogate.witness i j = actual.witness i j)
    (hprivate : ∀ j : Fin 34, selected j = true →
      privateLeaf j = leaf (cap := cap) Codec.FieldBytes.gf2_128
        ((Codec.chunks 34 64 I.packet.nonces) j)
        (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
          I.prior.batch
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
          actual I.ix eExt hExt j) actual j) :
    hybridLeaves selected privateLeaf I surrogate sentSurrogate eExt hExt =
      List.ofFn (fun j : Fin 34 =>
        leaf (cap := cap) Codec.FieldBytes.gf2_128
          ((Codec.chunks 34 64 I.packet.nonces) j)
          (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
            I.prior.batch
            (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
            actual I.ix eExt hExt j) actual j) := by
  apply List.ofFn_inj.mpr
  funext j
  by_cases hj : selected j = true
  · simpa only [hj, ↓reduceIte] using hprivate j hj
  · have hf : selected j = false := Bool.eq_false_iff.mpr hj
    simp only [hf, ↓reduceIte]
    rw [hresponse]
    rw [reconstruct_local V2WalletGrids.hGrid I.packet.responses I.challenges
      I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      sentSurrogate actual I.ix eExt hExt j (hprime j hf) (hwit j hf)]
    exact leaf_local Codec.FieldBytes.gf2_128 _ _ _ sentSurrogate actual j
      (hsalt j hf) (hprime j hf) (hwit j hf)

/-- A checked mixed multiproof, selected private leaf equations, and copied
unselected H columns imply the exact stock native H opening check. -/
theorem h_check_of_hybrid {cap extra : ℕ}
    (selected : Fin 34 → Bool)
    (privateLeaf : Fin 34 → MerkleLeaf 64 cap)
    (I : HInput) (surrogate : HParsed)
    (sentSurrogate actual : HSent)
    (hsent : sentRows (q := 34) 53 I.packet.columns = some actual)
    (eExt hExt : Fin 9795 → K)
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
    (hsalt : ∀ j : Fin 34, selected j = false →
      (Codec.chunks 34 64 surrogate.nonces) j =
        (Codec.chunks 34 64 I.packet.nonces) j)
    (hprime : ∀ j : Fin 34, selected j = false →
      sentSurrogate.rPrime j = actual.rPrime j)
    (hwit : ∀ j : Fin 34, selected j = false → ∀ i : Fin 53,
      sentSurrogate.witness i j = actual.witness i j)
    (hprivate : ∀ j : Fin 34, selected j = true →
      privateLeaf j = leaf (cap := cap) Codec.FieldBytes.gf2_128
        ((Codec.chunks 34 64 I.packet.nonces) j)
        (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
          I.prior.batch
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
          actual I.ix eExt hExt j) actual j)
    (hmerkle : Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (hybridLeaves selected privateLeaf I surrogate sentSurrogate eExt hExt)
      branch) :
    check Codec.FieldBytes.gf2_128 nativeBinaryReader I.packet
      V2WalletGrids.hGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      1 I.ix eExt hExt ro 1008 I.domain = true := by
  have hhybrid := hybridLeaves_eq_native selected privateLeaf I surrogate
    sentSurrogate actual eExt hExt hresponse hsalt hprime hwit hprivate
  have hrf := h_sound I.packet.responses I.challenges I.prior.batch
    (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
    actual I.ix eExt hExt v hbound hsource
  have hlist :
      (List.ofFn fun j : Fin 34 => leaf (cap := cap) Codec.FieldBytes.gf2_128
        ((Codec.chunks 34 64 I.packet.nonces) j)
        (v (.r j), v (.fstar j)) actual j) =
      (List.ofFn fun j : Fin 34 => leaf (cap := cap) Codec.FieldBytes.gf2_128
        ((Codec.chunks 34 64 I.packet.nonces) j)
        (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
          I.prior.batch
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
          actual I.ix eExt hExt j) actual j) := by
    apply congrArg List.ofFn
    funext j
    exact congrArg (fun rf => leaf (cap := cap) Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 64 I.packet.nonces) j) rf actual j) (hrf j)
  have hmerkle' : Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (List.ofFn fun j : Fin 34 => leaf (cap := cap) Codec.FieldBytes.gf2_128
        ((Codec.chunks 34 64 I.packet.nonces) j)
        (v (.r j), v (.fstar j)) actual j) branch := by
    have hnative : Multiproof.format.Check ro
        (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
        root (positions I.ix)
        (List.ofFn fun j : Fin 34 => leaf (cap := cap) Codec.FieldBytes.gf2_128
          ((Codec.chunks 34 64 I.packet.nonces) j)
          (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
            I.prior.batch
            (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
            actual I.ix eExt hExt j) actual j) branch :=
      hhybrid ▸ hmerkle
    exact hlist.symm ▸ hnative
  exact h_check_of_disclosed I actual hsent eExt hExt v hbound hsource
    ro root branch hcap hroot hpath hsub hmerkle'

/-- The selected H leaf source is the concrete 54-word private circuit:
each query receives one baseline, the original word ports, two corrected
omitted values, and the two affine constraints. -/
structure SelectedRows
    (selected : Fin 34 → Bool) (I : HInput)
    (placeholder actual : HSent) (eExt hExt : Fin 9795 → K) where
  base : Fin 34 → K × K
  words : Fin 34 → V2SignedPrivateLeaf.Words
  r : Fin 34 → K
  fstar : Fin 34 → K
  base_eq : ∀ j, selected j = true →
    base j = reconstruct V2WalletGrids.hGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      placeholder I.ix eExt hExt j
  words_eq : ∀ j, selected j = true →
    words j = V2SignedPrivateLeaf.sourceWords actual j
  rows : ∀ j, selected j = true →
    Rows (base j)
      (rowCoefficients I.challenges
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
      (batchCoefficients I.prior.batch
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (batchRow I.prior.batch.r
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (V2SignedPrivateLeaf.sourceWords placeholder j)
      (words j) (r j) (fstar j)

def SelectedRows.privateLeaf {cap : ℕ}
    {selected : Fin 34 → Bool} {I : HInput}
    {placeholder actual : HSent} {eExt hExt : Fin 9795 → K}
    (P : SelectedRows selected I placeholder actual eExt hExt)
    (j : Fin 34) : MerkleLeaf 64 cap :=
  leaf Codec.FieldBytes.gf2_128
    ((Codec.chunks 34 64 I.packet.nonces) j)
    (P.r j, P.fstar j)
    (privateEntries placeholder j (P.words j)) j

theorem SelectedRows.privateLeaf_eq_native {cap : ℕ}
    {selected : Fin 34 → Bool} {I : HInput}
    {placeholder actual : HSent} {eExt hExt : Fin 9795 → K}
    (P : SelectedRows selected I placeholder actual eExt hExt)
    (hsent : sentRows (q := 34) 53 I.packet.columns = some actual)
    (j : Fin 34) (hj : selected j = true) :
    P.privateLeaf (cap := cap) j =
      leaf (cap := cap) Codec.FieldBytes.gf2_128
        ((Codec.chunks 34 64 I.packet.nonces) j)
        (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
          I.prior.batch
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
          actual I.ix eExt hExt j) actual j := by
  exact V2SignedPrivateLeaf.packet_accepted_leaf I actual placeholder hsent
    eExt hExt j (P.base j) (P.base_eq j hj)
    (P.words j) (P.words_eq j hj)
    (P.r j) (P.fstar j) (P.rows j hj)

/-- The complete H hybrid acceptance statement. Every selected leaf comes
from its two private affine rows and 54 packet word ports; every public leaf
comes from the surrogate replay. A successful mixed multiproof therefore
implies the original native H opening check. -/
theorem h_check_of_rows_and_multiproof {cap extra : ℕ}
    (selected : Fin 34 → Bool)
    (I : HInput) (surrogate : HParsed)
    (sentSurrogate actual placeholder : HSent)
    (hsent : sentRows (q := 34) 53 I.packet.columns = some actual)
    (eExt hExt : Fin 9795 → K)
    (P : SelectedRows selected I placeholder actual eExt hExt)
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
    (hsalt : ∀ j : Fin 34, selected j = false →
      (Codec.chunks 34 64 surrogate.nonces) j =
        (Codec.chunks 34 64 I.packet.nonces) j)
    (hprime : ∀ j : Fin 34, selected j = false →
      sentSurrogate.rPrime j = actual.rPrime j)
    (hwit : ∀ j : Fin 34, selected j = false → ∀ i : Fin 53,
      sentSurrogate.witness i j = actual.witness i j)
    (hmerkle : Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (hybridLeaves selected (P.privateLeaf (cap := cap)) I surrogate
        sentSurrogate eExt hExt) branch) :
    check Codec.FieldBytes.gf2_128 nativeBinaryReader I.packet
      V2WalletGrids.hGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      1 I.ix eExt hExt ro 1008 I.domain = true := by
  exact h_check_of_hybrid selected (P.privateLeaf (cap := cap)) I surrogate
    sentSurrogate actual hsent eExt hExt v hbound hsource ro root branch hcap
    hroot hpath hsub hresponse hsalt hprime hwit
    (fun j hj => P.privateLeaf_eq_native hsent j hj) hmerkle

end GordieHowe.Folding.V2SignedHybridAcceptance
