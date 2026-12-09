-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedFreshReplay
public import GordieHowe.ProofSystem.Folding.V2SignedHybridAcceptance
public import GordieHowe.ProofSystem.Folding.V2SignedHybridDecode
public import GordieHowe.ProofSystem.Folding.V2SignedPublicDigestOpening
public import GordieHowe.ProofSystem.Folding.V2WalletXofCircuit

@[expose] public section

/-! The native H opening check on a newly completed signed wallet. -/

namespace GordieHowe.Folding.V2SignedFreshFinish

open GordieHowe.Folding
open V2SignedFreshCompletion V2SignedFreshReplay
open V2SignedHybridAcceptance V2SignedPrivateLeaf V2SignedPrivateOuter
open V2SignedSolvePart V2OpeningSolvePart
open V2OpeningEquations V2OpeningPrivateLeaf V2AuthenticatedOpening
open V2WalletWireSignedRows V2WalletWireSigned V2WalletWireOuterRows
open GordieHowe.SPBCS GordieHowe.QROM

abbrev K := GF2_128
abbrev Sent := Entries K 53 34

theorem columnRow_contains {K' : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K' fb} {SB : V2WalletWire.SubfieldReader K' sb}
    {flag : Bool} (row : V2WalletWireColumnRS.ColumnRow FB SB flag) :
    SB.contains row.value = flag := by
  cases row with
  | full bytes value decode outside => exact outside
  | short bytes value decode => exact SB.decode_contains bytes value decode

/-- Every value in a typed run certificate obeys the representation flag
read from the same run list at that position. -/
theorem runRows_value_contains {K' : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K' fb} {SB : V2WalletWire.SubfieldReader K' sb}
    {flag first : Bool} {runs : List (Fin (2^32))}
    (R : V2WalletWireColumnRS.RunRows FB SB maxRun fuel remaining
      flag first prev runs) :
    ∀ (i : ℕ) (tag : Bool), flagAt R i = some tag →
      ∃ x, R.values[i]? = some x ∧ SB.contains x = tag := by
  induction R with
  | done =>
      intro i tag htag
      simp [flagAt] at htag
  | @step fuel remaining flag first prev r rs rows hlen hmax hrem hzero next ih =>
      intro i tag htag
      by_cases hi : i < r.val
      · have hr : i < rows.length := by simpa [hlen] using hi
        have htag' : tag = flag := by
          simpa [flagAt, hi] using htag.symm
        subst tag
        let row := rows[i]
        refine ⟨row.value, ?_, columnRow_contains row⟩
        change (V2WalletWireColumnRS.rowsValues rows ++ next.values)[i]? = some row.value
        rw [List.getElem?_append_left (by
          simpa [V2WalletWireColumnRS.rowsValues] using hr)]
        simp [V2WalletWireColumnRS.rowsValues, row]
        exact ⟨row, List.getElem?_eq_getElem hr, rfl⟩
      · have htail : flagAt next (i - r.val) = some tag := by
          simpa [flagAt, hi] using htag
        obtain ⟨x, hx, hcontains⟩ := ih (i - r.val) tag htail
        refine ⟨x, ?_, hcontains⟩
        change (V2WalletWireColumnRS.rowsValues rows ++ next.values)[i]? = some x
        rw [List.getElem?_append_right (by
          simpa [V2WalletWireColumnRS.rowsValues, hlen] using Nat.le_of_not_gt hi)]
        simpa [V2WalletWireColumnRS.rowsValues, hlen] using hx

/-- The full/short splice preserves every unselected row-major field value,
and the strict `sentRows` reshape preserves the corresponding native
54-word column. -/
theorem unselected_words (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128
        nativeBinaryReader flag)
    (sentBase actual : Sent)
    (hbase : sentRows 53 base.rows.values = some sentBase)
    (hactual : sentRows 53
      (completeSelectedH base hidden hhidden nonceBits privateRow).rows.values =
        some actual)
    (j : Fin 34) (hj : hidden ≤ j.val) :
    sourceWords actual j = sourceWords sentBase j := by
  funext i
  let completed := completeSelectedH base hidden hhidden nonceBits privateRow
  let ix : Fin (54 * 34) := finProdFinEquiv (i, j)
  have hnot : ¬ hiddenRow hidden ix.val := by
    change ¬ ix.val % 34 < hidden
    have hix : ix.val = j.val + 34 * i.val := rfl
    omega
  have hkeep := completeSelectedH_unselected_row base hidden hhidden
    nonceBits privateRow ix.val hnot
  have hshapeBase : base.rows.values.length = 54 * 34 := by
    simpa [LayoutOf, V2WalletWireOuter.componentLayout, hOuter, hLayout]
      using V2WalletWireColumnRS.RunRows.values_length base.rows
  have hshapeActual : completed.rows.values.length = 54 * 34 := by
    simpa [completed, LayoutOf, V2WalletWireOuter.componentLayout,
      hOuter, hLayout] using
      V2WalletWireColumnRS.RunRows.values_length completed.rows
  have hgetBase : base.rows.values[ix.val]? =
      some (base.rows.values.get (Fin.cast hshapeBase.symm ix)) :=
    List.getElem?_eq_getElem (by simpa [hshapeBase] using ix.isLt)
  have hgetActual : completed.rows.values[ix.val]? =
      some (completed.rows.values.get (Fin.cast hshapeActual.symm ix)) :=
    List.getElem?_eq_getElem (by simpa [hshapeActual] using ix.isLt)
  rw [hgetActual, hgetBase] at hkeep
  have hvalue := Option.some.inj hkeep
  calc
    sourceWords actual j i =
        completed.rows.values.get (Fin.cast hshapeActual.symm ix) := by
          simpa [sourceWords, completed, ix] using
            sentRows_word_at completed.rows.values actual hshapeActual hactual i j
    _ = base.rows.values.get (Fin.cast hshapeBase.symm ix) := hvalue
    _ = sourceWords sentBase j i := by
          simpa [sourceWords, ix] using
            (sentRows_word_at base.rows.values sentBase hshapeBase hbase i j).symm

theorem unselected_salt (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128
        nativeBinaryReader flag)
    (j : Fin 34) (hj : hidden ≤ j.val) :
    (Codec.chunks 34 64
      (completeSelectedH base hidden hhidden nonceBits privateRow).nonces) j =
      (Codec.chunks 34 64 base.nonces) j := by
  funext k
  have h := completeSelectedH_unselected_nonce base hidden hhidden nonceBits
    privateRow j k hj
  change (completeSelectedH base hidden hhidden nonceBits privateRow).nonces
      (finProdFinEquiv (j, k)) = base.nonces (finProdFinEquiv (j, k))
  have hindex : (finProdFinEquiv (j, k) : Fin (34 * 64)) =
      ⟨64 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩ := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.add_comm]
  calc
    (completeSelectedH base hidden hhidden nonceBits privateRow).nonces
        (finProdFinEquiv (j, k)) =
      (completeSelectedH base hidden hhidden nonceBits privateRow).nonces
        ⟨64 * j.val + k.val, by
          have := j.isLt; have := k.isLt
          simp [LayoutOf, V2WalletWireOuter.componentLayout, hOuter, hLayout]
          omega⟩ := congrArg _ hindex
    _ = base.nonces ⟨64 * j.val + k.val, by
          have := j.isLt; have := k.isLt
          simp [LayoutOf, V2WalletWireOuter.componentLayout, hOuter, hLayout]
          omega⟩ := h
    _ = base.nonces (finProdFinEquiv (j, k)) := (congrArg _ hindex).symm

/-- The selected first witness row is short by the public H run tag; the
Boolean/Frobenius canonical gate therefore enforces its native subfield
membership on the parsed completed packet. -/
theorem selected_subfield (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (payload : Fin 34 → PayloadBits)
    (G : GatedPort base hidden payload)
    (hfirstShort : ∀ j : Fin 34, j.val < hidden → G.short j 1 = true)
    (actual : Sent)
    (hactual : sentRows 53
      (completeSelectedH base hidden hhidden nonceBits G.canonicalPort.row).rows.values =
        some actual)
    (j : Fin 34) (hj : j.val < hidden) :
    nativeBinaryReader.contains (actual.witness 0 j) = true := by
  have hwords := completeSelected_sourceWords_bits base hidden hhidden
    nonceBits G.canonicalPort.row payload G.canonicalPort.row_value
    actual hactual j hj
  have hw := congrFun hwords (⟨1, by decide⟩ : Fin 54)
  have hfield := canonicalGates_sound (G.short j) (payload j) (G.cells j)
    (G.inverse j) (G.bind j) (G.canonical j) (⟨1, by decide⟩ : Fin 54)
  have hvalue : actual.witness 0 j = privateWords (payload j) 1 := by
    simpa [sourceWords, wordsOf] using hw
  rw [hvalue]
  simpa [hfirstShort j hj] using hfield

theorem completed_subfield (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (payload : Fin 34 → PayloadBits)
    (G : GatedPort base hidden payload)
    (hfirstShort : ∀ j : Fin 34, j.val < hidden → G.short j 1 = true)
    (sentBase actual : Sent)
    (hbase : sentRows 53 base.rows.values = some sentBase)
    (hactual : sentRows 53
      (completeSelectedH base hidden hhidden nonceBits G.canonicalPort.row).rows.values =
        some actual)
    (hbaseSub : ∀ j : Fin 34,
      nativeBinaryReader.contains (sentBase.witness 0 j) = true) :
    ∀ j : Fin 34,
      nativeBinaryReader.contains (actual.witness 0 j) = true := by
  intro j
  by_cases hj : j.val < hidden
  · exact selected_subfield base hidden hhidden nonceBits payload G
      hfirstShort actual hactual j hj
  · have hwords := unselected_words base hidden hhidden nonceBits
      G.canonicalPort.row sentBase actual hbase hactual j (by omega)
    have hw := congrFun hwords (⟨1, by decide⟩ : Fin 54)
    have hvalue : actual.witness 0 j = sentBase.witness 0 j := by
      simpa [sourceWords, wordsOf] using hw
    rw [hvalue]
    exact hbaseSub j

/-- The selected rows of the newly serialized H packet supply the exact
private row witness consumed by the mixed Merkle opening theorem. The
baseline and two affine equations are the local payload gate constraints. -/
noncomputable def selectedRowsOfGates (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (payload : Fin 34 → PayloadBits)
    (G : GatedPort base hidden payload)
    (I : V2SignedSolvePart.HInput)
    (placeholder actual : Sent)
    (hactual : sentRows 53
      (completeSelectedH base hidden hhidden nonceBits G.canonicalPort.row).rows.values =
        some actual)
    (eExt hExt : Fin 9795 → K)
    (baseRF : Fin 34 → K × K)
    (hbaseRF : ∀ j : Fin 34, j.val < hidden →
      baseRF j = reconstruct V2WalletGrids.hGrid I.packet.responses
        I.challenges I.prior.batch
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
        placeholder I.ix eExt hExt j)
    (hgates : ∀ j : Fin 34, j.val < hidden →
      PayloadGates (baseRF j)
        (rowCoefficients I.challenges
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
        (batchCoefficients I.prior.batch
          (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
        (batchRow I.prior.batch.r
          (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
        (sourceWords placeholder j) (payload j) (G.cells j)) :
    SelectedRows (V2SignedHybridDecode.selected hidden) I placeholder actual eExt hExt where
  base := baseRF
  words := fun j => privateWords (payload j)
  r := fun j => payloadValue (payload j) 1
  fstar := fun j => payloadValue (payload j) 0
  base_eq := by
    intro j hj
    exact hbaseRF j (by simpa [V2SignedHybridDecode.selected] using hj)
  words_eq := by
    intro j hj
    have hj' : j.val < hidden := by
      simpa [V2SignedHybridDecode.selected] using hj
    exact (completeSelected_sourceWords_bits base hidden hhidden nonceBits
      G.canonicalPort.row payload G.canonicalPort.row_value actual hactual j hj').symm
  rows := by
    intro j hj
    have hj' : j.val < hidden := by
      simpa [V2SignedHybridDecode.selected] using hj
    exact ((payloadGates_iff_rows (baseRF j)
      (rowCoefficients I.challenges
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
      (batchCoefficients I.prior.batch
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (batchRow I.prior.batch.r
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (sourceWords placeholder j) (payload j) (G.cells j)).mp
      (hgates j hj')).2

/-- The verifier's public digest multiproof is enough for the mixed leaf
opening. Only the selected leaf digests need a private SHA circuit binding. -/
theorem hybrid_multiproof_of_digest {cap extra : ℕ}
    (selected : Fin 34 → Bool)
    (I : V2SignedSolvePart.HInput) (surrogate : HParsed)
    (sentSurrogate actual placeholder : Sent)
    (eExt hExt : Fin 9795 → K)
    (P : SelectedRows selected I placeholder actual eExt hExt)
    (ro : Query (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).saltBytes 32 cap →
      Out (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes extra)
    (root : Digest (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes)
    (branch : List (Digest (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes))
    (claimed : Fin 34 → Digest
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes)
    (hbind : ∀ j : Fin 34, selected j = true →
      claimed j = V2SignedPublicDigestOpening.hashLeaf ro
        (P.privateLeaf (cap := cap) j))
    (hchecked : V2SignedPublicDigestOpening.DigestCheck ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (List.ofFn fun j => if selected j then claimed j else
        V2SignedPublicDigestOpening.hashLeaf ro
          (leaf Codec.FieldBytes.gf2_128
            ((Codec.chunks 34 64 surrogate.nonces) j)
            (reconstruct V2WalletGrids.hGrid surrogate.responses I.challenges
              I.prior.batch
              (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
              sentSurrogate I.ix eExt hExt j) sentSurrogate j)) branch) :
    Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (hybridLeaves selected (P.privateLeaf (cap := cap)) I surrogate
        sentSurrogate eExt hExt) branch := by
  exact V2SignedPublicDigestOpening.mixed_check ro _ root (positions I.ix)
    selected claimed (P.privateLeaf (cap := cap))
    (fun j => leaf Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 64 surrogate.nonces) j)
      (reconstruct V2WalletGrids.hGrid surrogate.responses I.challenges
        I.prior.batch
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
        sentSurrogate I.ix eExt hExt j) sentSurrogate j)
    branch hbind hchecked

/-- The selected digest binding is exactly the SHA-256 circuit's 961-byte
tagged leaf message when the verifier oracle is the native wallet hash. -/
theorem selected_private_sha_digest {cap extra : ℕ}
    (I : V2SignedSolvePart.HInput)
    (selected : Fin 34 → Bool) (placeholder actual : Sent)
    (eExt hExt : Fin 9795 → K)
    (P : SelectedRows selected I placeholder actual eExt hExt)
    (hcap : 56 * 16 ≤ cap) (j : Fin 34) :
    V2SignedPublicDigestOpening.hashLeaf
      (V2WalletHash.oracle (kS := 32) (cap := cap) (extra := extra))
      (P.privateLeaf (cap := cap) j) =
    V2WalletHash.SHA256.digest
      (1 :: inputBytes ((Codec.chunks 34 64 I.packet.nonces) j)
        (P.r j, P.fstar j)
        (privateEntries placeholder j (P.words j)) j) := by
  exact V2SignedPublicDigestOpening.native_leaf_digest hcap
    ((Codec.chunks 34 64 I.packet.nonces) j)
    (P.r j, P.fstar j)
    (privateEntries placeholder j (P.words j)) j

theorem selected_private_sha_digest_trim {cap extra grant : ℕ}
    (I : V2SignedSolvePart.HInput)
    (selected : Fin 34 → Bool) (placeholder actual : Sent)
    (eExt hExt : Fin 9795 → K)
    (P : SelectedRows selected I placeholder actual eExt hExt)
    (hcap : 56 * 16 ≤ cap) (j : Fin 34) :
    V2SignedPublicDigestOpening.hashLeaf
      (V2EvaluationTranscript.trim (grant := grant)
        (V2WalletHash.oracle (kN := 64) (kS := 32) (cap := cap)
          (extra := extra + grant)))
      (P.privateLeaf (cap := cap) j) =
    V2WalletHash.SHA256.digest
      (1 :: inputBytes ((Codec.chunks 34 64 I.packet.nonces) j)
        (P.r j, P.fstar j)
        (privateEntries placeholder j (P.words j)) j) := by
  rw [V2WalletXofCircuit.trim_oracle]
  exact selected_private_sha_digest I selected placeholder actual eExt hExt P hcap j

/-- A public digest multiproof and the local selected-column gate rows imply
the stock H opening check on the freshly serialized packet. The four packet
equalities are supplied by `h_load_packet_of_cert` after the successful
completed load. The remaining root, path, and multiproof facts are public
authentication checks. -/
theorem completed_h_check {cap extra : ℕ}
    (base : HCert) (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (payload : Fin 34 → PayloadBits)
    (G : GatedPort base hidden payload)
    (I : V2SignedSolvePart.HInput)
    (surrogate : HParsed) (sentBase actual placeholder : Sent)
    (hbase : sentRows 53 base.rows.values = some sentBase)
    (hactual : sentRows 53
      (completeSelectedH base hidden hhidden nonceBits G.canonicalPort.row).rows.values =
        some actual)
    (hpacketColumns : I.packet.columns =
      (completeSelectedH base hidden hhidden nonceBits G.canonicalPort.row).rows.values)
    (hpacketNonces : I.packet.nonces =
      (completeSelectedH base hidden hhidden nonceBits G.canonicalPort.row).nonces)
    (hpacketResponses : I.packet.responses = base.responses)
    (hsurrogateResponses : surrogate.responses = base.responses)
    (hsurrogateNonces : surrogate.nonces = base.nonces)
    (hfirstShort : ∀ j : Fin 34, j.val < hidden → G.short j 1 = true)
    (hbaseSub : ∀ j : Fin 34,
      nativeBinaryReader.contains (sentBase.witness 0 j) = true)
    (eExt hExt : Fin 9795 → K)
    (baseRF : Fin 34 → K × K)
    (hbaseRF : ∀ j : Fin 34, j.val < hidden →
      baseRF j = reconstruct V2WalletGrids.hGrid I.packet.responses
        I.challenges I.prior.batch
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
        placeholder I.ix eExt hExt j)
    (hgates : ∀ j : Fin 34, j.val < hidden →
      PayloadGates (baseRF j)
        (rowCoefficients I.challenges
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
        (batchCoefficients I.prior.batch
          (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
        (batchRow I.prior.batch.r
          (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
        (sourceWords placeholder j) (payload j) (G.cells j))
    (ro : Query (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).saltBytes 32 cap →
      Out (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes extra)
    (root : Digest (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes)
    (branch : List (Digest (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes))
    (hcap : 56 * 16 ≤ cap)
    (hroot : rootOf 1008
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes I.domain = some root)
    (hpath : path I.packet = some branch)
    (claimed : Fin 34 → Digest
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes)
    (hbind : ∀ j : Fin 34,
      V2SignedHybridDecode.selected hidden j = true →
      claimed j = V2SignedPublicDigestOpening.hashLeaf ro
        ((selectedRowsOfGates base hidden hhidden nonceBits payload G I
          placeholder actual hactual eExt hExt baseRF hbaseRF hgates).privateLeaf
            (cap := cap) j))
    (hchecked : V2SignedPublicDigestOpening.DigestCheck ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (List.ofFn fun j => if V2SignedHybridDecode.selected hidden j then claimed j else
        V2SignedPublicDigestOpening.hashLeaf ro
          (leaf Codec.FieldBytes.gf2_128
            ((Codec.chunks 34 64 surrogate.nonces) j)
            (reconstruct V2WalletGrids.hGrid surrogate.responses I.challenges
              I.prior.batch
              (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
              sentBase I.ix eExt hExt j) sentBase j)) branch) :
    check Codec.FieldBytes.gf2_128 nativeBinaryReader I.packet
      V2WalletGrids.hGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      1 I.ix eExt hExt ro 1008 I.domain = true := by
  let completed := completeSelectedH base hidden hhidden nonceBits G.canonicalPort.row
  let P := selectedRowsOfGates base hidden hhidden nonceBits payload G I
    placeholder actual hactual eExt hExt baseRF hbaseRF hgates
  have hmerkle : Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (hybridLeaves (V2SignedHybridDecode.selected hidden)
        (P.privateLeaf (cap := cap)) I surrogate sentBase eExt hExt) branch :=
    hybrid_multiproof_of_digest (V2SignedHybridDecode.selected hidden) I
      surrogate sentBase actual placeholder eExt hExt P ro root branch
      claimed hbind hchecked
  have hsent : sentRows 53 I.packet.columns = some actual := by
    rw [hpacketColumns]
    exact hactual
  have hsub : ∀ i : Fin 53, i.val < 1 → ∀ j : Fin 34,
      nativeBinaryReader.contains (actual.witness i j) = true := by
    intro i hi j
    have hi0 : i = 0 := Fin.ext (by omega)
    subst i
    exact completed_subfield base hidden hhidden nonceBits payload G
      hfirstShort sentBase actual hbase hactual hbaseSub j
  have hresponse : surrogate.responses = I.packet.responses := by
    exact hsurrogateResponses.trans hpacketResponses.symm
  have hsalt : ∀ j : Fin 34,
      V2SignedHybridDecode.selected hidden j = false →
      (Codec.chunks 34 64 surrogate.nonces) j =
        (Codec.chunks 34 64 I.packet.nonces) j := by
    intro j hj
    have hj' := (V2SignedHybridDecode.unselected_iff hidden j).mp hj
    rw [hsurrogateNonces, hpacketNonces]
    exact (unselected_salt base hidden hhidden nonceBits G.canonicalPort.row j hj').symm
  have hwords : ∀ j : Fin 34,
      V2SignedHybridDecode.selected hidden j = false →
      sourceWords sentBase j = sourceWords actual j := by
    intro j hj
    exact (unselected_words base hidden hhidden nonceBits G.canonicalPort.row
      sentBase actual hbase hactual j
      ((V2SignedHybridDecode.unselected_iff hidden j).mp hj)).symm
  have hprime : ∀ j : Fin 34,
      V2SignedHybridDecode.selected hidden j = false →
      sentBase.rPrime j = actual.rPrime j := by
    intro j hj
    have h := congrFun (hwords j hj) 0
    simpa [sourceWords, wordsOf] using h
  have hwit : ∀ j : Fin 34,
      V2SignedHybridDecode.selected hidden j = false → ∀ i : Fin 53,
      sentBase.witness i j = actual.witness i j := by
    intro j hj i
    have h := congrFun (hwords j hj) i.succ
    simpa [sourceWords, wordsOf] using h
  have hhybrid := hybridLeaves_eq_native
    (V2SignedHybridDecode.selected hidden) (P.privateLeaf (cap := cap))
    I surrogate sentBase actual eExt hExt hresponse hsalt hprime hwit
    (fun j hj => P.privateLeaf_eq_native hsent j hj)
  have hleaves :
      hybridLeaves (V2SignedHybridDecode.selected hidden)
        (P.privateLeaf (cap := cap)) I surrogate sentBase eExt hExt =
      leaves Codec.FieldBytes.gf2_128 I.packet V2WalletGrids.hGrid
        I.challenges I.prior.batch
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
        actual I.ix eExt hExt := hhybrid
  have hmerkle' : Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
      root (positions I.ix)
      (leaves Codec.FieldBytes.gf2_128 I.packet V2WalletGrids.hGrid
        I.challenges I.prior.batch
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
        actual I.ix eExt hExt) branch := by
    rw [← hleaves]
    exact hmerkle
  have hsent' : sentRows (q :=
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).nreq)
      53 I.packet.columns = some actual := by
    simpa [V2WalletWireOuter.componentLayout, hLayout] using hsent
  unfold check
  rw [hsent', hroot, hpath]
  apply decide_eq_true_eq.mpr
  exact ⟨hcap, by decide, by decide, hsub, hmerkle'⟩

/-- The verifier's final Boolean decision uses the proven H opening check
and its independently checked sumcheck endpoint on the same loaded input. -/
theorem h_finish_of_sumcheck_and_opening {cap extra : ℕ}
    (I : V2SignedSolvePart.HInput)
    (eExt hExt : Fin 9795 → K)
    (ro : Query (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout).saltBytes 32 cap →
      Out (V2WalletWireOuter.componentLayout 16 hOuter hLayout).digestBytes extra)
    (hsum : sumcheckAccepts 34
      (by decide : 34 + 619 ≤ 653)
      I.packet.responses I.challenges I.prior.target)
    (hopen : check Codec.FieldBytes.gf2_128 nativeBinaryReader I.packet
      V2WalletGrids.hGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      1 I.ix eExt hExt ro 1008 I.domain = true) :
    V2OpeningReplay.finish
      (L := V2WalletWireOuter.componentLayout 16 hOuter hLayout)
      Codec.FieldBytes.gf2_128 nativeBinaryReader
      V2WalletGrids.hGrid 34 (by decide : 34 + 619 ≤ 653) 1
      1008 ro
      ⟨some I, eExt, hExt⟩ = true := by
  simp only [V2OpeningReplay.finish, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hsum, hopen⟩

end GordieHowe.Folding.V2SignedFreshFinish
