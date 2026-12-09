-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningPrivateLeaf
public import GordieHowe.ProofSystem.Folding.V2SignedOpeningDisclosure

@[expose] public section

/-!
# The compact signed binary leaf's native 54-word input

The local block owns the R' word and 53 witness words for one selected
query. Its two affine rows determine R and fstar. The resulting 56 field
words, together with the 64-byte packet nonce, are exactly the input of the
native H leaf hash.
-/

namespace GordieHowe.Folding.V2SignedPrivateLeaf

open GordieHowe.SPBCS
open GordieHowe.QROM
open V2OpeningEquations V2OpeningPrivateLeaf
open V2AuthenticatedOpening V2SignedOpeningDisclosure
open V2OpeningBatchHorner V2SignedOpeningPair

abbrev K := GF2_128
abbrev Words := Fin 54 → K
abbrev Sent := Entries K 53 34
abbrev HGrid := Grid K 653 29 9795
abbrev HResponses := V2ResponseReplay.Responses K 653 29 10
abbrev HChallenges := V2EvaluationTranscript.Challenges K 53 11 10 32
abbrev HBatch := Batch K 53 29

/-- C++ reads row-major `R'` followed by the 53 witness values. -/
def sourceWords (sent : Sent) (j : Fin 34) : Words := wordsOf sent j

/-- Native `batch[30*i+29]` Horner loop for the 54 sent coefficients. -/
def nativeBatchCoefficients (raw : Fin (55 * 30) → K) (y : K) : Words :=
  Fin.cons
    (horner 30 (fun k => raw (rowIndex (g := 53) ⟨1, by decide⟩ k)) y)
    (fun i => horner 30 (fun k => raw (rowIndex (Fin.natAdd 2 i) k)) y)

def nativeBetaR (raw : Fin (55 * 30) → K) (y : K) : K :=
  horner 30 (fun k => raw (rowIndex (g := 53) ⟨0, by decide⟩ k)) y

theorem native_batch_coefficients (raw : Fin (55 * 30) → K) (y : K) :
    batchCoefficients (batchOf (g := 53) (s := 29) raw) y =
      nativeBatchCoefficients raw y := by
  funext i
  cases i using Fin.cases with
  | zero => simp [batchCoefficients, batchOf, nativeBatchCoefficients,
      horner_eq_batchRow]
  | succ i => simp [batchCoefficients, batchOf, nativeBatchCoefficients,
      horner_eq_batchRow]

theorem native_beta_r (raw : Fin (55 * 30) → K) (y : K) :
    batchRow (batchOf (g := 53) (s := 29) raw).r y = nativeBetaR raw y := by
  simp [batchOf, nativeBetaR, horner_eq_batchRow]

/-- Native serialized H leaf payload: nonce and then the 56 full-width
field words in the order fstar, R, R', W0, ..., W52. -/
def inputBytes (salt : MerkleSalt 64) (rf : K × K)
    (sent : Sent) (j : Fin 34) : List GordieHowe.QROM.Byte :=
  List.ofFn salt ++
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 56).ser
      (column rf sent j)

theorem inputBytes_length (salt : MerkleSalt 64) (rf : K × K)
    (sent : Sent) (j : Fin 34) :
    (inputBytes salt rf sent j).length = 960 := by
  have h := V2WalletWirePublicRunReader.rawFieldArray_bytes
    Codec.FieldBytes.gf2_128 56 (column rf sent j)
  simp [inputBytes, h]

theorem inputBytes_nonce (salt : MerkleSalt 64) (rf : K × K)
    (sent : Sent) (j : Fin 34) :
    (inputBytes salt rf sent j).take 64 = List.ofFn salt := by
  simp [inputBytes]

theorem inputBytes_words (salt : MerkleSalt 64) (rf : K × K)
    (sent : Sent) (j : Fin 34) :
    (inputBytes salt rf sent j).drop 64 =
      (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 56).ser
        (column rf sent j) := by
  simp [inputBytes]

theorem leaf_eq_of_inputBytes {cap : ℕ}
    (salt : MerkleSalt 64) (rf rf' : K × K)
    (sent sent' : Sent) (j : Fin 34)
    (h : inputBytes salt rf sent j = inputBytes salt rf' sent' j) :
    leaf (cap := cap) Codec.FieldBytes.gf2_128 salt rf sent j =
      leaf (cap := cap) Codec.FieldBytes.gf2_128 salt rf' sent' j := by
  have hc : (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 56).ser
      (column rf sent j) =
      (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 56).ser
      (column rf' sent' j) := by
    exact List.append_inj_right (by simpa only [inputBytes] using h) rfl
  simp [leaf, hc]

/-- Each accepted affine correction pair is exactly the native omitted
row pair when all 54 private words equal the parser's selected column. -/
theorem rows_iff_native
    (G : HGrid) (r : HResponses) (ch : HChallenges)
    (b : HBatch) (A : Fin 53 → Fin 619 → K)
    (placeholder actual : Sent) (ix : Fin 34 ↪ Fin (9795 - 653))
    (eExt hExt : Fin 9795 → K) (j : Fin 34)
    (base : K × K)
    (hbase : base = reconstruct G r ch b A placeholder ix eExt hExt j)
    (words : Words) (hwords : words = sourceWords actual j)
    (R fstar : K) :
    Rows base (rowCoefficients ch A)
      (batchCoefficients b (G.y (G.leaf (ix j))))
      (batchRow b.r (G.y (G.leaf (ix j))))
      (sourceWords placeholder j) words R fstar ↔
    (R, fstar) = reconstruct G r ch b A actual ix eExt hExt j := by
  have hw0 : words 0 = actual.rPrime j := by
    have hh := congrArg (fun f : Words => f 0) hwords
    simpa [sourceWords, wordsOf] using hh
  have hwi : ∀ i : Fin 53, words i.succ = actual.witness i j := by
    intro i
    have hh := congrArg (fun f : Words => f i.succ) hwords
    simpa [sourceWords, wordsOf] using hh
  have hp0 : (privateEntries placeholder j words).rPrime j = actual.rPrime j := by
    simp [privateEntries, hw0]
  have hpi : ∀ i : Fin 53,
      (privateEntries placeholder j words).witness i j = actual.witness i j := by
    intro i
    simp [privateEntries, hwi i]
  rw [← V2SignedOpeningDisclosure.reconstruct_local G r ch b A
    (privateEntries placeholder j words) actual ix eExt hExt j hp0 hpi]
  exact V2OpeningPrivateLeaf.rows_iff_native G r ch b A placeholder ix
    eExt hExt j base hbase words R fstar

/-- Accepted rows give the complete native H leaf input, including the
physical nonce. This is the exact byte sequence hashed by the native
tagged SHA leaf circuit after the tag byte. -/
theorem accepted_input
    (G : HGrid) (r : HResponses) (ch : HChallenges)
    (b : HBatch) (A : Fin 53 → Fin 619 → K)
    (placeholder actual : Sent) (ix : Fin 34 ↪ Fin (9795 - 653))
    (eExt hExt : Fin 9795 → K) (j : Fin 34)
    (salt : MerkleSalt 64) (base : K × K)
    (hbase : base = reconstruct G r ch b A placeholder ix eExt hExt j)
    (words : Words) (hwords : words = sourceWords actual j)
    (R fstar : K)
    (hrows : Rows base (rowCoefficients ch A)
      (batchCoefficients b (G.y (G.leaf (ix j))))
      (batchRow b.r (G.y (G.leaf (ix j))))
      (sourceWords placeholder j) words R fstar) :
    inputBytes salt (R, fstar) (privateEntries placeholder j words) j =
      inputBytes salt
        (reconstruct G r ch b A actual ix eExt hExt j) actual j := by
  have hp := (rows_iff_native G r ch b A placeholder actual ix eExt hExt
    j base hbase words hwords R fstar).mp hrows
  have hw0 : (privateEntries placeholder j words).rPrime j = actual.rPrime j := by
    have hh := congrArg (fun f : Words => f 0) hwords
    simpa [sourceWords, wordsOf, privateEntries] using hh
  have hwi : ∀ i : Fin 53,
      (privateEntries placeholder j words).witness i j = actual.witness i j := by
    intro i
    have hh := congrArg (fun f : Words => f i.succ) hwords
    simpa [sourceWords, wordsOf, privateEntries] using hh
  have hcol : column (R, fstar) (privateEntries placeholder j words) j =
      column (reconstruct G r ch b A actual ix eExt hExt j) actual j := by
    rw [hp]
    simp [column, hw0, hwi]
  simp only [inputBytes, hcol]

/-- The signed H packet supplies the nonce and the actual ordered sent rows.
If the 54 private word ports are bound to that parsed column, the two affine
rows are necessary and sufficient for the true omitted values. -/
theorem packet_rows_iff_native
    (I : V2SignedSolvePart.HInput)
    (actual placeholder : Sent)
    (hsent : sentRows (q := 34) 53 I.packet.columns = some actual)
    (eExt hExt : Fin 9795 → K) (j : Fin 34)
    (base : K × K)
    (hbase : base = reconstruct V2WalletGrids.hGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      placeholder I.ix eExt hExt j)
    (words : Words) (hwords : words = sourceWords actual j)
    (R fstar : K) :
    Rows base
      (rowCoefficients I.challenges
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
      (batchCoefficients I.prior.batch
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (batchRow I.prior.batch.r
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (sourceWords placeholder j) words R fstar ↔
    (R, fstar) = reconstruct V2WalletGrids.hGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      actual I.ix eExt hExt j := by
  exact rows_iff_native V2WalletGrids.hGrid I.packet.responses I.challenges
    I.prior.batch
    (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
    placeholder actual I.ix eExt hExt j base hbase words hwords R fstar

/-- Accepted compact rows reconstruct the exact 960-byte payload of the
native signed H leaf from the original parsed nonce and sent column. The
tag byte is supplied by the Merkle leaf hash protocol. -/
theorem packet_accepted_input
    (I : V2SignedSolvePart.HInput)
    (actual placeholder : Sent)
    (hsent : sentRows (q := 34) 53 I.packet.columns = some actual)
    (eExt hExt : Fin 9795 → K) (j : Fin 34)
    (base : K × K)
    (hbase : base = reconstruct V2WalletGrids.hGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      placeholder I.ix eExt hExt j)
    (words : Words) (hwords : words = sourceWords actual j)
    (R fstar : K)
    (hrows : Rows base
      (rowCoefficients I.challenges
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
      (batchCoefficients I.prior.batch
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (batchRow I.prior.batch.r
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (sourceWords placeholder j) words R fstar) :
    inputBytes ((Codec.chunks 34 64 I.packet.nonces) j)
      (R, fstar) (privateEntries placeholder j words) j =
    inputBytes ((Codec.chunks 34 64 I.packet.nonces) j)
      (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
        I.prior.batch
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
        actual I.ix eExt hExt j) actual j := by
  exact accepted_input V2WalletGrids.hGrid I.packet.responses I.challenges
    I.prior.batch
    (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
    placeholder actual I.ix eExt hExt j
    ((Codec.chunks 34 64 I.packet.nonces) j) base hbase words hwords R fstar hrows

/-- The typed private word port is bound to one column of the strict native
H parser. Each source row is itself a canonical full or short decoder. -/
def WordPortsBound (I : V2SignedSolvePart.HInput) (j : Fin 34)
    (words : Words) : Prop :=
  ∃ sent : Sent, sentRows (q := 34) 53 I.packet.columns = some sent ∧
    words = sourceWords sent j

/-- Extraction from accepted private rows to the native H input. The packet
nonce is read from `I.packet.nonces`, while the 54 values come from the
ordered parser output, with no independently supplied native column. -/
theorem extract_input
    (I : V2SignedSolvePart.HInput)
    (placeholder : Sent) (eExt hExt : Fin 9795 → K) (j : Fin 34)
    (base : K × K)
    (hbase : base = reconstruct V2WalletGrids.hGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      placeholder I.ix eExt hExt j)
    (words : Words) (hports : WordPortsBound I j words)
    (R fstar : K)
    (hrows : Rows base
      (rowCoefficients I.challenges
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
      (batchCoefficients I.prior.batch
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (batchRow I.prior.batch.r
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (sourceWords placeholder j) words R fstar) :
    ∃ sent : Sent, sentRows (q := 34) 53 I.packet.columns = some sent ∧
      inputBytes ((Codec.chunks 34 64 I.packet.nonces) j)
        (R, fstar) (privateEntries placeholder j words) j =
      inputBytes ((Codec.chunks 34 64 I.packet.nonces) j)
        (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
          I.prior.batch
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
          sent I.ix eExt hExt j) sent j := by
  obtain ⟨sent, hsent, hwords⟩ := hports
  exact ⟨sent, hsent, packet_accepted_input I sent placeholder hsent
    eExt hExt j base hbase words hwords R fstar hrows⟩

/-- The selected private leaf is exactly the native parsed leaf. This is the
form used to replace one slot of the mixed multiproof leaf list. -/
theorem packet_accepted_leaf {cap : ℕ}
    (I : V2SignedSolvePart.HInput)
    (actual placeholder : Sent)
    (hsent : sentRows (q := 34) 53 I.packet.columns = some actual)
    (eExt hExt : Fin 9795 → K) (j : Fin 34)
    (base : K × K)
    (hbase : base = reconstruct V2WalletGrids.hGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      placeholder I.ix eExt hExt j)
    (words : Words) (hwords : words = sourceWords actual j)
    (R fstar : K)
    (hrows : Rows base
      (rowCoefficients I.challenges
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
      (batchCoefficients I.prior.batch
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (batchRow I.prior.batch.r
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (sourceWords placeholder j) words R fstar) :
    leaf (cap := cap) Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 64 I.packet.nonces) j) (R, fstar)
      (privateEntries placeholder j words) j =
    leaf (cap := cap) Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 64 I.packet.nonces) j)
      (reconstruct V2WalletGrids.hGrid I.packet.responses I.challenges
        I.prior.batch
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
        actual I.ix eExt hExt j) actual j := by
  have hp := (packet_rows_iff_native I actual placeholder hsent eExt hExt j
    base hbase words hwords R fstar).mp hrows
  have hw0 : (privateEntries placeholder j words).rPrime j = actual.rPrime j := by
    have hh := congrArg (fun f : Words => f 0) hwords
    simpa [sourceWords, wordsOf, privateEntries] using hh
  have hwi : ∀ i : Fin 53,
      (privateEntries placeholder j words).witness i j = actual.witness i j := by
    intro i
    have hh := congrArg (fun f : Words => f i.succ) hwords
    simpa [sourceWords, wordsOf, privateEntries] using hh
  rw [hp]
  exact leaf_local Codec.FieldBytes.gf2_128 _ _ _
    (privateEntries placeholder j words) actual j rfl hw0 hwi

end GordieHowe.Folding.V2SignedPrivateLeaf
