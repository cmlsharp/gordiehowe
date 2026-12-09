-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireSignedCopy
public import GordieHowe.ProofSystem.Folding.V2SignedHLinear

@[expose] public section

/-! Public Merkle disclosure on the exact parsed A/H opening packets. -/

namespace GordieHowe.Folding.V2SignedOpeningDisclosure

open GordieHowe.QROM GordieHowe.SPBCS
open V2SignedSolvePart V2OpeningEquations V2OpeningSolvePart
open V2AuthenticatedOpening V2WalletWireSigned
open V2WalletWireOuterRows V2WalletWireParseRows

abbrev Byte := GordieHowe.QROM.Byte

theorem rootOf_prefix (offset k : ℕ) (pre : List Byte)
    (hpre : pre.length = offset) (root : Fin k → Byte)
    (tail : List Byte) :
    rootOf offset k (proofOfList (pre ++ List.ofFn root ++ tail)) = some root := by
  let preVector : Fin offset → Byte := fun i => pre.get
    ⟨i.val, by rw [hpre]; exact i.isLt⟩
  have hvec : List.ofFn preVector = pre :=
    WalletBlockRouting.reindex_get pre hpre
  rw [← hvec]
  simp [rootOf, proofOfList_bytes, Enc.takeFin_append]

theorem checkedSlice_prefix (offset k : ℕ) (pre : List Byte)
    (hpre : pre.length = offset) (root : Fin k → Byte)
    (tail : List Byte) :
    V2WalletWireNativeTranscript.checkedSlice
      (pre ++ List.ofFn root ++ tail) offset k = some (List.ofFn root) := by
  simp [V2WalletWireNativeTranscript.checkedSlice, List.drop_append,
    List.take_append, hpre, List.length_ofFn]

def hRootPrefix (h : V2WalletWireSignedRows.HCert) : List Byte :=
  (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128
    hOuter.batchMessageElts.sum).ser h.batch ++
  (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 hOuter.linkMuElts).ser h.mu ++
  List.ofFn h.advice ++
  (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 hOuter.linkGkrElts).ser h.gkr

theorem hRootPrefix_length (h : V2WalletWireSignedRows.HCert) :
    (hRootPrefix h).length = 1008 := by
  have hlen := V2WalletWirePublicRunReader.rawFieldArray_bytes
    Codec.FieldBytes.gf2_128 hOuter.batchMessageElts.sum h.batch
  have hmu := V2WalletWirePublicRunReader.rawFieldArray_bytes
    Codec.FieldBytes.gf2_128 hOuter.linkMuElts h.mu
  have hgkr := V2WalletWirePublicRunReader.rawFieldArray_bytes
    Codec.FieldBytes.gf2_128 hOuter.linkGkrElts h.gkr
  simp only [hRootPrefix, List.length_append, List.length_ofFn] at ⊢
  rw [hlen, hmu, hgkr]
  norm_num [hOuter]

theorem h_section_root_split (h : V2WalletWireSignedRows.HCert) :
    ∃ tail : List Byte, h.section = hRootPrefix h ++ List.ofFn h.root ++ tail := by
  let tail := (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128
      (V2WalletWireOuter.sumcheckFields hOuter)).ser h.sumcheck ++
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 hOuter.packed).ser h.packed ++
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 hOuter.extension).ser h.extension ++
    (V2ResponseReplay.responseCodec Codec.FieldBytes.gf2_128
      (LayoutOf 16 hOuter hLayout).block (LayoutOf 16 hOuter hLayout).polyS
      (LayoutOf 16 hOuter hLayout).nk).ser h.responses ++
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128
      (LayoutOf 16 hOuter hLayout).quad0).ser h.quad0 ++
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128
      (LayoutOf 16 hOuter hLayout).quad2).ser h.quad2 ++
    List.ofFn h.nonces ++ h.rows.bytes ++
    V2WalletWirePublicLayout.u32Bytes h.siblings ++ List.ofFn h.digest
  let pre := outerVector Codec.FieldBytes.gf2_128 hOuter
    h.batch h.mu h.advice h.gkr h.root h.sumcheck h.packed h.extension
  let suffix := componentTail Codec.FieldBytes.gf2_128 nativeBinaryReader
    (LayoutOf 16 hOuter hLayout) h.responses h.quad0 h.quad2 h.nonces
    h.rows h.siblings h.digest []
  have hfront : h.section = List.ofFn pre ++ suffix := by
    exact componentBytes_eq_pre_append Codec.FieldBytes.gf2_128
      nativeBinaryReader (LayoutOf 16 hOuter hLayout) pre h.responses
      h.quad0 h.quad2 h.nonces h.rows h.siblings h.digest []
  have hout : List.ofFn pre = outerBytes Codec.FieldBytes.gf2_128 hOuter
      h.batch h.mu h.advice h.gkr h.root h.sumcheck h.packed h.extension := by
    exact outerVector_bytes Codec.FieldBytes.gf2_128 hOuter
      h.batch h.mu h.advice h.gkr h.root h.sumcheck h.packed h.extension
  have hsection : h.section =
      outerBytes Codec.FieldBytes.gf2_128 hOuter
        h.batch h.mu h.advice h.gkr h.root h.sumcheck h.packed h.extension ++ suffix :=
    hfront.trans (congrArg (fun x : List Byte => x ++ suffix) hout)
  refine ⟨tail, ?_⟩
  rw [hsection]
  simp [outerBytes, componentTail, hRootPrefix, tail, suffix, List.append_assoc]

theorem h_rootOf_cert (h : V2WalletWireSignedRows.HCert) :
    rootOf 1008 32 (proofOfList h.section) = some h.root := by
  obtain ⟨tail, hsplit⟩ := h_section_root_split h
  rw [hsplit]
  exact rootOf_prefix 1008 32 (hRootPrefix h) (hRootPrefix_length h) h.root tail

theorem h_rootSlice_cert (h : V2WalletWireSignedRows.HCert) :
    V2WalletWireNativeTranscript.checkedSlice h.section 1008 32 =
      some (List.ofFn h.root) := by
  obtain ⟨tail, hsplit⟩ := h_section_root_split h
  rw [hsplit]
  exact checkedSlice_prefix 1008 32 (hRootPrefix h) (hRootPrefix_length h) h.root tail

def aRootPrefix (a : V2WalletWireSignedRows.ACert) : List Byte :=
  (V2ResponseReplay.rawFieldArray Codec.FieldBytes.goldilocksExt2
    aOuter.batchMessageElts.sum).ser a.batch ++
  (V2ResponseReplay.rawFieldArray Codec.FieldBytes.goldilocksExt2 aOuter.linkMuElts).ser a.mu ++
  List.ofFn a.advice ++
  (V2ResponseReplay.rawFieldArray Codec.FieldBytes.goldilocksExt2 aOuter.linkGkrElts).ser a.gkr

theorem aRootPrefix_length (a : V2WalletWireSignedRows.ACert) :
    (aRootPrefix a).length = 464 := by
  have hbatch := V2WalletWirePublicRunReader.rawFieldArray_bytes
    Codec.FieldBytes.goldilocksExt2 aOuter.batchMessageElts.sum a.batch
  have hmu := V2WalletWirePublicRunReader.rawFieldArray_bytes
    Codec.FieldBytes.goldilocksExt2 aOuter.linkMuElts a.mu
  have hgkr := V2WalletWirePublicRunReader.rawFieldArray_bytes
    Codec.FieldBytes.goldilocksExt2 aOuter.linkGkrElts a.gkr
  simp only [aRootPrefix, List.length_append, List.length_ofFn] at ⊢
  rw [hbatch, hmu, hgkr]
  norm_num [aOuter]

theorem a_section_root_split (a : V2WalletWireSignedRows.ACert) :
    ∃ tail : List Byte, a.section = aRootPrefix a ++ List.ofFn a.root ++ tail := by
  let pre := outerVector Codec.FieldBytes.goldilocksExt2 aOuter
    a.batch a.mu a.advice a.gkr a.root a.sumcheck a.packed a.extension
  let suffix := componentTail Codec.FieldBytes.goldilocksExt2
    V2WalletWireFields.goldilocks2 (LayoutOf 16 aOuter aLayout)
    a.responses a.quad0 a.quad2 a.nonces a.rows a.siblings a.digest []
  have hfront : a.section = List.ofFn pre ++ suffix := by
    exact componentBytes_eq_pre_append Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2 (LayoutOf 16 aOuter aLayout) pre a.responses
      a.quad0 a.quad2 a.nonces a.rows a.siblings a.digest []
  have hout : List.ofFn pre = outerBytes Codec.FieldBytes.goldilocksExt2 aOuter
      a.batch a.mu a.advice a.gkr a.root a.sumcheck a.packed a.extension := by
    exact outerVector_bytes Codec.FieldBytes.goldilocksExt2 aOuter
      a.batch a.mu a.advice a.gkr a.root a.sumcheck a.packed a.extension
  have hsection : a.section =
      outerBytes Codec.FieldBytes.goldilocksExt2 aOuter
        a.batch a.mu a.advice a.gkr a.root a.sumcheck a.packed a.extension ++ suffix :=
    hfront.trans (congrArg (fun x : List Byte => x ++ suffix) hout)
  let tail :=
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.goldilocksExt2
      (V2WalletWireOuter.sumcheckFields aOuter)).ser a.sumcheck ++
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.goldilocksExt2 aOuter.packed).ser a.packed ++
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.goldilocksExt2 aOuter.extension).ser
      a.extension ++ suffix
  refine ⟨tail, ?_⟩
  rw [hsection]
  simp [outerBytes, aRootPrefix, tail, List.append_assoc]

theorem a_rootOf_cert (a : V2WalletWireSignedRows.ACert) :
    rootOf 464 32 (proofOfList a.section) = some a.root := by
  obtain ⟨tail, hsplit⟩ := a_section_root_split a
  rw [hsplit]
  exact rootOf_prefix 464 32 (aRootPrefix a) (aRootPrefix_length a) a.root tail

theorem a_rootSlice_cert (a : V2WalletWireSignedRows.ACert) :
    V2WalletWireNativeTranscript.checkedSlice a.section 464 32 =
      some (List.ofFn a.root) := by
  obtain ⟨tail, hsplit⟩ := a_section_root_split a
  rw [hsplit]
  exact checkedSlice_prefix 464 32 (aRootPrefix a) (aRootPrefix_length a) a.root tail

/-- Reconstructing one Merkle leaf reads only the sent values at that query.
Other sent columns may be replaced without changing this pair. -/
theorem reconstruct_local {K : Type} [Field K]
    {block s nk g l kS q n κ : ℕ}
    (G : Grid K block s n) (r : V2ResponseReplay.Responses K block s nk)
    (ch : V2EvaluationTranscript.Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent sent' : Entries K g q) (ix : Fin q ↪ Fin (n - block))
    (eExt hExt : Fin n → K) (j : Fin q)
    (hprime : sent.rPrime j = sent'.rPrime j)
    (hwit : ∀ i : Fin g, sent.witness i j = sent'.witness i j) :
    reconstruct G r ch b A sent ix eExt hExt j =
      reconstruct G r ch b A sent' ix eExt hExt j := by
  simp [reconstruct, sentSum, batchSum, hprime, hwit]

theorem leaf_local {K : Type} [Field K] {fb sb cap g q : ℕ}
    (FB : Codec.FieldBytes K fb) (salt salt' : MerkleSalt sb)
    (rf : K × K) (sent sent' : Entries K g q) (j : Fin q)
    (hsalt : salt = salt')
    (hprime : sent.rPrime j = sent'.rPrime j)
    (hwit : ∀ i : Fin g, sent.witness i j = sent'.witness i j) :
    leaf (cap := cap) FB salt rf sent j =
      leaf (cap := cap) FB salt' rf sent' j := by
  have hwfun : (fun i : Fin g => sent.witness i j) =
      (fun i : Fin g => sent'.witness i j) := funext hwit
  have hcol : column rf sent j = column rf sent' j := by
    simp [column, hprime, hwfun]
  simp [leaf, hsalt, hcol]

/-- The complete opening list is insensitive to edits outside the queried
nonce and sent-column slices, provided the replay state is the same. -/
theorem leaves_local {K : Type} [Field K] {fb n κ g l kS cap : ℕ}
    {L : V2WalletWire.Layout}
    (FB : Codec.FieldBytes K fb) (p p' : V2WalletWire.Parsed K L)
    (G : Grid K L.block L.polyS n)
    (ch : V2EvaluationTranscript.Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K)
    (sent sent' : Entries K g L.nreq)
    (ix : Fin L.nreq ↪ Fin (n - L.block)) (eExt hExt : Fin n → K)
    (hresponses : p.responses = p'.responses)
    (hsalt : ∀ j : Fin L.nreq,
      (Codec.chunks L.nreq L.saltBytes p.nonces) j =
        (Codec.chunks L.nreq L.saltBytes p'.nonces) j)
    (hprime : ∀ j : Fin L.nreq, sent.rPrime j = sent'.rPrime j)
    (hwit : ∀ j : Fin L.nreq, ∀ i : Fin g,
      sent.witness i j = sent'.witness i j) :
    leaves (cap := cap) FB p G ch b A sent ix eExt hExt =
      leaves (cap := cap) FB p' G ch b A sent' ix eExt hExt := by
  apply List.ofFn_inj.mpr
  funext j
  rw [reconstruct_local G p.responses ch b A sent sent' ix eExt hExt j
    (hprime j) (hwit j)]
  rw [hresponses]
  exact leaf_local FB _ _ _ sent sent' j (hsalt j) (hprime j) (hwit j)

/-- A verifier may replace selected leaves with bytes derived by a separate
committed circuit, while reading all other leaves from its replay packet. -/
def mixedLeaves {K : Type} [Field K] {fb n κ g l kS cap : ℕ}
    {L : V2WalletWire.Layout}
    (selected : Fin L.nreq → Bool)
    (FB : Codec.FieldBytes K fb) (p p' : V2WalletWire.Parsed K L)
    (G : Grid K L.block L.polyS n)
    (ch : V2EvaluationTranscript.Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K)
    (sent sent' : Entries K g L.nreq)
    (ix : Fin L.nreq ↪ Fin (n - L.block)) (eExt hExt : Fin n → K) :
    List (MerkleLeaf L.saltBytes cap) :=
  List.ofFn fun j =>
    if selected j then
      leaf FB ((Codec.chunks L.nreq L.saltBytes p'.nonces) j)
        (reconstruct G p'.responses ch b A sent' ix eExt hExt j) sent' j
    else
      leaf FB ((Codec.chunks L.nreq L.saltBytes p.nonces) j)
        (reconstruct G p.responses ch b A sent ix eExt hExt j) sent j

theorem mixedLeaves_eq {K : Type} [Field K] {fb n κ g l kS cap : ℕ}
    {L : V2WalletWire.Layout}
    (selected : Fin L.nreq → Bool)
    (FB : Codec.FieldBytes K fb) (p p' : V2WalletWire.Parsed K L)
    (G : Grid K L.block L.polyS n)
    (ch : V2EvaluationTranscript.Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K)
    (sent sent' : Entries K g L.nreq)
    (ix : Fin L.nreq ↪ Fin (n - L.block)) (eExt hExt : Fin n → K)
    (hresponses : p.responses = p'.responses)
    (hsalt : ∀ j : Fin L.nreq, selected j = true →
      (Codec.chunks L.nreq L.saltBytes p.nonces) j =
        (Codec.chunks L.nreq L.saltBytes p'.nonces) j)
    (hprime : ∀ j : Fin L.nreq, selected j = true →
      sent.rPrime j = sent'.rPrime j)
    (hwit : ∀ j : Fin L.nreq, selected j = true → ∀ i : Fin g,
      sent.witness i j = sent'.witness i j) :
    mixedLeaves (cap := cap) selected FB p p' G ch b A sent sent' ix eExt hExt =
      leaves (cap := cap) FB p G ch b A sent ix eExt hExt := by
  apply List.ofFn_inj.mpr
  funext j
  by_cases hj : selected j = true
  · simp only [hj, ↓reduceIte]
    rw [← hresponses]
    rw [reconstruct_local G p.responses ch b A sent' sent ix eExt hExt j
      (hprime j hj).symm (fun i => (hwit j hj i).symm)]
    exact leaf_local FB _ _ _ sent' sent j (hsalt j hj).symm
      (hprime j hj).symm (fun i => (hwit j hj i).symm)
  · have hfalse : selected j = false := Bool.eq_false_iff.mpr hj
    simp [mixedLeaves, leaves, hfalse]

/-- The wallet route keeps the true, circuit-authenticated leaves in selected
slots and takes all remaining leaves from a native surrogate replay. Only
unselected nonce and column values must match the original packet. -/
theorem mixedLeaves_eq_true {K : Type} [Field K] {fb n κ g l kS cap : ℕ}
    {L : V2WalletWire.Layout}
    (selected : Fin L.nreq → Bool)
    (FB : Codec.FieldBytes K fb) (surrogate original : V2WalletWire.Parsed K L)
    (G : Grid K L.block L.polyS n)
    (ch : V2EvaluationTranscript.Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K)
    (sentSurrogate sentOriginal : Entries K g L.nreq)
    (ix : Fin L.nreq ↪ Fin (n - L.block)) (eExt hExt : Fin n → K)
    (hresponses : surrogate.responses = original.responses)
    (hsalt : ∀ j : Fin L.nreq, selected j = false →
      (Codec.chunks L.nreq L.saltBytes surrogate.nonces) j =
        (Codec.chunks L.nreq L.saltBytes original.nonces) j)
    (hprime : ∀ j : Fin L.nreq, selected j = false →
      sentSurrogate.rPrime j = sentOriginal.rPrime j)
    (hwit : ∀ j : Fin L.nreq, selected j = false → ∀ i : Fin g,
      sentSurrogate.witness i j = sentOriginal.witness i j) :
    mixedLeaves (cap := cap) selected FB surrogate original G ch b A
      sentSurrogate sentOriginal ix eExt hExt =
      leaves (cap := cap) FB original G ch b A sentOriginal ix eExt hExt := by
  apply List.ofFn_inj.mpr
  funext j
  by_cases hj : selected j = true
  · simp [mixedLeaves, leaves, hj]
  · have hfalse : selected j = false := Bool.eq_false_iff.mpr hj
    simp only [hfalse, ↓reduceIte]
    rw [hresponses]
    rw [reconstruct_local G original.responses ch b A sentSurrogate sentOriginal
      ix eExt hExt j (hprime j hfalse) (hwit j hfalse)]
    exact leaf_local FB _ _ _ sentSurrogate sentOriginal j
      (hsalt j hfalse) (hprime j hfalse) (hwit j hfalse)

/-- The initial transcript state reads the seed but no domain tail. -/
theorem initial_eq_of_seed (p q : V2WalletWireSystem.Packet 32)
    (statement : ByteArray) (system : V2WalletWireNativeTranscript.SystemMeta)
    (hseed : p.seed = q.seed) :
    V2WalletWireNativeTranscript.initial p statement system =
      V2WalletWireNativeTranscript.initial q statement system := by
  simp [V2WalletWireNativeTranscript.initial,
    V2WalletWireSystem.initialMain, hseed]

/-- Equal root slices and equal seeds give the same complete main root
transcript, even if either wallet's columns and nonce tail differ. -/
theorem roots_eq_of_front (p q : V2WalletWireSystem.Packet 32)
    (statement : ByteArray) (system : V2WalletWireNativeTranscript.SystemMeta)
    (a a' h h' : List Byte)
    (hpa : p.domains[0]? = some a) (hqa : q.domains[0]? = some a')
    (hph : p.domains[1]? = some h) (hqh : q.domains[1]? = some h')
    (hseed : p.seed = q.seed)
    (haRoot : V2WalletWireNativeTranscript.checkedSlice a 464 32 =
      V2WalletWireNativeTranscript.checkedSlice a' 464 32)
    (hhRoot : V2WalletWireNativeTranscript.checkedSlice h 1008 32 =
      V2WalletWireNativeTranscript.checkedSlice h' 1008 32) :
    V2WalletWireNativeTranscript.roots p statement system =
      V2WalletWireNativeTranscript.roots q statement system := by
  simp [V2WalletWireNativeTranscript.roots, hpa, hqa, hph, hqh,
    initial_eq_of_seed p q statement system hseed,
    V2WalletWireOuter.rootOffset, V2WalletWireOuter.preludeFields,
    aOuter, hOuter, haRoot, hhRoot]

theorem afterAH_eq_of_front (p q : V2WalletWireSystem.Packet 32)
    (a a' : List Byte)
    (hpa : p.domains[0]? = some a) (hqa : q.domains[0]? = some a')
    (hseed : p.seed = q.seed)
    (hresponse : V2WalletWireNativeTranscript.checkedSlice a 6512 8464 =
      V2WalletWireNativeTranscript.checkedSlice a' 6512 8464)
    (main : List Byte) :
    V2WalletWireNativeTranscript.afterAH p main =
      V2WalletWireNativeTranscript.afterAH q main := by
  simp [V2WalletWireNativeTranscript.afterAH, hpa, hqa, hseed, hresponse,
    V2WalletWireOuter.before, V2WalletWireOuter.rootOffset,
    V2WalletWireOuter.preludeFields, V2WalletWireOuter.sumcheckFields, aOuter]

theorem afterHH_eq_of_front (p q : V2WalletWireSystem.Packet 32)
    (h h' : List Byte)
    (hph : p.domains[1]? = some h) (hqh : q.domains[1]? = some h')
    (hseed : p.seed = q.seed)
    (hresponse : V2WalletWireNativeTranscript.checkedSlice h 6800 10912 =
      V2WalletWireNativeTranscript.checkedSlice h' 6800 10912)
    (main : List Byte) :
    V2WalletWireNativeTranscript.afterHH p main =
      V2WalletWireNativeTranscript.afterHH q main := by
  simp [V2WalletWireNativeTranscript.afterHH, hph, hqh, hseed, hresponse,
    V2WalletWireOuter.before, V2WalletWireOuter.rootOffset,
    V2WalletWireOuter.preludeFields, V2WalletWireOuter.sumcheckFields, hOuter]

theorem afterPhase_eq_of_front (p q : V2WalletWireSystem.Packet 32)
    (hseed : p.seed = q.seed) (hmessages : p.messages = q.messages)
    (main : List Byte) :
    V2WalletWireNativeTranscript.afterPhase p main =
      V2WalletWireNativeTranscript.afterPhase q main := by
  simp [V2WalletWireNativeTranscript.afterPhase, hseed, hmessages]

/-- All six main transcript prefixes are identical when the exact root and
response reads, phase message, and seed agree. The nonce and column tails do
not enter any of these reads. -/
theorem prefixes_eq_of_front (p q : V2WalletWireSystem.Packet 32)
    (statement : ByteArray) (system : V2WalletWireNativeTranscript.SystemMeta)
    (a a' h h' : List Byte)
    (hpa : p.domains[0]? = some a) (hqa : q.domains[0]? = some a')
    (hph : p.domains[1]? = some h) (hqh : q.domains[1]? = some h')
    (hseed : p.seed = q.seed) (hmessages : p.messages = q.messages)
    (haRoot : V2WalletWireNativeTranscript.checkedSlice a 464 32 =
      V2WalletWireNativeTranscript.checkedSlice a' 464 32)
    (hhRoot : V2WalletWireNativeTranscript.checkedSlice h 1008 32 =
      V2WalletWireNativeTranscript.checkedSlice h' 1008 32)
    (haResponse : V2WalletWireNativeTranscript.checkedSlice a 6512 8464 =
      V2WalletWireNativeTranscript.checkedSlice a' 6512 8464)
    (hhResponse : V2WalletWireNativeTranscript.checkedSlice h 6800 10912 =
      V2WalletWireNativeTranscript.checkedSlice h' 6800 10912) :
    V2WalletWireNativeTranscript.prefixes p statement system =
      V2WalletWireNativeTranscript.prefixes q statement system := by
  have hr := roots_eq_of_front p q statement system a a' h h'
    hpa hqa hph hqh hseed haRoot hhRoot
  have ha := afterAH_eq_of_front p q a a' hpa hqa hseed haResponse
  have hh := afterHH_eq_of_front p q h h' hph hqh hseed hhResponse
  have hp := afterPhase_eq_of_front p q hseed hmessages
  simp [V2WalletWireNativeTranscript.prefixes, hr, ha, hh, hp]

/-- A bounded native read observes only the published prefix. Equal total
lengths preserve its success or failure branch as well. -/
theorem checkedSlice_eq_of_prefix (xs ys : List Byte)
    (cut offset count : ℕ) (hcut : offset + count ≤ cut)
    (hlength : xs.length = ys.length)
    (hprefix : xs.take cut = ys.take cut) :
    V2WalletWireNativeTranscript.checkedSlice xs offset count =
      V2WalletWireNativeTranscript.checkedSlice ys offset count := by
  have htake : xs.take (offset + count) = ys.take (offset + count) := by
    calc
      xs.take (offset + count) = (xs.take cut).take (offset + count) := by
        simp [List.take_take, Nat.min_eq_left hcut]
      _ = (ys.take cut).take (offset + count) := by rw [hprefix]
      _ = ys.take (offset + count) := by
        simp [List.take_take, Nat.min_eq_left hcut]
  have hslice : (xs.drop offset).take count =
      (ys.drop offset).take count := by
    rw [List.take_drop, List.take_drop, htake]
  simp [V2WalletWireNativeTranscript.checkedSlice, hlength, hslice]

/-- The entire main transcript is fixed by the physical bytes strictly
before A/H nonce starts. The surrogate can change later leaf material. -/
theorem prefixes_eq_of_nonce_cut (p q : V2WalletWireSystem.Packet 32)
    (statement : ByteArray) (system : V2WalletWireNativeTranscript.SystemMeta)
    (a a' h h' : List Byte)
    (hpa : p.domains[0]? = some a) (hqa : q.domains[0]? = some a')
    (hph : p.domains[1]? = some h) (hqh : q.domains[1]? = some h')
    (hseed : p.seed = q.seed) (hmessages : p.messages = q.messages)
    (haLength : a.length = a'.length) (hhLength : h.length = h'.length)
    (haCut : a.take 23472 = a'.take 23472)
    (hhCut : h.take 28496 = h'.take 28496) :
    V2WalletWireNativeTranscript.prefixes p statement system =
      V2WalletWireNativeTranscript.prefixes q statement system := by
  apply prefixes_eq_of_front p q statement system a a' h h'
    hpa hqa hph hqh hseed hmessages
  · exact checkedSlice_eq_of_prefix a a' 23472 464 32 (by decide) haLength haCut
  · exact checkedSlice_eq_of_prefix h h' 28496 1008 32 (by decide) hhLength hhCut
  · exact checkedSlice_eq_of_prefix a a' 23472 6512 8464 (by decide) haLength haCut
  · exact checkedSlice_eq_of_prefix h h' 28496 6800 10912 (by decide) hhLength hhCut

theorem branch_messages_eq_of_cut
    (d : V2WalletWireSigned.Domain) (xs ys : List Byte)
    (hLength : xs.length = ys.length)
    (hCut : xs.take (if d = .A then 23472 else 28496) =
      ys.take (if d = .A then 23472 else 28496)) :
    V2WalletWireBranches.messages d xs =
      V2WalletWireBranches.messages d ys := by
  cases d with
  | A =>
    have hb := checkedSlice_eq_of_prefix xs ys 23472 0 464
      (by decide) hLength hCut
    have hg := checkedSlice_eq_of_prefix xs ys 23472 496 5984
      (by decide) hLength hCut
    simp [V2WalletWireBranches.messages, hb, hg]
  | H =>
    have hb := checkedSlice_eq_of_prefix xs ys 28496 0 1008
      (by decide) hLength hCut
    have hg := checkedSlice_eq_of_prefix xs ys 28496 1040 5360
      (by decide) hLength hCut
    simp [V2WalletWireBranches.messages, hb, hg]

theorem replayBranch_eq_of_reads
    (p q : V2WalletWireSystem.Packet 32) (main : List Byte)
    (d : V2WalletWireSigned.Domain) (b : Fin 2)
    (xs ys : List Byte)
    (hp : p.domains[if d = .A then 0 else 1]? = some xs)
    (hq : q.domains[if d = .A then 0 else 1]? = some ys)
    (hseed : p.seed = q.seed)
    (hmessages : V2WalletWireBranches.messages d xs =
      V2WalletWireBranches.messages d ys) :
    V2WalletWireBranches.replayBranch p main d b =
      V2WalletWireBranches.replayBranch q main d b := by
  simp [V2WalletWireBranches.replayBranch, hp, hq, hseed, hmessages]

theorem joinedSuffix_eq_of_reads
    (p q : V2WalletWireSystem.Packet 32) (main : List Byte)
    (d : V2WalletWireSigned.Domain)
    (xs ys : List Byte)
    (hp : p.domains[if d = .A then 0 else 1]? = some xs)
    (hq : q.domains[if d = .A then 0 else 1]? = some ys)
    (hseed : p.seed = q.seed)
    (hmessages : V2WalletWireBranches.messages d xs =
      V2WalletWireBranches.messages d ys) :
    V2WalletWireBranches.joinedSuffix p main d =
      V2WalletWireBranches.joinedSuffix q main d := by
  have h0 := replayBranch_eq_of_reads p q main d 0 xs ys hp hq hseed hmessages
  have h1 := replayBranch_eq_of_reads p q main d 1 xs ys hp hq hseed hmessages
  simp [V2WalletWireBranches.joinedSuffix, h0, h1]

theorem preGamma_eq_of_reads
    (p q : V2WalletWireSystem.Packet 32) (main : List Byte)
    (d : V2WalletWireSigned.Domain)
    (xs ys : List Byte)
    (hp : p.domains[if d = .A then 0 else 1]? = some xs)
    (hq : q.domains[if d = .A then 0 else 1]? = some ys)
    (hseed : p.seed = q.seed)
    (hmessages : V2WalletWireBranches.messages d xs =
      V2WalletWireBranches.messages d ys)
    (hARoot : V2WalletWireNativeTranscript.checkedSlice xs 6480 32 =
      V2WalletWireNativeTranscript.checkedSlice ys 6480 32)
    (hHStage : V2WalletWireNativeTranscript.checkedSlice xs 6400 256 =
      V2WalletWireNativeTranscript.checkedSlice ys 6400 256)
    (hHFrob : V2WalletWireNativeTranscript.checkedSlice xs 6656 16 =
      V2WalletWireNativeTranscript.checkedSlice ys 6656 16)
    (hHRoot : V2WalletWireNativeTranscript.checkedSlice xs 6672 128 =
      V2WalletWireNativeTranscript.checkedSlice ys 6672 128) :
    V2WalletWireBranches.preGamma p main d =
      V2WalletWireBranches.preGamma q main d := by
  have hj := joinedSuffix_eq_of_reads p q main d xs ys hp hq hseed hmessages
  cases d with
  | A =>
    have hp0 : p.domains[0]? = some xs := by simpa using hp
    have hq0 : q.domains[0]? = some ys := by simpa using hq
    simp [V2WalletWireBranches.preGamma,
      V2WalletWireBranches.preGammaSuffix, hp0, hq0, hj, hARoot, hseed]
  | H =>
    have hp1 : p.domains[1]? = some xs := by simpa using hp
    have hq1 : q.domains[1]? = some ys := by simpa using hq
    simp [V2WalletWireBranches.preGamma,
      V2WalletWireBranches.preGammaSuffix, hp1, hq1, hj,
      hHStage, hHFrob, hHRoot, hseed]

/-- Both nested reduction branches and the pre-gamma transcript are fixed
by the same public nonce-start cuts as the main transcript. -/
theorem preGamma_eq_of_nonce_cut
    (p q : V2WalletWireSystem.Packet 32) (main : List Byte)
    (d : V2WalletWireSigned.Domain) (xs ys : List Byte)
    (hp : p.domains[if d = .A then 0 else 1]? = some xs)
    (hq : q.domains[if d = .A then 0 else 1]? = some ys)
    (hseed : p.seed = q.seed)
    (hLength : xs.length = ys.length)
    (hCut : xs.take (if d = .A then 23472 else 28496) =
      ys.take (if d = .A then 23472 else 28496)) :
    V2WalletWireBranches.preGamma p main d =
      V2WalletWireBranches.preGamma q main d := by
  have hm := branch_messages_eq_of_cut d xs ys hLength hCut
  cases d with
  | A =>
    apply preGamma_eq_of_reads p q main .A xs ys hp hq hseed hm
    · exact checkedSlice_eq_of_prefix xs ys 23472 6480 32
        (by decide) hLength hCut
    · exact checkedSlice_eq_of_prefix xs ys 23472 6400 256
        (by decide) hLength hCut
    · exact checkedSlice_eq_of_prefix xs ys 23472 6656 16
        (by decide) hLength hCut
    · exact checkedSlice_eq_of_prefix xs ys 23472 6672 128
        (by decide) hLength hCut
  | H =>
    apply preGamma_eq_of_reads p q main .H xs ys hp hq hseed hm
    · exact checkedSlice_eq_of_prefix xs ys 28496 6480 32
        (by decide) hLength hCut
    · exact checkedSlice_eq_of_prefix xs ys 28496 6400 256
        (by decide) hLength hCut
    · exact checkedSlice_eq_of_prefix xs ys 28496 6656 16
        (by decide) hLength hCut
    · exact checkedSlice_eq_of_prefix xs ys 28496 6672 128
        (by decide) hLength hCut

/-- The explicit 34-leaf, 9,142-position binary multiproof verifies the
same native opening as `V2AuthenticatedOpening.check` after the 68 omitted
row equations constrain both reconstructed rows of every leaf. -/
theorem h_check_of_disclosed {cap extra : ℕ}
    (I : HInput) (sent : Entries GF2_128 53 34)
    (hsent : sentRows (q := 34) 53 I.packet.columns = some sent)
    (eExt hExt : Fin 9795 → GF2_128)
    (v : HPort → GF2_128)
    (hbound : Bound v V2WalletGrids.hGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
      sent I.ix eExt hExt)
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
      nativeBinaryReader.contains (sent.witness i j) = true)
    (hmerkle : Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block) root
      (positions I.ix)
      (List.ofFn fun j : Fin 34 =>
        leaf (cap := cap) Codec.FieldBytes.gf2_128
          ((Codec.chunks 34 hLayout.saltBytes I.packet.nonces) j)
          (v (.r j), v (.fstar j)) sent j) branch) :
    check Codec.FieldBytes.gf2_128 nativeBinaryReader I.packet
      V2WalletGrids.hGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
      1 I.ix eExt hExt ro 1008 I.domain = true := by
  have hleaves := V2SignedSolvePart.h_packet_leaves (cap := cap) I sent
    hsent eExt hExt v hbound hsource
  have hmerkle' : Multiproof.format.Check ro
      (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block) root
      (positions I.ix)
      (leaves Codec.FieldBytes.gf2_128 I.packet V2WalletGrids.hGrid
        I.challenges I.prior.batch
        (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
        sent I.ix eExt hExt) branch := by
    exact hleaves ▸ hmerkle
  have hsentL : sentRows
      (q := (V2WalletWireOuter.componentLayout 16 hOuter hLayout).nreq)
      53 I.packet.columns = some sent := hsent
  unfold check
  rw [hsentL, hroot, hpath]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  refine ⟨hcap, ?_, by decide, ?_, hmerkle'⟩
  · decide +kernel
  · intro i hi j
    exact hsub i hi j

/-- The analogous A disclosure checks 49 reconstructed leaves against a
3,072-position compressed multiproof after its 98 omitted-row equations. -/
theorem a_check_of_disclosed {cap extra : ℕ}
    (I : AInput) (sent : Entries GoldilocksExt2 29 49)
    (hsent : sentRows (q := 49) 29 I.packet.columns = some sent)
    (eExt hExt : Fin 3584 → GoldilocksExt2)
    (v : APort → GoldilocksExt2)
    (hbound : Bound v V2WalletGrids.aGrid I.packet.responses
      I.challenges I.prior.batch
      (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
      sent I.ix eExt hExt)
    (hsource : aSource.Satisfied (QuadraticLayer.input v))
    (ro : Query (V2WalletWireOuter.componentLayout 16 aOuter aLayout).digestBytes
      (V2WalletWireOuter.componentLayout 16 aOuter aLayout).saltBytes 32 cap →
      Out (V2WalletWireOuter.componentLayout 16 aOuter aLayout).digestBytes extra)
    (root : Digest (V2WalletWireOuter.componentLayout 16 aOuter aLayout).digestBytes)
    (branch : List (Digest (V2WalletWireOuter.componentLayout 16 aOuter aLayout).digestBytes))
    (hcap : 32 * 16 ≤ cap)
    (hroot : rootOf 464
      (V2WalletWireOuter.componentLayout 16 aOuter aLayout).digestBytes I.domain = some root)
    (hpath : path I.packet = some branch)
    (hsub : ∀ i : Fin 29, i.val < 1 → ∀ j : Fin 49,
      V2WalletWireFields.goldilocks2.contains (sent.witness i j) = true)
    (hmerkle : Multiproof.format.Check ro
      (3584 - (V2WalletWireOuter.componentLayout 16 aOuter aLayout).block) root
      (positions I.ix)
      (List.ofFn fun j : Fin 49 =>
        leaf (cap := cap) Codec.FieldBytes.goldilocksExt2
          ((Codec.chunks 49 aLayout.saltBytes I.packet.nonces) j)
          (v (.r j), v (.fstar j)) sent j) branch) :
    check Codec.FieldBytes.goldilocksExt2 V2WalletWireFields.goldilocks2 I.packet
      V2WalletGrids.aGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
      1 I.ix eExt hExt ro 464 I.domain = true := by
  have hleaves := V2SignedSolvePart.a_packet_leaves (cap := cap) I sent
    hsent eExt hExt v hbound hsource
  have hmerkle' : Multiproof.format.Check ro
      (3584 - (V2WalletWireOuter.componentLayout 16 aOuter aLayout).block) root
      (positions I.ix)
      (leaves Codec.FieldBytes.goldilocksExt2 I.packet V2WalletGrids.aGrid
        I.challenges I.prior.batch
        (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
        sent I.ix eExt hExt) branch := by
    exact hleaves ▸ hmerkle
  have hsentL : sentRows
      (q := (V2WalletWireOuter.componentLayout 16 aOuter aLayout).nreq)
      29 I.packet.columns = some sent := hsent
  unfold check
  rw [hsentL, hroot, hpath]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  refine ⟨hcap, ?_, by decide, ?_, hmerkle'⟩
  · decide +kernel
  · intro i hi j
    exact hsub i hi j

end GordieHowe.Folding.V2SignedOpeningDisclosure
