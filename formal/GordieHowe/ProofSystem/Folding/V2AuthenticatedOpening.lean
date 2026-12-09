-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningEquations
public import GordieHowe.ProofSystem.Folding.V2WalletWire
public import GordieHowe.SPBCS.Merkle.Multiproof

@[expose] public section

/-!
# Authentication of reconstructed wallet columns

A V2 evaluation proof sends R' and the witness rows in row-major order.
The omitted fstar and R cells occupy the first two rows. The leaf hashes
all field elements in full canonical width, including elements that were
subfield-compressed on the wire. The native proof's nonce and path bytes
are split in the original query order. An accepting compressed multiproof
then opens these exact reconstructed bytes in the stock Merkle extractor.
-/

namespace GordieHowe.Folding.V2AuthenticatedOpening

open GordieHowe.QROM GordieHowe.SPBCS V2OpeningEquations
open V2WalletWire (Layout Parsed SubfieldReader)
open V2EvaluationTranscript (Challenges)

variable {K : Type} [Field K] {fb sb n κ g l kS cap extra : ℕ}

/-- All sent cells must be present, with native subscript row * q + j. -/
def sentRows {q : ℕ} (g : ℕ) (xs : List K) : Option (Entries K g q) :=
  if h : xs.length = (g+1) * q then
    let entry (i : Fin (g+1)) (j : Fin q) :=
      xs.get (Fin.cast h.symm (finProdFinEquiv (i, j)))
    some ⟨entry 0, fun i => entry i.succ⟩
  else none

/-- `column_hash` concatenates the full field encodings without a tag. -/
def leaf {q : ℕ} (FB : Codec.FieldBytes K fb) (salt : MerkleSalt sb)
    (rf : K × K) (sent : Entries K g q) (j : Fin q) : MerkleLeaf sb cap where
  salt := salt
  column := Bytes.ofList ((V2ResponseReplay.rawFieldArray FB (g+3)).ser (column rf sent j))

omit [Field K] in
/-- The length guard on the raw column rules out the oversize case of the
bounded-byte conversion, including for a very large witness table. -/
theorem leaf_bytes {q : ℕ} (FB : Codec.FieldBytes K fb) (salt : MerkleSalt sb)
    (rf : K × K) (sent : Entries K g q) (j : Fin q) (hcap : (g+3)*fb ≤ cap) :
    (leaf (cap := cap) FB salt rf sent j).column.toList =
      (V2ResponseReplay.rawFieldArray FB (g+3)).ser (column rf sent j) := by
  apply Bytes.toList_ofList
  simpa [V2ResponseReplay.rawFieldArray, Codec.mapPartial, Codec.framed] using hcap

/-- The RS leaf index starts at zero in the Merkle tree, and at block in the
evaluation grid. `reconstruct` uses the latter; the Merkle code uses the former. -/
def positions {q m : ℕ} (ix : Fin q ↪ Fin m) : List ℕ := List.ofFn fun i => (ix i).val

/-- Build leaves solely from the parsed nonce bytes, reconstructed column
entries and the actual sampled positions. -/
def leaves {L : Layout} (FB : Codec.FieldBytes K fb) (p : Parsed K L)
    (G : Grid K L.block L.polyS n) (ch : Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K) (sent : Entries K g L.nreq)
    (ix : Fin L.nreq ↪ Fin (n-L.block)) (eExt hExt : Fin n → K) :
    List (MerkleLeaf L.saltBytes cap) :=
  List.ofFn fun j => leaf FB ((Codec.chunks L.nreq L.saltBytes p.nonces) j)
    (reconstruct G p.responses ch b A sent ix eExt hExt j) sent j

def path {L : Layout} (p : Parsed K L) : Option (List (Digest L.digestBytes)) :=
  p.siblings.map fun bytes => List.ofFn (Codec.chunks p.siblingCount L.digestBytes bytes)

/-- The root begins the ZkProof subsection, after any batch and link
messages at the start of the domain. The native layout fixes that offset. -/
def rootOf (offset k : ℕ) (domain : ByteArray) : Option (Digest k) := do
  let (_, rest) ← Enc.takeFin offset (domain.data.toList.map UInt8.toFin)
  (Enc.takeFin k rest).map Prod.fst

/-- An executable logical acceptance condition for the Merkle portion. It
requires the included path, checked arity and full-width columns. -/
def authenticated {L : Layout} (FB : Codec.FieldBytes K fb) (p : Parsed K L)
    (G : Grid K L.block L.polyS n) (ch : Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K)
    (ix : Fin L.nreq ↪ Fin (n-L.block)) (eExt hExt : Fin n → K)
    (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes extra)
    (offset : ℕ) (domain : ByteArray) : Prop :=
  (g+3)*fb ≤ cap ∧ L.sentRows = g+1 ∧ ∃ sent rt branch,
    sentRows (q := L.nreq) g p.columns = some sent ∧ rootOf offset L.digestBytes domain = some rt ∧
    path p = some branch ∧ Multiproof.format.Check ro (n-L.block) rt (positions ix)
      (leaves FB p G ch b A sent ix eExt hExt) branch

/-- The deterministic verifier checks the included path directly. It also
applies the native subfield test to the designated prefix of witness rows. -/
def check {L : Layout} (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (p : Parsed K L) (G : Grid K L.block L.polyS n) (ch : Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K) (subRows : ℕ)
    (ix : Fin L.nreq ↪ Fin (n-L.block)) (eExt hExt : Fin n → K)
    (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes extra)
    (offset : ℕ) (domain : ByteArray) : Bool :=
  match sentRows (q := L.nreq) g p.columns, rootOf offset L.digestBytes domain, path p with
  | some sent, some rt, some branch =>
    decide ((g+3)*fb ≤ cap ∧ L.sentRows = g+1 ∧ subRows ≤ g ∧
      (∀ i : Fin g, i.val < subRows → ∀ j, SB.contains (sent.witness i j) = true) ∧
      Multiproof.format.Check ro (n-L.block) rt (positions ix)
        (leaves FB p G ch b A sent ix eExt hExt) branch)
  | _, _, _ => false

theorem authenticated_of_check {L : Layout} (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (p : Parsed K L) (G : Grid K L.block L.polyS n) (ch : Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K) (subRows : ℕ)
    (ix : Fin L.nreq ↪ Fin (n-L.block)) (eExt hExt : Fin n → K)
    (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes extra)
    (offset : ℕ) (domain : ByteArray)
    (h : check FB SB p G ch b A subRows ix eExt hExt ro offset domain = true) :
    authenticated FB p G ch b A ix eExt hExt ro offset domain := by
  unfold check at h
  cases hs : sentRows (q := L.nreq) g p.columns with
  | none => simp [hs] at h
  | some sent =>
    cases hr : rootOf offset L.digestBytes domain with
    | none => simp [hs, hr] at h
    | some rt =>
      cases hp : path p with
      | none => simp [hs, hr, hp] at h
      | some branch =>
        simp only [hs, hr, hp, decide_eq_true_eq] at h
        exact ⟨h.1, h.2.1, sent, rt, branch, hs, hr, hp, h.2.2.2.2⟩

/-- On a collision-free recorded database the bytes of every reconstructed
query leaf equal the bytes found under the original domain root. -/
theorem bytes_at_opening {L : Layout} (FB : Codec.FieldBytes K fb) (p : Parsed K L)
    (G : Grid K L.block L.polyS n) (ch : Challenges K g l L.nk kS)
    (b : Batch K g L.polyS) (A : Fin g → Fin κ → K) (sent : Entries K g L.nreq)
    (ix : Fin L.nreq ↪ Fin (n-L.block)) (eExt hExt : Fin n → K)
    (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes extra)
    (D : ODB L.digestBytes L.saltBytes kS cap extra) (hc : D ∉ digestCollision)
    (rt : Digest L.digestBytes) (branch : List (Digest L.digestBytes))
    (hcheck : Multiproof.format.Check ro (n-L.block) rt (positions ix)
      (leaves FB p G ch b A sent ix eExt hExt) branch)
    (hlog : ∀ query ∈ (Multiproof.treeProg (n-L.block) (positions ix)
      (leaves FB p G ch b A sent ix eExt hExt) branch).trace ro, D.lookup query = some (ro query))
    (j : Fin L.nreq) :
    leafAt D (n-L.block) rt (ix j) = some (leaf FB ((Codec.chunks _ _ p.nonces) j)
      (reconstruct G p.responses ch b A sent ix eExt hExt j) sent j) := by
  apply Multiproof.leafAt_of_check ro hc hlog hcheck _ (ix j).isLt
  apply List.mem_iff_getElem.mpr
  refine ⟨j.val, by simp [positions, leaves], ?_⟩
  simp [positions, leaves]

end GordieHowe.Folding.V2AuthenticatedOpening
