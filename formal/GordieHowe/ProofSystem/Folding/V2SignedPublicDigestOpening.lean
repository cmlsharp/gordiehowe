-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateLeaf

@[expose] public section

/-! The block verifier receives a digest for each private query and
computes the remaining leaf digests from its public wallet replay. -/

namespace GordieHowe.Folding.V2SignedPublicDigestOpening

open GordieHowe.QROM GordieHowe.SPBCS Multiproof

variable {k kN kS cap extra : ℕ} (ro : Query k kN kS cap → Out k extra)

/-- Compressed Merkle opening with precomputed leaf digests. The
distinctness, bounds, proof length, order and root check are the same
as for the native wallet. -/
structure DigestCheck (n : ℕ) (root : Digest k) (js : List ℕ)
    (digests path : List (Digest k)) : Prop where
  distinct : js.Nodup
  inRange : ∀ j ∈ js, j < n
  count : digests.length = js.length
  pathLength : path.length = (sibNodes n js).length
  rootEq : (reconProg n js (lookupAns js digests) (lookupAns (sibNodes n js) path) 1).run ro =
    some root

def hashLeaf (a : MerkleLeaf kN cap) : Digest k := (ro (.leaf a.salt a.column)).digest

theorem check_iff (n : ℕ) (root : Digest k) (js : List ℕ)
    (leaves : List (MerkleLeaf kN cap)) (path : List (Digest k)) :
    Multiproof.format.Check ro n root js leaves path ↔
      DigestCheck ro n root js (leaves.map (hashLeaf ro)) path := by
  constructor
  · intro h
    refine ⟨h.nodup, h.lt, by simpa using h.leaves_length, h.path_length, ?_⟩
    exact (run_treeProg ro leaves path) ▸ h.root_eq
  · intro h
    refine ⟨h.distinct, h.inRange, by simpa using h.count, h.pathLength, ?_⟩
    change (treeProg n js leaves path).run ro = some root
    rw [run_treeProg]
    exact h.rootEq

/-- Substituting an outer-proved digest for each private leaf gives an
opening of the actual preimages when every selected SHA digest is bound.
The public verifier evaluates only the unselected leaf hashes. -/
theorem mixed_check {q : ℕ} (n : ℕ) (root : Digest k) (js : List ℕ)
    (selected : Fin q → Bool) (claimed : Fin q → Digest k)
    (privateLeaf publicLeaf : Fin q → MerkleLeaf kN cap) (path : List (Digest k))
    (binding : ∀ j, selected j = true → claimed j = hashLeaf ro (privateLeaf j))
    (checked : DigestCheck ro n root js
      (List.ofFn fun j => if selected j then claimed j else hashLeaf ro (publicLeaf j)) path) :
    Multiproof.format.Check ro n root js
      (List.ofFn fun j => if selected j then privateLeaf j else publicLeaf j) path := by
  apply (check_iff ro n root js _ path).mpr
  rw [List.map_ofFn]
  convert checked using 2
  funext j
  cases hj : selected j with
  | false => simp [hj]
  | true => simp [hj, binding j hj]

/-- This is the tagged SHA-256 input supplied to the actual wallet
oracle by a selected 56-word binary leaf. -/
theorem native_leaf_digest {cap extra : ℕ} (fits : 56 * 16 ≤ cap)
    (salt : MerkleSalt 64) (rf : GF2_128 × GF2_128)
    (sent : V2SignedPrivateLeaf.Sent) (j : Fin 34) :
    hashLeaf (V2WalletHash.oracle (kS := 32) (cap := cap) (extra := extra))
      (V2AuthenticatedOpening.leaf Codec.FieldBytes.gf2_128 salt rf sent j) =
      V2WalletHash.SHA256.digest (1 :: V2SignedPrivateLeaf.inputBytes salt rf sent j) := by
  have bytes := V2AuthenticatedOpening.leaf_bytes Codec.FieldBytes.gf2_128 salt rf sent j fits
  change V2WalletHash.SHA256.digest (1 :: List.ofFn salt ++ _) = _
  rw [bytes]
  rfl

end GordieHowe.Folding.V2SignedPublicDigestOpening
