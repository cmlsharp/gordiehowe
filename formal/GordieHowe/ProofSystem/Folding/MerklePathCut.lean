-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Init

@[expose] public section

/-!
# Cutting a Merkle authentication path at a public top digest

`hash` is the pinned binary digest compressor. A `Path` keeps its public child-side
sequence and equally long private sibling-digest sequence separate. A `Context` is
the public remainder tree with one hole; its sibling subtrees can have arbitrary shapes.

The cut replaces the lower bottom-up path by a publicly supplied top digest.
Its exact algebraic obligation is `top = pathDigest hash path leaf`. With that
obligation, the original and cut root checks agree, including all sibling values
and all other verifier checks. This file makes no claim about hash collision
resistance, transcript binding, parsers, or how the top obligation is proved.
-/

namespace GordieHowe.Folding.MerklePathCut

universe u

variable {Digest : Type u}

/-- A binary Merkle tree; leaves are already digests. -/
inductive Tree (Digest : Type u) where
  | leaf : Digest → Tree Digest
  | branch : Tree Digest → Tree Digest → Tree Digest

/-- The digest of a tree using one fixed ordered binary compressor. -/
def Tree.digest (hash : Digest → Digest → Digest) : Tree Digest → Digest
  | .leaf value => value
  | .branch left right => hash (left.digest hash) (right.digest hash)

/-- A remainder tree with one subtree hole. `left` and `right` retain
arbitrary known sibling subtrees. -/
inductive Context (Digest : Type u) where
  | hole : Context Digest
  | left : Context Digest → Tree Digest → Context Digest
  | right : Tree Digest → Context Digest → Context Digest

/-- Splice the lower tree into the unique hole. -/
def Context.plug : Context Digest → Tree Digest → Tree Digest
  | .hole, lower => lower
  | .left above sibling, lower => .branch (above.plug lower) sibling
  | .right sibling above, lower => .branch sibling (above.plug lower)

/-- Evaluate the remainder with a supplied digest at its hole. -/
def Context.rootWith (hash : Digest → Digest → Digest) : Context Digest → Digest → Digest
  | .hole, top => top
  | .left above sibling, top => hash (above.rootWith hash top) (sibling.digest hash)
  | .right sibling above, top => hash (sibling.digest hash) (above.rootWith hash top)

/-- Splicing preserves the digest, with no restriction on sibling-subtree sizes. -/
theorem Context.digest_plug (hash : Digest → Digest → Digest)
    (above : Context Digest) (lower : Tree Digest) :
    (above.plug lower).digest hash = above.rootWith hash (lower.digest hash) := by
  induction above with
  | hole => rfl
  | left above sibling ih => simp [Context.plug, Tree.digest, Context.rootWith, ih]
  | right sibling above ih => simp [Context.plug, Tree.digest, Context.rootWith, ih]

/-- A pinned bottom-up path: `true` means the current digest is the right child,
and `false` means it is the left child. -/
structure Path (Digest : Type u) where
  sides : List Bool
  siblings : List Digest
  same_length : sides.length = siblings.length

/-- One bottom-up hash step with the exact sibling for that level. -/
def step (hash : Digest → Digest → Digest) (current : Digest)
    (side : Bool × Digest) : Digest :=
  if side.1 then hash side.2 current else hash current side.2

/-- The digest obtained from the lower leaf and the prescribed path. -/
def pathDigest (hash : Digest → Digest → Digest)
    (path : Path Digest) (leaf : Digest) : Digest :=
  (path.sides.zip path.siblings).foldl (step hash) leaf

/-- Turn a bottom-up authentication path into a one-hole context whose
sibling digests appear as leaves. -/
def pathContext (path : Path Digest) : Context Digest :=
  (path.sides.zip path.siblings).foldl
    (fun above side => if side.1 then .right (.leaf side.2) above
      else .left above (.leaf side.2)) .hole

/-- The path and the context apply exactly the same ordered sibling hashes. -/
theorem pathContext_rootWith (hash : Digest → Digest → Digest)
    (path : Path Digest) (leaf : Digest) :
    (pathContext path).rootWith hash leaf = pathDigest hash path leaf := by
  have hfold : ∀ (steps : List (Bool × Digest)) (above : Context Digest) (input : Digest),
      ((steps.foldl (fun ctx side => if side.1 then
          Context.right (Tree.leaf side.2) ctx else
          Context.left ctx (Tree.leaf side.2)) above).rootWith hash input) =
        steps.foldl (step hash) (above.rootWith hash input) := by
    intro steps
    induction steps with
    | nil => intro above input; rfl
    | cons side steps ih =>
        intro above input
        simp only [List.foldl_cons]
        rw [ih]
        cases side with
        | mk direction sibling =>
            cases direction <;> rfl
  exact hfold _ .hole leaf

/-- The full lower path tree splices into any arbitrary remainder context. -/
theorem digest_plug_path (hash : Digest → Digest → Digest)
    (above : Context Digest) (path : Path Digest) (leaf : Digest) :
    (above.plug ((pathContext path).plug (.leaf leaf))).digest hash =
      above.rootWith hash (pathDigest hash path leaf) := by
  rw [Context.digest_plug, Context.digest_plug, pathContext_rootWith]
  rfl

/-- Original root verification and cut root verification are equivalent when
the public top equals the digest computed from the same lower path. -/
theorem root_check_iff (hash : Digest → Digest → Digest)
    (above : Context Digest) (path : Path Digest)
    (leaf top expectedRoot : Digest) (htop : top = pathDigest hash path leaf) :
    expectedRoot = (above.plug ((pathContext path).plug (.leaf leaf))).digest hash ↔
      expectedRoot = above.rootWith hash top := by
  rw [digest_plug_path, htop]

/-- A nonempty ordered block of wallets with a fixed public remainder context
`above` at each position. Here the lower paths are fixed; the next theorem
quantifies over one joint tuple of private sibling paths. The remaining verifier
checks are arbitrary predicates indexed by the same fixed order. -/
theorem block_check_iff {n : Nat} (hash : Digest → Digest → Digest)
    (paths : Fin (Nat.succ n) → Path Digest)
    (leaves tops roots : Fin (Nat.succ n) → Digest)
    (above : Fin (Nat.succ n) → Context Digest)
    (remaining : Fin (Nat.succ n) → Prop)
    (htops : ∀ i, tops i = pathDigest hash (paths i) (leaves i)) :
    (∀ i, remaining i ∧
      roots i = (above i |>.plug ((pathContext (paths i)).plug (.leaf (leaves i)))).digest hash) ↔
    (∀ i, remaining i ∧ roots i = (above i).rootWith hash (tops i)) := by
  constructor
  · intro h i
    exact ⟨(h i).1, (root_check_iff hash (above i) (paths i)
      (leaves i) (tops i) (roots i) (htops i)).mp (h i).2⟩
  · intro h i
    exact ⟨(h i).1, (root_check_iff hash (above i) (paths i)
      (leaves i) (tops i) (roots i) (htops i)).mpr (h i).2⟩

/-- Existential block form. The directions, leaves, public top digests, roots,
remainder contexts, and other verifier checks are fixed outside the witness.
The one witness is a tuple of paths (hence private sibling lists of exactly the
public lengths). On the original side, the *same* paths must have the pinned
directions and yield the *same* public top digests. The cut side separates native
remainder validity from existence of this lower-path witness. -/
theorem exists_private_paths_block_check_iff {n : Nat}
    (hash : Digest → Digest → Digest)
    (sides : Fin (Nat.succ n) → List Bool)
    (leaves tops roots : Fin (Nat.succ n) → Digest)
    (above : Fin (Nat.succ n) → Context Digest)
    (remaining : Fin (Nat.succ n) → Prop) :
    (∃ paths : Fin (Nat.succ n) → Path Digest,
      (∀ i, (paths i).sides = sides i ∧
        tops i = pathDigest hash (paths i) (leaves i)) ∧
      (∀ i, remaining i ∧
        roots i = (above i |>.plug
          ((pathContext (paths i)).plug (.leaf (leaves i)))).digest hash)) ↔
    ((∀ i, remaining i ∧ roots i = (above i).rootWith hash (tops i)) ∧
      ∃ paths : Fin (Nat.succ n) → Path Digest,
        ∀ i, (paths i).sides = sides i ∧
          tops i = pathDigest hash (paths i) (leaves i)) := by
  constructor
  · rintro ⟨paths, hpaths, horiginal⟩
    have htops : ∀ i, tops i = pathDigest hash (paths i) (leaves i) :=
      fun i => (hpaths i).2
    exact ⟨(block_check_iff hash paths leaves tops roots above remaining htops).mp
      horiginal, ⟨paths, hpaths⟩⟩
  · rintro ⟨hcut, paths, hpaths⟩
    refine ⟨paths, hpaths, ?_⟩
    exact (block_check_iff hash paths leaves tops roots above remaining
      (fun i => (hpaths i).2)).mpr hcut

end GordieHowe.Folding.MerklePathCut
