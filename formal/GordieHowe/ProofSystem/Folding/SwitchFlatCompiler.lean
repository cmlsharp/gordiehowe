-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatRBR
public import GordieHowe.ProofSystem.Folding.SwitchFlatReaders
public import GordieHowe.ProofSystem.Folding.SwitchFlatFormat
public import GordieHowe.SPBCS.Setting

@[expose] public section

/-!
# Stock spBCS compiler interface for the arbitrary-depth flat verifier

The physical verifier is an actual SPIOP over the one-root-per-stage
tagged Merkle schedule. Its stock compiler queries the exact-size subset
of columns at every stage. Concrete byte encodings and the native
response format are supplied by a `Setting`.
-/

namespace GordieHowe.Folding.SwitchFlatCompiler

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.QROM
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatRecursive
open GordieHowe.Folding.SwitchFlatReaders

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (hpos : 0 < d)

instance queryNonempty (n : ℕ) :
    Nonempty (AdaptiveSwitchProtocol.Query n) := by
  classical
  obtain ⟨Q, _, hcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := min 178 n) (by simp)
  exact ⟨⟨Q, hcard⟩⟩

instance challengeNonempty
    (i : (spec state d sh).ChallengeIdx) :
    Nonempty ((spec state d sh).Challenge i) := by
  change Nonempty ((spec state d sh).Type i.1)
  simp only [spec]
  split
  · infer_instance
  · split
    · split <;> (first | infer_instance | (split <;> infer_instance))
    · infer_instance

variable (F : Setting (physicalModel state d sh hpos) (Merges.none term) 32)

/-- The actual GH byte setting, with its field-array codecs, 512-byte
column leaves, Fisher--Yates query reader, and public context label,
instantiates the arbitrary-depth algebraic verifier at a 32-byte outer
digest. -/
noncomputable def concreteSetting {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (field : CReader K) (context : Digest 32) (e : ℕ) :
    Setting (physicalModel state d sh hpos) (Merges.none term) 32 := by
  change Setting (SwitchFlatView.modelOfCheck state d sh
    (fun f => by classical exact decide ((chain state d sh f hpos).accepts)))
    (Merges.none term) 32
  exact SwitchFlatFormat.setting state d sh FB
    (fun f => by classical exact decide ((chain state d sh f hpos).accepts))
    field context 32 e

/-- The stock compiler opens exactly the tagged physical positions of the
whole flat stream. In particular every intermediate child is one tree,
shared with the next stage as its parent. -/
theorem compiled_queries (x : PUnit)
    (chs : (p : term.Leaf) → F.model.Items p)
    (ch : Chs (fun _ : PUnit => spec state d sh) term) :
    (F.queries x).pos chs ch =
      (queryPos state d sh ch).map F.toPos := rfl

omit [Fintype K] in
/-- The number of openings is the sum of the public, exact cardinalities
at all stages, including widths below 178. -/
theorem compiled_query_count
    (ch : Chs (fun _ : PUnit => spec state d sh) term) :
    (queryPos state d sh ch).length =
      ∑ s : Fin d, min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩) :=
  queryPos_length state d sh ch

/-- The concrete GH byte setting opens the same physical positions. -/
theorem concrete_compiled_queries {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (field : CReader K) (context : Digest 32) (e : ℕ)
    (x : PUnit)
    (chs : (p : term.Leaf) →
      (concreteSetting state d sh hpos FB field context e).model.Items p)
    (ch : Chs (fun _ : PUnit => spec state d sh) term) :
    ((concreteSetting state d sh hpos FB field context e).queries x).pos chs ch =
      (queryPos state d sh ch).map
        (concreteSetting state d sh hpos FB field context e).toPos :=
  compiled_queries state d sh hpos
    (concreteSetting state d sh hpos FB field context e) x chs ch

end GordieHowe.Folding.SwitchFlatCompiler
