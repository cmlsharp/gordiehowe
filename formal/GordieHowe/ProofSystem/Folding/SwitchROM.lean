-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchSPIOP
public import GordieHowe.SPBCS.Setting

@[expose] public section

/-!
# The fixed parent-column IOP through the spBCS setting

A concrete setting supplies byte codecs, samplers and a length budget. The
compiler makes the one tree of parent columns into a Merkle tree and uses a
compressed multiproof. These identities identify the verifier's requested
Merkle positions and their leaf count; constructing the setting from the
native byte layout and proving an RBR bound for the adaptive switch remain
separate obligations.
-/

namespace GordieHowe.Folding.SwitchROM

open GordieHowe.IOP GordieHowe.IOP.SPTerm GordieHowe.SPBCS
open SwitchSPIOP

variable {K : Type} [Field K] {N kMin : ℕ}

abbrev term := SPTerm.leaf PUnit.unit
noncomputable abbrev ideal (Q : Finset (Fin N)) := oneStage (K := K) Q

variable (Q : Finset (Fin N))
  (F : Setting (ideal (K := K) Q) (Merges.none term) kMin)

/-- The compiled parent message has one Merkle tree with exactly `N` column
leaves. -/
theorem compiled_parent_leaf_count :
    (F.model.comp PUnit.unit).nLeaves ⟨⟨0, by decide⟩, rfl⟩
      ⟨0, by change 0 < 1; decide⟩ = N := rfl

/-- The compiled query phase opens exactly the IOP's selected column
positions, with the setting's typed position map. -/
theorem compiled_queries (expected : Table K N)
    (chs : (p : term.Leaf) → F.model.Items p)
    (ch : Chs (fun _ : PUnit => protocol (K := K) (N := N)) term) :
    (F.queries expected).pos chs ch =
      (queryPos (K := K) Q).map F.toPos := rfl

end GordieHowe.Folding.SwitchROM
