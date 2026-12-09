-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatKnowledge
public import GordieHowe.SPBCS.Setting

@[expose] public section

/-!
# Stock spBCS compiler interface for the two-tree flat switch

The stock compiler receives the actual flat SPIOP: two column Merkle trees,
one shared intermediate parent, exact-size column queries, and a disclosed
final child. An application setting still supplies byte codecs, salts and
the native response format. The outer hash field is fixed at 32 bytes.
-/

namespace GordieHowe.Folding.SwitchFlatROM

open GordieHowe.IOP GordieHowe.SPBCS
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatProtocol
open GordieHowe.Folding.SwitchFlatSPIOP

variable {K : Type} [Field K] [Fintype K]
  (state : State K)
  (middle : Shape K state.O.code.k)
  (final : Shape K middle.code.k)

noncomputable abbrev ideal := SwitchFlatSPIOP.model state middle final

variable (F : Setting (ideal state middle final)
  (Merges.none (SwitchFlatSPIOP.term)) 32)

/-- The compiler maps exactly the two tagged sampled column sets to its
typed Merkle positions. No intermediate root is committed a second time. -/
theorem compiled_queries (x : PUnit)
    (chs : (p : SwitchFlatSPIOP.term.Leaf) → F.model.Items p)
    (ch : Chs (fun _ : PUnit => spec state middle final) SwitchFlatSPIOP.term) :
    (F.queries x).pos chs ch =
      (queryPos state middle final ch).map F.toPos := rfl

/-- The compiled opening schedule has exactly the sum of the two fixed
query cardinalities. -/
theorem compiled_query_count
    (ch : Chs (fun _ : PUnit => spec state middle final) SwitchFlatSPIOP.term) :
    (queryPos state middle final ch).length =
      min 178 state.O.n + min 178 middle.n := by
  exact queryPos_length state middle final ch

end GordieHowe.Folding.SwitchFlatROM
