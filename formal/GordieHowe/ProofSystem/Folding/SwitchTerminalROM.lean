-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminalSPIOP
public import GordieHowe.SPBCS.Setting

@[expose] public section

/-!
# Stock spBCS compilation of the fixed terminal switch

A `Setting` provides the concrete byte codecs, samplers, salts and length
budget. The GH compiler then gives one parent Merkle tree and a compressed
multiproof for the exact-size query positions of the terminal SPIOP. This
file identifies the compiled query schedule; the native byte setting and
causal RBR/ROM knowledge proof remain separate obligations.
-/

namespace GordieHowe.Folding.SwitchTerminalROM

open GordieHowe.IOP GordieHowe.IOP.SPTerm GordieHowe.SPBCS
open GordieHowe.Folding.SwitchChain GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchTerminalProtocol
open GordieHowe.Folding.SwitchTerminalSPIOP

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (shape : Shape K state.O.code.k)

abbrev term := SPTerm.leaf PUnit.unit
noncomputable abbrev ideal := SwitchTerminalSPIOP.model state shape

variable (F : Setting (ideal state shape) (Merges.none term) 32)

/-- The compiler's query phase opens exactly the terminal verifier's
post-disclosure parent-column positions, mapped into the typed Merkle
position format. -/
theorem compiled_queries (x : PUnit)
    (chs : (p : term.Leaf) → F.model.Items p)
    (ch : Chs (fun _ : PUnit => spec state shape) term) :
    (F.queries x).pos chs ch =
      (queryPos state shape ch).map F.toPos := rfl

/-- The terminal parent commitment compiles to exactly one tree of N
16-symbol column leaves. -/
theorem parent_leaf_count :
    (F.model.comp PUnit.unit).nLeaves
      ⟨(0 : Fin 12), by simp [spec]⟩
      ⟨0, by change 0 < 1; decide⟩ = state.O.n := rfl

/-- The stock compiler's query format has exactly the deployed number of
parent columns and no tree longer than the parent domain. -/
theorem compiled_formatBounds :
    F.model.FormatBounds F.queries (min 178 state.O.n) state.O.n := by
  apply F.formatBounds
  · intro ch
    exact (queryPos_length state shape ch).le
  · intro p i τ
    cases p
    exact leaf_count_le state shape i τ

end GordieHowe.Folding.SwitchTerminalROM
