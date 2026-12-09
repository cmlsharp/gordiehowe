-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningReplay

@[expose] public section

namespace GordieHowe.Folding.V2OpeningReplay

open GordieHowe.QROM GordieHowe.SPBCS V2ResponseReplay
open V2OpeningEquations V2WalletWireOuter V2EvaluationTranscript
open V2WalletWire (Layout Parsed SubfieldReader)

variable {K X : Type} [Field K] [DecidableEq K] {fb sb g l κ n kS cap extra : ℕ}

variable (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
  (S : OuterShape) (L : Layout) (G : Grid K L.block L.polyS n) (rd : CReader K)
  (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes (extra+4*(g+l)*fb))
  (prior : X → ByteArray → Option (Boundary K g l L.polyS κ kS))
  (restricted : Bool) (t : ℕ) (ht : t+κ ≤ L.block) (subRows : ℕ) (hq : L.nreq ≤ n-L.block)

/-- The two literal calls extend the E and H response rows on the same
public grid. All physical opening checks use the input saved at load. -/
noncomputable def endState {T : Layout} (grid : Grid K T.block T.polyS n)
    (input : Option (Input K T g l κ n kS)) : State K T g l κ n kS :=
  let extend := extension (fun i => grid.y (grid.base i)) grid.y
  ⟨input, extend ((input.map (fun i => eResponse i.packet.responses)).getD 0),
    extend ((input.map (fun i => hResponse i.packet.responses)).getD 0)⟩

theorem run_last_state (x : X) (bytes : ByteArray) :
    (program FB SB S L G rd ro prior restricted t ht subRows hq).run ((), x, bytes) (Fin.last 2) =
      endState (T := componentLayout fb S L) G
        (load FB SB S L rd ro prior restricted hq x bytes) := by
  rfl

/-- After both extensions, the two remaining tests are exactly the
sumcheck endpoint and the authenticated native opening. -/
theorem finish_end_of_checks {T : Layout} (grid : Grid K T.block T.polyS n)
    (pos : ℕ) (fits : pos + κ ≤ T.block) (subRows offset : ℕ)
    (ro : Query T.digestBytes T.saltBytes kS cap → Out T.digestBytes extra)
    (i : Input K T g l κ n kS)
    (scalar : sumcheckAccepts pos fits i.packet.responses i.challenges i.prior.target)
    (auth : V2AuthenticatedOpening.check FB SB i.packet grid i.challenges i.prior.batch
      (i.prior.accumulate (fun j => i.challenges.gammaAlpha (Fin.natAdd g j))) subRows i.ix
      (endState grid (some i)).eExt (endState grid (some i)).hExt ro offset i.domain = true) :
    finish FB SB grid pos fits subRows offset ro (endState grid (some i)) = true := by
  unfold finish
  change (_ && _) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨scalar, auth⟩

end GordieHowe.Folding.V2OpeningReplay
