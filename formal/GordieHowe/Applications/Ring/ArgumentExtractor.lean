-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.ArgumentRing
public import GordieHowe.Applications.Ring.RingForgerGames

@[expose] public section

/-!
# The binding-route extractor of an argument read at ring statements

The binding route of the ring theorems (`GordieHowe/Applications/Ring/RingForgerGames.lean`,
`insiderForgeProb_le_muEufProbWithin_std`) reads a binding-route extractor of the ring proof system
(`RingSignature.ProofSystem.RingExtractor`). For a non-interactive argument read at ring statements
(`Argument.ringProofSystem`, `GordieHowe/Applications/Ring/ArgumentRing.lean`) it is the
argument's knowledge bound read at ring statements (`NARG.QROM.Verifier.KnowledgeBound.comap`)
through the soundness of the reading (`StmtVerifiesRing.mem_ringRelAll`), at a list extractor.

- `Argument.ringExtractor`: the extractor, compiled by the argument's verifier read at ring
  statements (`Argument.compiledBy_ringProofSystem`), for the ring relation at every oracle.
-/

namespace GordieHowe.NARG.QROM.Argument

open GordieHowe.QROM GordieHowe.RingSignature GordieHowe.Ring
open scoped ENNReal

variable {m k e N : ℕ} {Qy X₀ W Inp Proof Pf Coins : Type} {T : Signature.SchemeTypes}
  {RMsg : Type} {B : BaseSigner (Bits m) (XOut k e) N T RMsg} {adm : KeyRing B.PK N → Prop}
  {rel : Set (X₀ × W)} {relH : Set (X₀ × Inp)}
  (A : Argument m k e Qy X₀ Inp Proof Pf Coins)
  (dec : ∀ h, DecidablePred (A.verifier.Accepted h)) (V : StmtVerifiesRing rel relH B adm)

/-- **The binding-route extractor of an argument read at ring statements**: the list extractor
`extL` at the statement of a ring statement, its witnesses read by `V.wit`, with the knowledge bound
`K` of the argument's verifier for `rel` at `extL` read as multisets (`hext`) read at ring
statements (`KnowledgeBound.comap` through `V.mem_ringRelAll`), for the ring relation at every
oracle, and the fallbacks `c₀`, `f₀`. -/
noncomputable def ringExtractor (extL : X₀ → DB (Bits m) (Out k e) → List W)
    {ext : X₀ → DB (Bits m) (Out k e) → Multiset W} (hext : ∀ x D, (extL x D : Multiset W) = ext x D)
    {β : ℕ → ℝ≥0∞} (K : A.verifier.KnowledgeBound rel ext β)
    (c₀ : RingStmt B × NARG.Claim X₀ Pf) (f₀ : B.MUForgery) :
    (A.ringProofSystem dec V.stmt V.check V.input).RingExtractor
      (NARG.Verifier.comap A.verifier V.stmt V.check) adm where
  rel := ringRelAll B adm
  ext x D := (extL (V.stmt x) D).map (V.wit x)
  β := β
  claim₀ := c₀
  forgery₀ := f₀
  compiled := A.compiledBy_ringProofSystem dec V.stmt V.check V.input
  bound := by
    have K' := K.comap V.stmt V.check (ringRelAll B adm) V.wit V.mem_ringRelAll
    have hx : (fun x D => ((extL (V.stmt x) D).map (V.wit x) : Multiset (RingWit B))) =
        fun x D => (ext (V.stmt x) D).map (V.wit x) := by
      funext x D
      rw [← hext, Multiset.map_coe]
    rw [hx]
    exact K'
  rel_sub := fun _ h => h

end GordieHowe.NARG.QROM.Argument
