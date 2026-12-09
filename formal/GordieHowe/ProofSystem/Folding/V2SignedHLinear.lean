-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningSolveHLinear
public import GordieHowe.ProofSystem.Folding.V2SignedSolvePart

@[expose] public section

/-!
# The signed grids' physical H correction

The A/H coefficient functions use their pinned native grids. The 17/29
upper response words come from the parsed packet; systematic H values come
from the projected low map. These lemmas remove a separate H-at-query input
from each signed omitted-column source circuit.
-/

namespace GordieHowe.Folding.V2SignedHLinear

open GordieHowe.SPBCS
open GordieHowe.Folding.V2OpeningHLinear
open GordieHowe.Folding.V2OpeningSolveHLinear
open GordieHowe.Folding.V2OpeningSolvePart
open GordieHowe.Folding.V2OpeningEquations
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2EvaluationTranscript

noncomputable abbrev aForm (j : Fin 3584) := form V2WalletGrids.aGrid j
noncomputable abbrev hForm (j : Fin 9795) := form V2WalletGrids.hGrid j

/-- Even when a queried A position equals one of the 17 upper nodes, the
affine form returns that exact physical response word. -/
theorem a_upper (r : Responses GoldilocksExt2 512 17 9)
    (low : Fin 3584 → GoldilocksExt2) (i : Fin 17) :
    (aForm (V2WalletGrids.aGrid.upper i)).eval
      (assignment V2WalletGrids.aGrid r low) =
      r.1 (Fin.natAdd 512 i) :=
  form_upper V2WalletGrids.aGrid r low i

theorem h_upper (r : Responses GF2_128 653 29 10)
    (low : Fin 9795 → GF2_128) (i : Fin 29) :
    (hForm (V2WalletGrids.hGrid.upper i)).eval
      (assignment V2WalletGrids.hGrid r low) =
      r.1 (Fin.natAdd 653 i) :=
  form_upper V2WalletGrids.hGrid r low i

/-- On the real systematic H projection, the A affine form equals the
interpolation of the full parsed H array at every encoded position. -/
theorem a_full (r : Responses GoldilocksExt2 512 17 9) (j : Fin 3584) :
    (aForm j).eval (assignment V2WalletGrids.aGrid r
      (extension (fun i => V2WalletGrids.aGrid.y (V2WalletGrids.aGrid.base i))
        V2WalletGrids.aGrid.y (hResponse r))) =
      GordieHowe.LigeroInterpolation.interpolateEval
        (V2OpeningPolynomial.nodes V2WalletGrids.aGrid) r.1
        (V2WalletGrids.aGrid.y j) :=
  form_full V2WalletGrids.aGrid r j

theorem h_full (r : Responses GF2_128 653 29 10) (j : Fin 9795) :
    (hForm j).eval (assignment V2WalletGrids.hGrid r
      (extension (fun i => V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.base i))
        V2WalletGrids.hGrid.y (hResponse r))) =
      GordieHowe.LigeroInterpolation.interpolateEval
        (V2OpeningPolynomial.nodes V2WalletGrids.hGrid) r.1
        (V2WalletGrids.hGrid.y j) :=
  form_full V2WalletGrids.hGrid r j

theorem a_source_sound (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32)
    (b : Batch GoldilocksExt2 29 17)
    (A : Fin 29 → Fin 463 → GoldilocksExt2)
    (sent : Entries GoldilocksExt2 29 49)
    (ix : Fin 49 ↪ Fin (3584-512))
    (eExt hExt : Fin 3584 → GoldilocksExt2)
    (v : V2SignedSolvePart.APort → GoldilocksExt2)
    (hb : BaseBound v V2WalletGrids.aGrid ch b A sent ix eExt)
    (hv : V2SignedSolvePart.aSource.Satisfied (QuadraticLayer.input
      (linearized V2WalletGrids.aGrid r hExt ix v))) :
    ∀ j, (v (.r j), v (.fstar j)) =
      reconstruct V2WalletGrids.aGrid r ch b A sent ix eExt hExt j :=
  source_sound V2WalletGrids.aGrid r ch b A sent ix eExt hExt v hb hv

theorem h_source_sound (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32)
    (b : Batch GF2_128 53 29)
    (A : Fin 53 → Fin 619 → GF2_128)
    (sent : Entries GF2_128 53 34)
    (ix : Fin 34 ↪ Fin (9795-653))
    (eExt hExt : Fin 9795 → GF2_128)
    (v : V2SignedSolvePart.HPort → GF2_128)
    (hb : BaseBound v V2WalletGrids.hGrid ch b A sent ix eExt)
    (hv : V2SignedSolvePart.hSource.Satisfied (QuadraticLayer.input
      (linearized V2WalletGrids.hGrid r hExt ix v))) :
    ∀ j, (v (.r j), v (.fstar j)) =
      reconstruct V2WalletGrids.hGrid r ch b A sent ix eExt hExt j :=
  source_sound V2WalletGrids.hGrid r ch b A sent ix eExt hExt v hb hv

/-- The computed H correction reaches the exact A Merkle leaf bytes,
including parsed nonce order, without an H-at-query input port. -/
theorem a_packet_leaves {cap : ℕ} (I : V2SignedSolvePart.AInput)
    (sent : Entries GoldilocksExt2 29 49)
    (hsent : V2AuthenticatedOpening.sentRows (q := 49) 29 I.packet.columns = some sent)
    (eExt hExt : Fin 3584 → GoldilocksExt2)
    (v : V2SignedSolvePart.APort → GoldilocksExt2)
    (hb : BaseBound v V2WalletGrids.aGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
      sent I.ix eExt)
    (hv : V2SignedSolvePart.aSource.Satisfied (QuadraticLayer.input
      (linearized V2WalletGrids.aGrid I.packet.responses hExt I.ix v))) :
    (List.ofFn fun j : Fin 49 => V2AuthenticatedOpening.leaf (cap := cap)
      Codec.FieldBytes.goldilocksExt2
      ((Codec.chunks 49 V2WalletWireSigned.aLayout.saltBytes I.packet.nonces) j)
      (v (.r j), v (.fstar j)) sent j) =
      V2AuthenticatedOpening.leaves (cap := cap) Codec.FieldBytes.goldilocksExt2
        I.packet V2WalletGrids.aGrid I.challenges I.prior.batch
        (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
        sent I.ix eExt hExt := by
  have hbind := (bound_iff V2WalletGrids.aGrid I.packet.responses I.challenges
    I.prior.batch
    (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
    sent I.ix eExt hExt v).mpr hb
  simpa [linearized] using V2SignedSolvePart.a_packet_leaves (cap := cap) I sent
    hsent eExt hExt (linearized V2WalletGrids.aGrid I.packet.responses hExt I.ix v)
    hbind hv

theorem h_packet_leaves {cap : ℕ} (I : V2SignedSolvePart.HInput)
    (sent : Entries GF2_128 53 34)
    (hsent : V2AuthenticatedOpening.sentRows (q := 34) 53 I.packet.columns = some sent)
    (eExt hExt : Fin 9795 → GF2_128)
    (v : V2SignedSolvePart.HPort → GF2_128)
    (hb : BaseBound v V2WalletGrids.hGrid I.challenges I.prior.batch
      (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
      sent I.ix eExt)
    (hv : V2SignedSolvePart.hSource.Satisfied (QuadraticLayer.input
      (linearized V2WalletGrids.hGrid I.packet.responses hExt I.ix v))) :
    (List.ofFn fun j : Fin 34 => V2AuthenticatedOpening.leaf (cap := cap)
      Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 V2WalletWireSigned.hLayout.saltBytes I.packet.nonces) j)
      (v (.r j), v (.fstar j)) sent j) =
      V2AuthenticatedOpening.leaves (cap := cap) Codec.FieldBytes.gf2_128
        I.packet V2WalletGrids.hGrid I.challenges I.prior.batch
        (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
        sent I.ix eExt hExt := by
  have hbind := (bound_iff V2WalletGrids.hGrid I.packet.responses I.challenges
    I.prior.batch
    (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
    sent I.ix eExt hExt v).mpr hb
  simpa [linearized] using V2SignedSolvePart.h_packet_leaves (cap := cap) I sent
    hsent eExt hExt (linearized V2WalletGrids.hGrid I.packet.responses hExt I.ix v)
    hbind hv

end GordieHowe.Folding.V2SignedHLinear
