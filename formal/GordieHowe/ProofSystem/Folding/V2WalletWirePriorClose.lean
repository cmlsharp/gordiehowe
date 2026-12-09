-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireSharedClose
public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair

@[expose] public section

/-! The compiled signed opening boundary uses the checked hash relation. -/

namespace GordieHowe.Folding.V2WalletWirePriorClose

open GordieHowe.QROM GordieHowe.SPBCS
open V2SignedOpeningPair V2WalletWireNativeTranscript
open V2WalletWireSharedClose V2WalletCryptoNativeSlots V2SHA256GateCore
open scoped Classical

abbrev Byte := GordieHowe.QROM.Byte

theorem prior_sources {K : Type} {g l κ : ℕ} (s : ℕ)
    (sys : SystemMeta) (rd : CReader K)
    (side : V2WalletWireSigned.Domain) (early : ℕ)
    (reduce : Reduction K g l κ)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary K g l s κ 32)
    (h : prior s sys rd side early reduce x domain = some boundary) :
    ∃ ps main pre,
      prefixes x.2 x.1 sys = some ps ∧
      ps.getLast? = some main ∧
      V2WalletWireBranches.preGamma x.2 main side = some pre := by
  unfold prior at h
  cases hps : prefixes x.2 x.1 sys with
  | none => simp [hps] at h
  | some ps =>
    cases hearly : ps[early]? with
    | none => simp [hps, hearly] at h
    | some batchPre =>
      cases hmain : ps.getLast? with
      | none => simp [hps, hearly, hmain] at h
      | some main =>
        cases hpre : V2WalletWireBranches.preGamma x.2 main side with
        | none => simp [hps, hearly, hmain, hpre] at h
        | some pre =>
          exact ⟨ps, main, pre, rfl, hmain, hpre⟩

/-- A source-derived circuit witness tied to the exact compiled prior call.
The shared final tape is still a source relation to be placed into the
outer packet circuit; this structure records that binding explicitly. -/
structure HashWitness (F : Type) [Field F]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : SystemMeta) (side : V2WalletWireSigned.Domain)
    (C n : ℕ) (checks : QuadraticSystem F (Cell C n)) where
  ps : List (List Byte)
  main : List Byte
  pre : List Byte
  points : List (List Byte)
  finalTape : List Byte
  prefixes_ok : prefixes packet statement sys = some ps
  main_ok : ps.getLast? = some main
  pre_ok : V2WalletWireBranches.preGamma packet main side = some pre
  points_ok : V2WalletWireGkrTrace.gkrPoints packet main side = some points
  points_count : points.length = n
  final_native : ∃ physical,
    V2WalletWireGkrTrace.replayPoints packet.seed
      (if side = .A then V2WalletWireBranches.aGkrEvents
        else V2WalletWireBranches.hGkrEvents)
      (V2WalletWireBranches.nestedPrefix main side 1) physical =
        some (finalTape, [], points)
  final_length : finalTape.length = C
  assignment : Cell C n → F
  holds : checks.Holds assignment
  tape_source : ∀ z : Fin (32 + C) × Fin 8,
    assignment (tapeCell z) = boolVal ((BitVec.ofNat 8
      (slotTape packet.seed (fun i : Fin C => finalTape.getD i.val 0) z.1).val).getLsbD z.2.val)

abbrev AHashWitness (F : Type) [Field F]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : SystemMeta) :=
  HashWitness F packet statement sys .A 314397 196 (signedACircuit F)

abbrev HHashWitness (F : Type) [Field F]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : SystemMeta) :=
  HashWitness F packet statement sys .H 107634 176 (signedHCircuit F)

theorem HashWitness.sound {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} {side : V2WalletWireSigned.Domain}
    {C n : ℕ} (events : List V2WalletWireBranches.Event) (start : ℕ)
    (w : HashWitness F packet statement sys side C n
      (circuit F C n (nativeSchedule events start n)))
    (hevents : (if side = .A then V2WalletWireBranches.aGkrEvents
      else V2WalletWireBranches.hGkrEvents) = events)
    (hstart : (V2WalletWireBranches.nestedPrefix w.main side 1).length = start)
    (hcap : C = V2WalletWireLengthSchedule.endLength events start)
    (i : Fin n) (j : Fin 41) (t : Fin 8) :
    w.assignment (siteCell i (V2WalletCryptoClosePointFixed.writeCell (j, t))) =
      boolVal ((BitVec.ofNat 8
        ((closePoint packet.seed (w.points.getD i.val [])).getD j.val 0).val).getLsbD t.val) := by
  obtain ⟨physical, hr⟩ := w.final_native
  rw [hevents] at hr
  have hi : i.val < w.points.length := by
    rw [w.points_count]
    exact i.isLt
  let ip : Fin w.points.length := ⟨i.val, hi⟩
  have hp : w.points.getD i.val [] ∈ w.points := by
    rw [List.getD_eq_getElem (l := w.points) (d := []) hi]
    exact List.getElem_mem hi
  obtain ⟨hcopies, hlengths⟩ := parts C n (nativeSchedule events start n)
    w.assignment w.holds
  have hslot : ∀ z : Fin (32 + C) × Fin 8,
      (w.assignment ∘ siteMap i)
        (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.tapeCell z))) =
        boolVal ((BitVec.ofNat 8
          (slotTape packet.seed
            (fun k : Fin C => w.finalTape.getD k.val 0) z.1).val).getLsbD z.2.val) := by
    intro z
    exact w.tape_source z
  have hsched : (w.points.getD i.val []).length =
      nativeSchedule events start n i := by
    have hs := schedule_replay packet.seed events start
      (V2WalletWireBranches.nestedPrefix w.main side 1) physical
      w.finalTape [] w.points hstart hr ip
    rw [List.getD_eq_getElem (l := w.points) (d := []) hi]
    simpa [nativeSchedule, ip] using hs
  have hlength : ∀ z : Fin (C + 1),
      (w.assignment ∘ siteMap i)
        (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.lengthCell z))) =
        boolVal (z.val = (w.points.getD i.val []).length) := by
    intro z
    change w.assignment (lengthCell i z) = _
    rw [hlengths i z, hsched]
  exact V2WalletWirePointTape.site_sound packet.seed events start
    (V2WalletWireBranches.nestedPrefix w.main side 1) physical
    w.finalTape [] w.points hstart hr
    (w.points.getD i.val []) hp C hcap
    (w.assignment ∘ siteMap i) (hcopies i) hslot hlength j t

theorem AHashWitness.sound {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} (w : AHashWitness F packet statement sys)
    (i : Fin 196) (j : Fin 41) (t : Fin 8) :
    w.assignment (siteCell i (V2WalletCryptoClosePointFixed.writeCell (j, t))) =
      boolVal ((BitVec.ofNat 8
        ((closePoint packet.seed (w.points.getD i.val [])).getD j.val 0).val).getLsbD t.val) := by
  have hmain := V2WalletWireMainLength.prefixes_last_length
    packet statement sys w.ps w.main w.prefixes_ok w.main_ok
  have hstart : (V2WalletWireBranches.nestedPrefix w.main .A 1).length = 25587 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length w.main).1
    omega
  exact HashWitness.sound V2WalletWireBranches.aGkrEvents 25587 w rfl hstart
    V2WalletWirePointTape.signed_gkr_final_lengths.1.symm i j t

theorem HHashWitness.sound {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} (w : HHashWitness F packet statement sys)
    (i : Fin 176) (j : Fin 41) (t : Fin 8) :
    w.assignment (siteCell i (V2WalletCryptoClosePointFixed.writeCell (j, t))) =
      boolVal ((BitVec.ofNat 8
        ((closePoint packet.seed (w.points.getD i.val [])).getD j.val 0).val).getLsbD t.val) := by
  have hmain := V2WalletWireMainLength.prefixes_last_length
    packet statement sys w.ps w.main w.prefixes_ok w.main_ok
  have hstart : (V2WalletWireBranches.nestedPrefix w.main .H 1).length = 25581 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length w.main).2
    omega
  exact HashWitness.sound V2WalletWireBranches.hGkrEvents 25581 w rfl hstart
    V2WalletWirePointTape.signed_gkr_final_lengths.2.symm i j t

theorem aPrior_hashWitness_exists {F : Type} [Field F]
    (sys : SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GoldilocksExt2 29 3 17 463 32)
    (h : prior 17 sys CReader.goldilocksExt2 .A 2 R.A x domain =
      some boundary) :
    Nonempty (AHashWitness F x.2 x.1 sys) := by
  obtain ⟨ps, main, pre, hps, hmain, hpre⟩ := prior_sources
    17 sys CReader.goldilocksExt2 .A 2 R.A x domain boundary h
  obtain ⟨points, hgkr⟩ :=
    V2WalletWirePointTape.preGamma_gkrPoints x.2 main .A pre hpre
  obtain ⟨physical, endTr, hr, hend, hcount, a, ha, hsource⟩ :=
    signedA_honest_native (K := F) x.2 main points
      (V2WalletWireMainLength.prefixes_last_length x.2 x.1 sys ps main hps hmain)
      hgkr
  exact ⟨⟨ps, main, pre, points, endTr, hps, hmain, hpre, hgkr,
    hcount, ⟨physical, hr⟩, hend, a, ha, hsource⟩⟩

noncomputable def aPrior_hashWitness {F : Type} [Field F]
    (sys : SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GoldilocksExt2 29 3 17 463 32)
    (h : prior 17 sys CReader.goldilocksExt2 .A 2 R.A x domain =
      some boundary) : AHashWitness F x.2 x.1 sys :=
  Classical.choice (aPrior_hashWitness_exists sys R x domain boundary h)

theorem hPrior_hashWitness_exists {F : Type} [Field F]
    (sys : SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GF2_128 53 11 29 619 32)
    (h : prior 29 sys CReader.gf2_128 .H 3 R.H x domain =
      some boundary) :
    Nonempty (HHashWitness F x.2 x.1 sys) := by
  obtain ⟨ps, main, pre, hps, hmain, hpre⟩ := prior_sources
    29 sys CReader.gf2_128 .H 3 R.H x domain boundary h
  obtain ⟨points, hgkr⟩ :=
    V2WalletWirePointTape.preGamma_gkrPoints x.2 main .H pre hpre
  obtain ⟨physical, endTr, hr, hend, hcount, a, ha, hsource⟩ :=
    signedH_honest_native (K := F) x.2 main points
      (V2WalletWireMainLength.prefixes_last_length x.2 x.1 sys ps main hps hmain)
      hgkr
  exact ⟨⟨ps, main, pre, points, endTr, hps, hmain, hpre, hgkr,
    hcount, ⟨physical, hr⟩, hend, a, ha, hsource⟩⟩

noncomputable def hPrior_hashWitness {F : Type} [Field F]
    (sys : SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GF2_128 53 11 29 619 32)
    (h : prior 29 sys CReader.gf2_128 .H 3 R.H x domain =
      some boundary) : HHashWitness F x.2 x.1 sys :=
  Classical.choice (hPrior_hashWitness_exists sys R x domain boundary h)

end GordieHowe.Folding.V2WalletWirePriorClose
