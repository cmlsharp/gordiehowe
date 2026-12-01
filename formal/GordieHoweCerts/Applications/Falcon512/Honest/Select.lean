-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Honest.Hash

@[expose] public section

/-!
# GordieHowe: the honest selection of a native Falcon program

The honest values of `h2p.select` (`selVal`): the selected words (`select.raw.words`) the packed
samples of the honest input, the counter and the completion flags the honest route of the
selection model (`Model.honestRoute`) on Falcon's candidate stream, in the selection's field
(`selF`). At the source environment of honest values, the stream is the candidate stream
(`natOfBits_selSample_hash`), so the gadget holds at every `δ` (`SelectFirstCutoff.complete`) and with
it the four predicates (`SelectMatches.holds_of_run`). Generic in the program (`FalconHSelHonest`:
the selection's committed values, decided per program) and the fields.
-/

namespace GordieHowe.Falcon512

open GordieHowe.Bits GordieHowe.Keccak GordieHowe.KeccakTrace

/-- **The selection's committed values** (each program instantiates them from its generated
facts): the selected words (`selectRawWords`) with their bit view (`selectRaw`, the identity
`selectRawViewIdx` on `512` words), the counter (`selectCount`) and the completion flags
(`selectFull`), committed cells of field `0`. -/
class FalconHSelHonest (program : RealizedProgram) [N : FalconHNames program] : Prop where
  /-- The selection's committed values. -/
  sel_checks : program.privCellB N.selectRawWords = true ∧ program.privCellB N.selectCount = true ∧
    program.privCellB N.selectFull = true ∧
    program.isBitsB N.selectRaw N.selectRawWords N.selectRawViewIdx = true ∧
    program.valueField N.selectRawWords = 0 ∧ program.valueField N.selectRaw = 0 ∧
    program.valueField N.selectCount = 0 ∧ program.valueField N.selectFull = 0 ∧
    (program.value N.selectRawWords).size = 512 ∧ (program.value N.selectRaw).size = 8192 ∧
    (program.value N.selectCount).size = 717 ∧ (program.value N.selectFull).size = 205 ∧
    N.selectRawViewIdx.size = 512 ∧ (∀ j < 512, N.selectRawViewIdx.entry j = j) ∧
    (program.value N.selectRawWords).type.nodeName = some "GF(2^16)"

open FalconHSelHonest

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : FalconHNames program] [FalconHHonest program]
  [FalconHSelHonest program]
  {FH FA : RealizedProgram.FieldInterp} [HField FH] [AReading FA] [FalconHBase program]
  [FalconHConsts program FH] [FalconSelField program FH FA]

set_option hygiene false in
local notation "interp" => RealizedProgram.falconInterpOf FH FA

section Values

variable {L : ℕ} (y : Falcon512.PoP.HonestInput L)

/-- **Falcon's candidate stream** of the honest input's nonce and message. -/
-- spec-side
def hStream : Fin falcon512.S → ℕ :=
  Falcon512.streamCandidates falcon512 shake256 (List.ofFn y.nonce) (List.ofFn y.message)

variable (program FH FA) in
/-- **The honest route** of the selection: the model's route on the candidate stream, in the
selection's field. -/
-- spec-side
def hRoute : Fin 717 → CutoffRoute (interp
    (RealizedProgram.SelectShape.field program N.selShape)).K :=
  SelectFirstCutoff.Model.honestRoute 512 (selF (program := program) (FH := FH) (FA := FA)) 61445
    (hStream y)

variable (program FH FA) in
/-- **The honest values of the selection**: the selected words (`selectRawWords`) pack the samples'
bits (`Bits.constBit`), the counter (`selectCount`) and the completion flags (`selectFull`) are the
honest route's, read from the selection's field; `0` elsewhere.

Running time: computing these values takes one SHAKE256 call (the stream) and a scan of its `717`
candidates. This running time is argued here, not proved in Lean. -/
-- spec-side
def selVal (v i : ℕ) : (interp (program.valueField v)).K :=
  if v = N.selectRawWords then
    RealizedProgram.castElt (a := 0) (PackedClaim.pack (HField.packing (FH := FH)) fun b =>
      decide (Bits.constBit (K := FH.K) (if h : i < 512 then y.samples ⟨i, h⟩ else 0) b = 1))
  else if v = N.selectCount then RealizedProgram.castElt
      (a := RealizedProgram.SelectShape.field program N.selShape)
    (if h : i < 717 then (hRoute program FH FA y ⟨i, h⟩).count_enc else 0)
  else if v = N.selectFull then RealizedProgram.castElt
      (a := RealizedProgram.SelectShape.field program N.selShape)
    (if h : i < 205 then (hRoute program FH FA y ⟨512 + i, by omega⟩).full else 0)
  else 0

/-- **The selected-sample role packs the input's sample bits.** -/
theorem selVal_raw (i : ℕ) : selVal program FH FA y N.selectRawWords i =
    RealizedProgram.castElt (a := 0) (PackedClaim.pack (HField.packing (FH := FH)) fun b =>
      decide (Bits.constBit (K := FH.K) (if h : i < 512 then y.samples ⟨i, h⟩ else 0) b = 1)) := by
  unfold selVal
  rw [if_pos rfl]

/-- **The selection-counter role reads the honest route's counter.** -/
theorem selVal_count (i : ℕ) : selVal program FH FA y N.selectCount i =
    RealizedProgram.castElt (a := RealizedProgram.SelectShape.field program N.selShape)
      (if h : i < 717 then (hRoute program FH FA y ⟨i, h⟩).count_enc else 0) := by
  obtain ⟨h1, -⟩ := FalconHNamesFacts.selCells_pairwise (program := program)
  unfold selVal
  rw [if_neg h1, if_pos rfl]

/-- **The completion-flag role reads the honest route's full flag.** -/
theorem selVal_full (i : ℕ) : selVal program FH FA y N.selectFull i =
    RealizedProgram.castElt (a := RealizedProgram.SelectShape.field program N.selShape)
      (if h : i < 205 then (hRoute program FH FA y ⟨512 + i, by omega⟩).full else 0) := by
  obtain ⟨-, h2, h3⟩ := FalconHNamesFacts.selCells_pairwise (program := program)
  unfold selVal
  rw [if_neg h2, if_neg h3, if_pos rfl]

end Values

/-- **A checked committed value of domain `H` reads its honest values in the selection's field.** -/
theorem evalE_selF {val x : program.Valuation interp} {c : ∀ k, (program.layout interp).Ch k}
    {π : (program.layout interp).Pads} {v : ℕ} (h : program.privCellB v = true)
    (hf : program.valueField v = 0) {z : (interp
        (RealizedProgram.SelectShape.field program N.selShape)).K} {i : ℕ}
    (hval : val v i = RealizedProgram.castElt
        (a := RealizedProgram.SelectShape.field program N.selShape) z)
    (hi : i < (program.value v).size) :
    program.evalE (program.reader (program.srcEnv interp x val c π))
      (RealizedProgram.SelectShape.field program N.selShape) (.leaf v) i = z := by
  rw [RealizedProgram.evalE_leaf, RealizedProgram.reader_srcEnv_of_privCellB x val c π h hi, hval]
  exact RealizedProgram.castElt_castElt_of_eq (hf.trans (selField (program := program)).symm).symm z

section Holds

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

/-- **The selected words read the samples' bits** at the source environment. -/
theorem selWord_honest (h : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v)
    (j : Fin 512) :
    selWord (program.srcEnv interp x val c π) j =
      fun b : Fin 16 =>
        Bits.constBit (K := (interp
            (RealizedProgram.SelectShape.field program N.selShape)).K) (y.samples j) b := by
  obtain ⟨h539, -, -, hb540, hf539, hf540, -, -, hs539, hs540, -, -, hi3, he3, hn539⟩ :=
    sel_checks (program := program)
  funext b
  have hq : ((j : ℕ) * 16 + b) / (8192 / 512) = j := by omega
  have hr : ((j : ℕ) * 16 + b) % (8192 / 512) = b := by omega
  simp only [selWord, RealizedProgram.SelectShape.word, RealizedProgram.wordAt]
  rw [RealizedProgram.evalE_leaf, RealizedProgram.reader_srcEnv_bits x val c π hb540 h539 (by
    rw [hs540, hi3, hq, he3 _ j.isLt, hs539]; exact j.isLt), hs540, hi3, hq, he3 _ j.isLt, hr,
    h N.selectRawWords (by simp [SelCells]), hn539]
  unfold selVal
  rw [if_pos rfl, dif_pos j.isLt, coord_castElt hf539]
  erw [HField.coord_pack]
  rw [castElt_ofBool (hf540.trans (selField (program := program)).symm)]
  have hb2 : (b : ℕ) % 16 = b := Nat.mod_eq_of_lt b.isLt
  simp only [hb2, Fin.eta]
  generalize hn : y.samples ⟨(j : ℕ), j.isLt⟩ = n
  have hn' : y.samples j = n := hn
  rw [hn']
  unfold RealizedProgram.FieldInterp.ofBool Bits.constBit
  split_ifs <;> simp_all

/-- **The route reads the honest route** at the source environment. -/
theorem selRoute_honest (h : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v) :
    selRoute (program.srcEnv interp x val c π) = hRoute program FH FA y := by
  obtain ⟨-, h541, h542, -, -, -, hf541, hf542, -, -, hs541, hs542, -⟩ :=
    sel_checks (program := program)
  have hne := FalconHNamesFacts.selCells_pairwise (program := program)
  funext i
  have e1 : program.evalE (program.reader (program.srcEnv interp x val c π))
      (RealizedProgram.SelectShape.field program N.selShape) (.leaf N.selectCount) i =
        (hRoute program FH FA y i).count_enc := by
    refine evalE_selF h541 hf541 ?_ (by rw [hs541]; exact i.isLt)
    rw [h N.selectCount (by simp [SelCells])]
    unfold selVal
    rw [if_neg hne.1, if_pos rfl]
    simp only [i.isLt, ↓reduceDIte]
  simp only [selRoute, RealizedProgram.SelectShape.route]
  rw [e1]
  by_cases hi : 512 ≤ (i : ℕ)
  · rw [if_pos hi]
    have e2 : program.evalE (program.reader (program.srcEnv interp x val c π))
        (RealizedProgram.SelectShape.field program N.selShape) (.leaf N.selectFull) (i - 512) =
          (hRoute program FH FA y i).full := by
      refine evalE_selF h542 hf542 ?_ (by rw [hs542]; omega)
      rw [h N.selectFull (by simp [SelCells])]
      unfold selVal
      rw [if_neg hne.2.1, if_neg hne.2.2, if_pos rfl]
      have hlt : (i : ℕ) - 512 < 205 := by omega
      have hfin : (⟨512 + ((i : ℕ) - 512), by omega⟩ : Fin 717) = i := Fin.ext (by simp only; omega)
      simp only [hlt, ↓reduceDIte, hfin]
    rw [e2]
  · rw [if_neg hi]
    have := SelectFirstCutoff.Model.honestRoute_full_zero 512
      (selF (program := program) (FH := FH) (FA := FA)) 61445 (hStream y) i (by omega)
    exact congrArg (fun f => (⟨(hRoute program FH FA y i).count_enc, f⟩ : CutoffRoute _)) this.symm

/-- **The honest selection's run passes at every `δ`**: at the source environment of honest values
(`hashVal` on the hash's inputs, `selVal` on the selection's), the stream is the candidate stream
(`natOfBits_selSample_hash`), the selected words its first accepted samples and the route the
honest route, so the gadget's run passes (`SelectFirstCutoff.complete`). -/
theorem run_honest (hL : L ≤ 32) (hy : y.Valid)
    (hh : ∀ v, IsHashValue (program := program) v → val v = hashVal (program := program) y v)
    (hsel : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v)
    (δ : (interp (RealizedProgram.SelectShape.field program N.selShape)).K) :
    SelectFirstCutoff.run (selF (program := program) (FH := FH) (FA := FA)) 61445
      (selSample (program.srcEnv interp x val c π)) (selWord (program.srcEnv interp x val c π))
      (selRoute (program.srcEnv interp x val c π)) δ = true := by
  set e := program.srcEnv interp x val c π
  have hs : HashSat e := hashSat_honest hL hh
  have hstream : (fun i => Bits.natOfBits (selSample e i)) = hStream y := by
    funext i
    have := natOfBits_selSample_hash hs i
    rw [(bytes_honest hL hy hh).1, (bytes_honest hL hy hh).2] at this
    exact this
  have hword : (fun j => Bits.natOfBits (selWord e j)) = y.samples := by
    funext j
    rw [selWord_honest hsel, Bits.natOfBits_constBit,
      Nat.mod_eq_of_lt (Emulated.samples_lt hy j)]
  have hout : firstAccepted (fun v => decide (v < 61445)) (fun i => Bits.natOfBits (selSample e i))
      512 = some fun j => Bits.natOfBits (selWord e j) := by
    rw [hstream, hword]
    exact hy.samples
  have hrun := SelectFirstCutoff.complete selF (bound := 61445) (by norm_num)
    (selectMatches.stream_allBool FalconHBase.refsOrdered selConsts e)
    (selectMatches.out_allBool e) hout δ
  rw [hstream] at hrun
  change SelectFirstCutoff.run (selF (program := program) (FH := FH) (FA := FA)) 61445 _ _
    (hRoute program FH FA y) _ = true at hrun
  rw [← selRoute_honest hsel] at hrun
  exact hrun

/-- **The honest selection holds**: at the source environment of honest values (`hashVal` on the
hash's inputs, `selVal` on the selection's), the predicates `h2p.select.start`, `.step`, `.done`
and `.route` hold at every `δ` (`run_honest`, `SelectMatches.holds_of_run`). -/
theorem select_holds (hL : L ≤ 32) (hy : y.Valid)
    (hh : ∀ v, IsHashValue (program := program) v → val v = hashVal (program := program) y v)
    (hsel : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v) :
    program.HoldsAt (program.srcEnv interp x val c π) (program.predicate N.selectStart).body ∧
      program.HoldsAt (program.srcEnv interp x val c π) (program.predicate N.selectStep).body ∧
      program.HoldsAt (program.srcEnv interp x val c π) (program.predicate N.selectDone).body ∧
      program.HoldsAt (program.srcEnv interp x val c π) (program.predicate N.selectRoute).body :=
  selectMatches.holds_of_run FalconHBase.refsOrdered selConsts (by norm_num) (by decide)
    (run_honest hL hy hh hsel _)

/-- **The honest selection's route holds at every challenge value**: where a predicate `p` is the
selection's route at the value `v` (`hm`: `SelectMatches` at `SelectShape.withDelta`, the route's
copy at a redraw), it holds at the source environment of honest values (`run_honest`). -/
theorem selectRouteAt_holds {p v : ℕ}
    (hm : program.SelectMatches 717 512 16 N.selectStart N.selectStep N.selectDone p
      (N.selShape.withDelta v)) (hL : L ≤ 32) (hy : y.Valid)
    (hh : ∀ v, IsHashValue (program := program) v → val v = hashVal (program := program) y v)
    (hsel : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v) :
    program.HoldsAt (program.srcEnv interp x val c π) (program.predicate p).body :=
  (hm.holds_of_run FalconHBase.refsOrdered (selConsts.withDelta v) (by norm_num) (by decide)
    (run_honest hL hy hh hsel _)).2.2.2

end Holds

end GordieHowe.Falcon512
