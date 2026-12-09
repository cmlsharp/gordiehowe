-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationHonestField
public import GordieHowe.ProofSystem.Folding.AggregationKnowledge

@[expose] public section

/-!
# Honest prover of the two-field aggregation protocol

Both roots are fixed independently of all challenges. The full transcripts
of the two field branches are generated online, with a single honest
response to the first reconciliation challenge.
-/

namespace GordieHowe.Folding.AggregationHonest

open IOP ProtocolSpec GKR SwitchChain SwitchLink WalletPairGame AggregationProtocol
  WalletBitEquality AggregationFieldEvents GKRClaims AggregationFieldProtocol
open scoped Classical

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))

structure Witness where
  odd : Message GoldilocksExt4 A.code.k 16
  binary : Message GF2_256 H.code.k 16
  oddPads : PadTranslation.FreePads (fieldSource A (Odd P)).circuit
  binaryPads : PadTranslation.FreePads (fieldSource H (Binary P)).circuit

variable (w : Witness P)

def Valid : Prop :=
  (Odd P).Literal (assignment w.odd) ∧ (Binary P).Literal (assignment w.binary) ∧
  WalletBitClaims.bits P.aLoc w.odd = WalletBitClaims.bits P.hLoc w.binary ∧
  assignment w.odd ∘ L.pad = L.presentation.source.padValues w.oddPads ∧
  assignment w.binary ∘ R.pad = R.presentation.source.padValues w.binaryPads

noncomputable def tables : Roots A H := (AggregationHonestField.encoded A w.odd,AggregationHonestField.encoded H w.binary)
noncomputable def answer (c : Coins b) := WalletBitEquality.honest c.1 (WalletBitClaims.bits P.aLoc w.odd)

noncomputable def headFamily : CausalTranscript (header A H b m) :=
  (CausalTranscript.msgT (tables P w)).append fun _ =>
    (CausalTranscript.chT (Coins b)).append fun v => CausalTranscript.msgT (answer P w (oneValue v))

abbrev Head := (header A H b m).Transcript (Fin.last _)
def coinsAt (v : Head (A := A) (H := H) (b := b) (m := m)) : Coins b := oneValue v.right.left
def countsAt (v : Head (A := A) (H := H) (b := b) (m := m)) : Counts m := oneValue v.right.right

theorem head_root (c) : oneValue ((headFamily P w).transcript c).left = tables P w :=
  congrArg oneValue (CausalTranscript.append_left _ _ c)

theorem head_answer (c) : countsAt ((headFamily P w).transcript c) = answer P w (coinsAt ((headFamily P w).transcript c)) := by
  simp only [countsAt,coinsAt,headFamily,CausalTranscript.append_right,CausalTranscript.append_left]
  rfl

noncomputable def aClaims (c : Coins b) (v : Counts m) := ProjectedRootClaims.combined (Odd P)
  c.2.1 (WalletBitClaims.odd c.1 v P.aLoc)
noncomputable def hClaims (c : Coins b) (v : Counts m) := ProjectedRootClaims.combined (Binary P)
  c.2.2 (WalletBitClaims.binary c.1 v P.hLoc)

theorem open_answers (valid : Valid P L R w) (c : Coins b) :
    (∀ j, (aClaims P c (answer P w c) j).Holds w.odd) ∧
    (∀ j, (hClaims P c (answer P w c) j).Holds w.binary) := by
  obtain ⟨ha,hh,eqbits,_,_⟩ := valid
  have checks : Checks c.1 (WalletBitClaims.bits P.aLoc w.odd) (WalletBitClaims.bits P.hLoc w.binary) (answer P w c) := by
    rw [← eqbits]
    exact WalletBitEquality.complete _ _
  obtain ⟨oa,oh⟩ := (WalletBitClaims.opened_iff P.aLoc P.hLoc w.odd w.binary
    ((QuadraticSystem.holds_and _ _ _).mp ha.1).2 ((QuadraticSystem.holds_and _ _ _).mp hh.1).2 c.1 _).mpr checks
  refine ⟨((ProjectedRootClaims.checked_iff (Odd P) c.2.1 _ w.odd).mpr
    ⟨(Odd P).complete _ ha _,oa⟩).2, ((ProjectedRootClaims.checked_iff (Binary P) c.2.2 _ w.binary).mpr
    ⟨(Binary P).complete _ hh _,?_⟩).2⟩
  intro j
  simpa only [Subsingleton.elim j (0 : Fin 1)] using oh

variable (af : AggregationHonestField.FlatFamily GoldilocksExt4)
  (hf : AggregationHonestField.FlatFamily GF2_256)

noncomputable def aFamily (v : Head (A := A) (H := H) (b := b) (m := m)) : CausalTranscript (oddSpec P L) :=
  AggregationHonestField.branch af A L.presentation.source L.nodes L.presentation.inputs L.pad w.odd w.oddPads (aClaims P (coinsAt v) (countsAt v)) L.shapes

noncomputable def hFamily (v : Head (A := A) (H := H) (b := b) (m := m)) : CausalTranscript (binarySpec P R) :=
  AggregationHonestField.branch hf H R.presentation.source R.nodes R.presentation.inputs R.pad w.binary w.binaryPads (hClaims P (coinsAt v) (countsAt v)) R.shapes

noncomputable def family : CausalTranscript (AggregationProtocol.spec P L R) :=
  (headFamily P w).append fun v => (aFamily P L w af v).append fun _ => hFamily P R w hf v

theorem accepts (valid : Valid P L R w) (c : (AggregationProtocol.spec P L R).Challenges) :
    AggregationProtocol.check P L R ((family P L R w af hf).transcript c) = true := by
  let v := (headFamily P w).transcript c.left
  let tr := (family P L R w af hf).transcript c
  have eh : tr.left = v := CausalTranscript.append_left _ _ _
  have eb : tr.right = ((aFamily P L w af v).append (fun _ => hFamily P R w hf v)).transcript c.right :=
    CausalTranscript.append_right _ _ _
  have ea : tr.right.left = (aFamily P L w af v).transcript c.right.left := by rw [eb,CausalTranscript.append_left]
  have ew : tr.right.right = (hFamily P R w hf v).transcript c.right.right := by rw [eb,CausalTranscript.append_right]
  have er : roots P L R tr = tables P w := by unfold roots; rw [eh]; exact head_root P w _
  have ed : draw P L R tr = coinsAt v := by unfold draw; rw [eh]; rfl
  have en : counts P L R tr = countsAt v := by unfold counts; rw [eh]; rfl
  have ans : countsAt v = answer P w (coinsAt v) := head_answer P w _
  have opened := open_answers P L R w valid (coinsAt v)
  rw [← ans] at opened
  change AggregationProtocol.check P L R tr = true
  unfold AggregationProtocol.check AggregationProtocol.check.checkFieldA AggregationProtocol.check.checkFieldH
  rw [Bool.and_eq_true,er,ed,en,ea,ew]
  exact ⟨AggregationHonestField.accepts af A L.presentation.source L.nodes L.presentation.inputs L.pad w.odd w.oddPads _ L.shapes L.positive
      valid.2.2.2.1 ((AggregationKnowledge.source_satisfied (Odd P) L w.odd).mpr valid.1.1) opened.1 _,
    AggregationHonestField.accepts hf H R.presentation.source R.nodes R.presentation.inputs R.pad w.binary w.binaryPads _ R.shapes R.positive
      valid.2.2.2.2 ((AggregationKnowledge.source_satisfied (Binary P) R w.binary).mpr valid.2.1.1) opened.2 _⟩

end GordieHowe.Folding.AggregationHonest
