-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.LiftedReplay
public import GordieHowe.ProofSystem.Folding.V2WalletWireSigned

@[expose] public section

/-!
# Projecting both fields of one issued wallet

V2 sends one physical packet and ends with a joint check on the two branch
states. The check can read the original statement, packet and both final
states. Both executions start on the same indexed bytes. For a fixed rejected
tuple and tapes, one incorrect field site suffices to bound acceptance for
the product of the two independent field challenges.
-/

namespace GordieHowe.Folding.PairedWalletReplay

open VerifierReplay
open scoped Classical

variable {F K W X A H : Type} [Field F] [Field K] {B b n m : ℕ}

abbrev Public (W X : Type) := W × X × ByteArray

/-- Select a field section by strictly decoding the original signed proof.
Both projections receive the same packet header and phase messages in their
statement and their own physical field section as bytes. -/
def sectionView (index : ℕ) (pub : Public Unit ByteArray) :
    Option (Public Unit (ByteArray × V2WalletWireSystem.Packet 32)) := do
  let packet ← V2WalletWireSigned.readNativeSignedProof pub.2.2
  let bytes ← packet.domains[index]?
  return ((), (pub.2.1, packet), ⟨(bytes.map UInt8.ofFin).toArray⟩)

theorem sectionView_same_packet {pub : Public Unit ByteArray} {a h}
    (ha : sectionView 0 pub = some a) (hh : sectionView 1 pub = some h) :
    a.2.1 = h.2.1 ∧ V2WalletWireSigned.readNativeSignedProof pub.2.2 = some a.2.1.2 := by
  cases hp : V2WalletWireSigned.readNativeSignedProof pub.2.2 with
  | none => simp [sectionView, hp] at ha
  | some p =>
    obtain ⟨_, _, rfl⟩ := (show ∃ bytes, p.domains[0]? = some bytes ∧
        ((), (pub.2.1, p), ByteArray.mk ((bytes.map UInt8.ofFin).toArray)) = a by
      simpa [sectionView, hp, Option.bind_eq_some_iff] using ha)
    obtain ⟨_, _, rfl⟩ := (show ∃ bytes, p.domains[1]? = some bytes ∧
        ((), (pub.2.1, p), ByteArray.mk ((bytes.map UInt8.ofFin).toArray)) = h by
      simpa [sectionView, hp, Option.bind_eq_some_iff] using hh)
    exact ⟨rfl, rfl⟩

/-- Run a branch on its field section. An ill-formed packet stays rejected
through every resume, including the case of an empty call schedule. -/
def onPacket {W' X' : Type} (P : Program F W' X' A n)
    (view : Public W X → Option (Public W' X')) : Program F W X (Option A) n where
  start pub := (view pub).map P.start
  inputWidth := P.inputWidth
  outputWidth := P.outputWidth
  map := P.map
  args s st := (st.map (P.args s)).getD 0
  resume s st out := st.map (fun u => P.resume s u out)
  finish st := (st.map P.finish).getD false

theorem onPacket_run {W' X' : Type} (P : Program F W' X' A n)
    (view : Public W X → Option (Public W' X')) (pub : Public W X) (i : Fin (n+1)) :
    (onPacket P view).run pub i = (view pub).map (fun v => P.run v i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ s ih =>
    change (onPacket P view).resume s ((onPacket P view).run pub s.castSucc)
      ((onPacket P view).map s ((onPacket P view).args s ((onPacket P view).run pub s.castSucc))) = _
    rw [ih]
    cases hv : view pub <;> rfl

variable (P : Program F W X A n) (Q : Program K W X H m)
  (join : Public W X → A → H → Bool)
  (L : Layout B b) (hB : 0 < B) (w : Fin B → W) (x : Fin B → X)
  (bytes : IssuedWalletProof.ProofBytes B)

/-- The literal wallet makes its joint decision after both typed programs
have finished on the same ordered packet. -/
def accepts : Prop := ∀ j : Fin B,
  let pub := (w j, x j, bytes j)
  let a := P.run pub (Fin.last n)
  let h := Q.run pub (Fin.last m)
  P.finish a = true ∧ Q.finish h = true ∧ join pub a h = true

variable (atape : Fin B → P.Tape) (htape : Fin B → Q.Tape)

def joined : Prop := ∀ j : Fin B,
  let pub := (w j, x j, bytes j)
  join pub (P.replay pub (atape j) (Fin.last n))
    (Q.replay pub (htape j) (Fin.last m)) = true

local notation "TA" => IssuedWalletProof.TraceEncoding.trace (Program.decode P L hB w x bytes atape)
local notation "TH" => IssuedWalletProof.TraceEncoding.trace (Program.decode Q L hB w x bytes htape)

/-- For an active slot, literal map checks recover every prefix state. -/
theorem states_agree (h : VerifierTrace.literalValid TA) (j : Fin B) (i : Fin (n+1)) :
    P.replay (w j, x j, bytes j) (atape j) i = P.run (w j, x j, bytes j) i := by
  apply P.replay_eq_run
  intro s
  have hs := h.2 s (L.lane j)
  simp only [Program.decode, L.lookup] at hs
  exact hs

theorem extract (ha : VerifierTrace.literalValid TA) (hh : VerifierTrace.literalValid TH)
    (hj : joined P Q join w x bytes atape htape) : accepts P Q join w x bytes := by
  intro j
  have a := states_agree P L hB w x bytes atape ha j (Fin.last n)
  have h := states_agree Q L hB w x bytes htape hh j (Fin.last m)
  exact ⟨P.extract L hB w x bytes atape ha j, Q.extract L hB w x bytes htape hh j,
    (a ▸ h ▸ hj j)⟩

def projected (r : (Fin b → F) × (Fin b → K)) : Prop :=
  joined P Q join w x bytes atape htape ∧
    VerifierTrace.projectedValid TA (fun _ => r.1) ∧
    VerifierTrace.projectedValid TH (fun _ => r.2)

theorem complete (ha : accepts P Q join w x bytes) (r : (Fin b → F) × (Fin b → K)) :
    projected P Q join L hB w x bytes
      (fun j => P.honestTape (w j, x j, bytes j)) (fun j => Q.honestTape (w j, x j, bytes j)) r := by
  refine ⟨fun j => ?_, VerifierTrace.complete _ (P.honest_valid L hB w x bytes (fun j => (ha j).1)) _,
    VerifierTrace.complete _ (Q.honest_valid L hB w x bytes (fun j => (ha j).2.1)) _⟩
  simpa only [Program.replay_honest] using (ha j).2.2

private theorem invalid_count [Fintype F] {Y : Type} (C : VerifierTrace.Block F Y B b n)
    (h : ¬VerifierTrace.literalValid C) :
    (Finset.univ.filter fun r : Fin b → F => VerifierTrace.projectedValid C (fun _ => r)).card
      * Fintype.card F ≤ b * Fintype.card F ^ b := by
  rcases VerifierTrace.invalid_dichotomy C h with ⟨j,hj⟩ | ⟨s,l,hs⟩
  · have he : (Finset.univ.filter fun r : Fin b → F =>
        VerifierTrace.projectedValid C (fun _ => r)) = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
        VerifierTrace.local_rejects C j hj _ (Finset.mem_filter.mp hr).2
    simp [he]
  · exact VerifierTrace.false_accept_shared C s ⟨l, hs⟩

/-- For two independently uniform challenges, a rejected tuple with fixed
tapes passes with probability at most b divided by the smaller field size.
The joint seal is checked on those tapes before the points are opened. -/
theorem rejected_count [Fintype F] [Fintype K] (rej : ¬ accepts P Q join w x bytes) :
    (Finset.univ.filter (projected P Q join L hB w x bytes atape htape)).card *
        min (Fintype.card F) (Fintype.card K) ≤
      b * (Fintype.card F ^ b * Fintype.card K ^ b) := by
  let SA := Finset.univ.filter fun r : Fin b → F => VerifierTrace.projectedValid TA (fun _ => r)
  let SH := Finset.univ.filter fun r : Fin b → K => VerifierTrace.projectedValid TH (fun _ => r)
  let T := Finset.univ.filter (projected P Q join L hB w x bytes atape htape)
  change T.card * _ ≤ _
  by_cases hj : joined P Q join w x bytes atape htape
  · have hin : T ⊆ SA ×ˢ SH := by
      intro r hr
      obtain ⟨_, a, h⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hsize := Finset.card_le_card hin
    rw [Finset.card_product] at hsize
    have hau : SA.card ≤ Fintype.card F ^ b := by simpa using Finset.card_le_univ SA
    have hhu : SH.card ≤ Fintype.card K ^ b := by simpa using Finset.card_le_univ SH
    by_cases ha : VerifierTrace.literalValid TA
    · have hh : ¬VerifierTrace.literalValid TH := fun h =>
        rej (extract P Q join L hB w x bytes atape htape ha h hj)
      have lim := invalid_count TH hh
      calc
        _ ≤ (SA.card * SH.card) * Fintype.card K := Nat.mul_le_mul hsize (min_le_right _ _)
        _ = SA.card * (SH.card * Fintype.card K) := Nat.mul_assoc ..
        _ ≤ Fintype.card F ^ b * (b * Fintype.card K ^ b) := Nat.mul_le_mul hau lim
        _ = _ := by ac_rfl
    · have lim := invalid_count TA ha
      calc
        _ ≤ (SA.card * SH.card) * Fintype.card F := Nat.mul_le_mul hsize (min_le_left _ _)
        _ = (SA.card * Fintype.card F) * SH.card := by ac_rfl
        _ ≤ (b * Fintype.card F ^ b) * Fintype.card K ^ b := Nat.mul_le_mul lim hhu
        _ = _ := Nat.mul_assoc ..
  · have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hr =>
      hj (Finset.mem_filter.mp hr).2.1
    simp [he]

/-- A failed parse or an outer output outside the wallet's field image
propagates to the joint decision. -/
def joinSome (f : Public W X → A → H → Bool) (pub : Public W X)
    (a : Option A) (h : Option H) : Bool :=
  (do return f pub (← a) (← h)).getD false

variable {F' K' : Type} [Field F'] [Field K'] (aLift : F →+* F') (hLift : K →+* K')

theorem lifted_accepts_iff :
    accepts (LiftedReplay.program aLift P) (LiftedReplay.program hLift Q)
      (joinSome join) w x bytes ↔ accepts P Q join w x bytes := by
  simp only [accepts, LiftedReplay.run_eq]
  rfl

/-- Literal soundness is for the inner wallet fields. The counting bound
uses the two outer fields, including for a rejection seen only at the join. -/
theorem rejected_lifted_count [Fintype F'] [Fintype K']
    (a : Fin B → (LiftedReplay.program aLift P).Tape)
    (h : Fin B → (LiftedReplay.program hLift Q).Tape) (rej : ¬ accepts P Q join w x bytes) :
    (Finset.univ.filter (projected (LiftedReplay.program aLift P) (LiftedReplay.program hLift Q)
      (joinSome join) L hB w x bytes a h)).card * min (Fintype.card F') (Fintype.card K') ≤
        b * (Fintype.card F' ^ b * Fintype.card K' ^ b) := by
  apply rejected_count
  exact fun hp => rej ((lifted_accepts_iff P Q join w x bytes aLift hLift).mp hp)

end GordieHowe.Folding.PairedWalletReplay
