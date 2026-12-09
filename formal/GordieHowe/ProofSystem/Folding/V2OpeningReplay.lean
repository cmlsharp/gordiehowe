-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2AuthenticatedOpening
public import GordieHowe.ProofSystem.Folding.V2WalletWireOuter

@[expose] public section

/-!
# The V2 evaluation-opening verifier as two projected map calls

The previous main-transcript batching and per-domain reductions supply the
batch coefficients, public target, wiring accumulator and transcript at
gamma. Given that boundary, the program parses the original domain section,
samples its actual query indices, checks the sumcheck endpoint, reconstructs
both omitted rows and checks the compressed Merkle path. Its two replay-tape
entries are exactly the full E and low H extensions. No claimed per-leaf
values or verification flags are supplied to this verifier.
-/

namespace GordieHowe.Folding.V2OpeningReplay

open GordieHowe.QROM GordieHowe.SPBCS V2ResponseReplay
open V2OpeningEquations V2WalletWireOuter V2EvaluationTranscript
open V2WalletWire (Layout Parsed SubfieldReader)

variable {K X : Type} [Field K] [DecidableEq K] {fb sb g l κ n kS cap extra : ℕ}

/-- Values produced by the earlier system verifier, which runs on the same
domain bytes. A is the action of that verifier's public coefficient rows
on the just-sampled vector alpha. -/
structure Boundary (K : Type) (g l s κ kS : ℕ) where
  transcript : V2ResponseSampler.Prefix kS
  cursor : Option ℕ
  batch : Batch K g s
  target : Fin l → K
  accumulate : (Fin l → K) → Fin g → Fin κ → K

structure Input (K : Type) (L : Layout) (g l κ n kS : ℕ) where
  domain : ByteArray
  packet : Parsed K L
  prior : Boundary K g l L.polyS κ kS
  challenges : Challenges K g l L.nk kS
  ix : Fin L.nreq ↪ Fin (n-L.block)

/-- All shapes and section boundaries come from the domain profile.
Failure at any prefix stops the verifier before either extension is used. -/
noncomputable def load (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (S : OuterShape) (L : Layout) (rd : CReader K)
    (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes (extra+4*(g+l)*fb))
    (prior : X → ByteArray → Option (Boundary K g l L.polyS κ kS))
    (restricted : Bool) (hq : L.nreq ≤ n-L.block) (x : X) (domain : ByteArray) :
    Option (Input K (componentLayout fb S L) g l κ n kS) := do
  if S.rootBytes != L.digestBytes || L.quad0 != 0 || L.quad2 != 0 || L.sentRows != g+1 then none else
    let (_, p) ← parseOuter FB SB S L false domain
    if !p.remainder.isEmpty then none else
      let beforeGamma ← prior x domain
      let ch ← throughRoundsAt FB rd g l ro restricted beforeGamma.transcript beforeGamma.cursor p.responses
      let ix ← V2ResponseSampler.draw FB (trim ro) ch.beforeE (eResponse p.responses) hq
      return ⟨domain, p, beforeGamma, ch, ix⟩

/-- Native verifier state around the two consecutive interpolations. -/
structure State (K : Type) (L : Layout) (g l κ n kS : ℕ) where
  inputs : Option (Input K L g l κ n kS)
  eExt : Fin n → K
  hExt : Fin n → K

def finish (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb) {L : Layout}
    (G : Grid K L.block L.polyS n) (t : ℕ) (ht : t+κ ≤ L.block) (subRows offset : ℕ)
    (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes extra)
    (st : State K L g l κ n kS) : Bool :=
  match st.inputs with
  | none => false
  | some I =>
    let alpha := fun j => I.challenges.gammaAlpha (Fin.natAdd g j)
    @decide (sumcheckAccepts t ht I.packet.responses I.challenges I.prior.target)
      (by unfold sumcheckAccepts; infer_instance) &&
      V2AuthenticatedOpening.check FB SB I.packet G I.challenges I.prior.batch
        (I.prior.accumulate alpha) subRows I.ix st.eExt st.hExt ro offset I.domain

noncomputable def program (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (S : OuterShape) (L : Layout) (G : Grid K L.block L.polyS n) (rd : CReader K)
    (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes (extra+4*(g+l)*fb))
    (prior : X → ByteArray → Option (Boundary K g l L.polyS κ kS))
    (restricted : Bool) (t : ℕ) (ht : t+κ ≤ L.block) (subRows : ℕ) (hq : L.nreq ≤ n-L.block) :
    VerifierReplay.Program K Unit X (State K (componentLayout fb S L) g l κ n kS) 2 where
  start pub := ⟨load FB SB S L rd ro prior restricted hq pub.2.1 pub.2.2, 0, 0⟩
  inputWidth := fun _ => L.block
  outputWidth := fun _ => n
  map := fun _ => extension (fun i => G.y (G.base i)) G.y
  args s st := if s = 0 then (st.inputs.map (fun I => eResponse I.packet.responses)).getD 0
               else (st.inputs.map (fun I => hResponse I.packet.responses)).getD 0
  resume s st v := if s = 0 then {st with eExt := v} else {st with hExt := v}
  finish := finish FB SB G t ht subRows (rootOffset fb S) (trim ro)

/-- A passing final state has byte-derived input, an accepted sumcheck
endpoint and an authenticated reconstructed column for every position. -/
theorem finish_sound (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb) {L : Layout}
    (G : Grid K L.block L.polyS n) (t : ℕ) (ht : t+κ ≤ L.block) (subRows offset : ℕ)
    (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes extra)
    (st : State K L g l κ n kS) (h : finish FB SB G t ht subRows offset ro st = true) :
    ∃ I, st.inputs = some I ∧ sumcheckAccepts t ht I.packet.responses I.challenges I.prior.target ∧
      V2AuthenticatedOpening.authenticated FB I.packet G I.challenges I.prior.batch
        (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd g j)))
        I.ix st.eExt st.hExt ro offset I.domain := by
  cases hi : st.inputs with
  | none => simp [finish, hi] at h
  | some I =>
    simp only [finish, hi, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨I, rfl, h.1, V2AuthenticatedOpening.authenticated_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2⟩

section Literal

variable (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
  (S : OuterShape) (L : Layout) (G : Grid K L.block L.polyS n) (rd : CReader K)
  (ro : Query L.digestBytes L.saltBytes kS cap → Out L.digestBytes (extra+4*(g+l)*fb))
  (prior : X → ByteArray → Option (Boundary K g l L.polyS κ kS))
  (restricted : Bool) (t : ℕ) (ht : t+κ ≤ L.block) (subRows : ℕ) (hq : L.nreq ≤ n-L.block)

/-- Literal execution of the opening section from the original domain bytes.
Both response rows are extended directly before the endpoint/path verifier
runs. This order also specifies rejection when loading the section fails. -/
noncomputable def literal (x : X) (bytes : ByteArray) : Bool :=
  match load FB SB S L rd ro prior restricted hq x bytes with
  | none => false
  | some I =>
    let ext := extension (fun i => G.y (G.base i)) G.y
    finish (L := componentLayout fb S L) FB SB G t ht subRows (rootOffset fb S) (trim ro)
      ⟨some I, ext (eResponse I.packet.responses), ext (hResponse I.packet.responses)⟩

local notation "P" => program FB SB S L G rd ro prior restricted t ht subRows hq
local notation "V" => literal FB SB S L G rd ro prior restricted t ht subRows hq

/-- Inserting the two projected-map call sites preserves literal acceptance
for every ordered section, including malformed packets. -/
theorem run_eq_literal (x : X) (bytes : ByteArray) :
    (P).finish ((P).run ((), x, bytes) (Fin.last 2)) = V x bytes := by
  let inp := load FB SB S L rd ro prior restricted hq x bytes
  let ext := extension (fun i => G.y (G.base i)) G.y
  change finish (L := componentLayout fb S L) FB SB G t ht subRows (rootOffset fb S) (trim ro)
    ⟨inp, ext ((inp.map fun I => eResponse I.packet.responses).getD 0),
      ext ((inp.map fun I => hResponse I.packet.responses).getD 0)⟩ = _
  unfold literal
  dsimp only [inp]
  generalize load FB SB S L rd ro prior restricted hq x bytes = parsed
  cases parsed <;> rfl

open scoped Classical in
/-- For any batch with a rejecting literal opening, a fixed set of two-row
replays can pass at most a b/|K| fraction of shared b-coordinate lane points.
The bound does not charge one independent challenge per response row. -/
theorem rejected_openings_count [Fintype K] {B b : ℕ} (lanes : VerifierReplay.Layout B b)
    (hB : 0 < B) (x : Fin B → X) (bytes : IssuedWalletProof.ProofBytes B)
    (tapes : Fin B → (P).Tape) (reject : ∃ j, V (x j) (bytes j) = false) :
    (Finset.univ.filter fun r : Fin b → K => VerifierTrace.projectedValid
      ((P).decode lanes hB (fun _ => ()) x bytes tapes).trace (fun _ => r)).card *
        Fintype.card K ≤ b * Fintype.card K ^ b := by
  apply (P).rejected_shared_count lanes hB (fun _ => ()) x bytes tapes
  obtain ⟨j, hj⟩ := reject
  intro hall
  have h := hall j
  change (P).finish ((P).run ((), x j, bytes j) (Fin.last 2)) = true at h
  rw [run_eq_literal, hj] at h
  contradiction

end Literal

end GordieHowe.Folding.V2OpeningReplay
