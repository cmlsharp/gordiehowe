-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.WalletBlockReader
public import GordieHowe.ProofSystem.Folding.WalletPairGame
public import GordieHowe.ProofSystem.Folding.ReplayLocalTable
public import GordieHowe.ProofSystem.Folding.VerifierReplay

@[expose] public section

/-!
# Projected arithmetic circuits for deterministic packet-verifier programs

The three types of observable cells contain the framed raw bits, arguments
to public linear calls and their candidate return values. The local verifier
runs its ordinary parser and resumes on the committed return values. It
checks every call argument and final decision on that execution. Each
linear call then becomes an actual projected site of the aggregate circuit.
-/

namespace GordieHowe.Folding.PacketReplayCircuit

open VerifierReplay IssuedWalletProof ProjectedQuadratics GKRClaims WalletBitEquality
open scoped Classical

variable {K W Statement S : Type} [Field K] {B b m n k : ℕ}

def ofPackets (ps : List WalletBlockBytes.Packet) : ProofBytes ps.length :=
  fun j => ByteArray.mk ((ps[j].val.map UInt8.ofFin).toArray)

def packets (B : ℕ) (v : Bits m) : Option (ProofBytes B) := do
  let ps ← WalletBlockReader.extract B v
  if h : ps.length = B then return fun j => ofPackets ps (j.cast h.symm) else none

theorem packets_honest (ps : List WalletBlockBytes.Packet) (cap : (WalletBlockBytes.stream ps).length ≤ m*32) :
    packets ps.length (WalletBlockBytes.bitTape (WalletBlockBytes.padded m ps cap)) = some (ofPackets ps) := by
  simp [packets, WalletBlockReader.extract_honest]

variable (P : Program K W Statement S n)

abbrev Observed (b m : ℕ) := Cell m ⊕
  ((s : Fin n) × Projection.Lane b × Fin (P.inputWidth s)) ⊕
  ((s : Fin n) × Projection.Lane b × Fin (P.outputWidth s))

def valueBits [DecidableEq K] (a : Observed P b m → K) : Bits m :=
  fun j i => decide (a (.inl (j,i)) = 1)

def args (a : Observed P b m → K) (s : Fin n) (l : Projection.Lane b) (i : Fin (P.inputWidth s)) :=
  a (.inr (.inl ⟨s,l,i⟩))

def result (a : Observed P b m → K) (s : Fin n) (l : Projection.Lane b) (i : Fin (P.outputWidth s)) :=
  a (.inr (.inr ⟨s,l,i⟩))

variable (lanes : VerifierReplay.Layout B b) (w : Fin B → W) (x : Fin B → Statement)
  (allow : ProofBytes B → Prop)

def tape (a : Observed P b m → K) (j : Fin B) : P.Tape :=
  fun s => result P a s (lanes.lane j)

def Local [DecidableEq K] (a : Observed P b m → K) : Prop :=
  ∃ ps, packets B (valueBits P a) = some ps ∧ allow ps ∧
    (∀ j, P.finish (P.replay (w j,x j,ps j) (tape P lanes a j) (Fin.last n)) = true) ∧
    ∀ s lane, match lanes.slot lane with
      | none => args P a s lane = 0 ∧ result P a s lane = 0
      | some j => args P a s lane = P.args s (P.replay (w j,x j,ps j) (tape P lanes a j) s.castSucc)

variable [DecidableEq K]

/-- Operations are addressed directly on the root. Nonlinear local checks
can be compiled gate-by-gate while retaining exactly these linear call sites. -/
def batch (loc : Observed P b m → Coordinate k) (rows : QuadraticSystem K (Coordinate k)) :
    Batch K (Coordinate k) b where
  localEquations := rows
  sites := n
  site s := {
    inputs := P.inputWidth s
    outputs := P.outputWidth s
    op := P.map s
    input := fun l i => AffineForm.var (loc (.inr (.inl ⟨s,l,i⟩)))
    output := fun l i => AffineForm.var (loc (.inr (.inr ⟨s,l,i⟩))) }

theorem literal_extract (loc : Observed P b m → Coordinate k) (rows : QuadraticSystem K (Coordinate k))
    (a : Coordinate k → K) (hlocal : rows.Holds a → Local P lanes w x allow (a ∘ loc))
    (hl : (batch P loc rows).Literal a) :
    ∃ ps, packets B (valueBits P (a ∘ loc)) = some ps ∧ allow ps ∧
      ∀ j, P.finish (P.run (w j,x j,ps j) (Fin.last n)) = true := by
  obtain ⟨ps,hps,hy,hend,hargs⟩ := hlocal hl.1
  refine ⟨ps,hps,hy,fun j => ?_⟩
  have hmaps (s : Fin n) : tape P lanes (a ∘ loc) j s =
      P.map s (P.args s (P.replay (w j,x j,ps j) (tape P lanes (a ∘ loc) j) s.castSucc)) := by
    have ht := hargs s (lanes.lane j)
    rw [lanes.lookup j] at ht
    let site := (batch P loc rows).site s
    have hi : values site.input a (lanes.lane j) = args P (a ∘ loc) s (lanes.lane j) := by
      funext i
      exact AffineForm.eval_var _ _
    have ho : values site.output a (lanes.lane j) = tape P lanes (a ∘ loc) j s := by
      funext i
      exact AffineForm.eval_var _ _
    rw [← ht, ← hi, ← ho]
    exact hl.2 s (lanes.lane j)
  simpa only [P.replay_eq_run _ _ hmaps] using hend j

/-- Honest trace cells contain precisely the original packet and the
arguments and outputs of the literal native verifier at each active lane. -/
def honest (ps : ProofBytes B) (raw : Bits m) : Observed P b m → K
  | .inl z => if raw z.1 z.2 then 1 else 0
  | .inr (.inl ⟨s,l,i⟩) => match lanes.slot l with
    | none => 0
    | some j => P.args s (P.run (w j,x j,ps j) s.castSucc) i
  | .inr (.inr ⟨s,l,i⟩) => match lanes.slot l with
    | none => 0
    | some j => P.honestTape (w j,x j,ps j) s i

theorem honest_bits (ps : ProofBytes B) (raw : Bits m) :
    valueBits P (honest P lanes w x ps raw) = raw := by
  funext j i
  cases h : raw j i <;> simp [valueBits,honest,h]

theorem honest_tape (ps : ProofBytes B) (raw : Bits m) (j : Fin B) :
    tape P lanes (honest P lanes w x ps raw) j = P.honestTape (w j,x j,ps j) := by
  funext s i
  simp only [tape,result,honest,lanes.lookup]

theorem honest_local (ps : ProofBytes B) (raw : Bits m) (hp : packets B raw = some ps)
    (permit : allow ps) (accepted : ∀ j, P.finish (P.run (w j,x j,ps j) (Fin.last n)) = true) :
    Local P lanes w x allow (honest P lanes w x ps raw) := by
  refine ⟨ps, (congrArg (packets B) (honest_bits P lanes w x ps raw)).trans hp,permit,?_,?_⟩
  · intro j
    rw [honest_tape,P.replay_honest]
    exact accepted j
  · intro s l
    cases h : lanes.slot l with
    | none =>
      change args P _ s l = 0 ∧ result P _ s l = 0
      constructor <;> funext i <;> simp [h,args,result,honest]
    | some j =>
      change args P _ s l = P.args s (P.replay _ _ _)
      rw [honest_tape,P.replay_honest]
      funext i
      simp [args,honest,h]

theorem honest_lane (ps : ProofBytes B) (raw : Bits m) (s : Fin n) (l : Projection.Lane b) :
    result P (honest P lanes w x ps raw) s l = P.map s (args P (honest P lanes w x ps raw) s l) := by
  cases h : lanes.slot l with
  | none =>
    have hi : args P (honest P lanes w x ps raw) s l = 0 := by funext i; simp [args,honest,h]
    rw [hi,map_zero]
    funext i
    simp [result,honest,h]
  | some j =>
    have hi : args P (honest P lanes w x ps raw) s l = P.args s (P.run (w j,x j,ps j) s.castSucc) := by
      funext i
      simp [args,honest,h]
    rw [hi]
    funext i
    simp [result,honest,h,Program.honestTape]

/-- Source-level reference for finite local relations. Small operations
can enumerate allowed rows directly. At wallet scale the practical compiler
supplies multiple local gate systems with the same semantic obligation. -/
noncomputable def reference {t : ℕ} (loc : Observed P b m → Coordinate k)
    (entries : Fin t → {v : Observed P b m → K // Local P lanes w x allow v})
    (sel : Fin t → Coordinate k) : QuadraticSystem K (Coordinate k) :=
  ReplayLocalTable.system (fun i => (entries i).val) loc sel

theorem reference_extract {t : ℕ} (loc : Observed P b m → Coordinate k)
    (entries : Fin t → {v : Observed P b m → K // Local P lanes w x allow v})
    (sel : Fin t → Coordinate k) (a : Coordinate k → K)
    (hl : (batch P loc (reference P lanes w x allow loc entries sel)).Literal a) :
    ∃ ps, packets B (valueBits P (a ∘ loc)) = some ps ∧ allow ps ∧
      ∀ j, P.finish (P.run (w j,x j,ps j) (Fin.last n)) = true := by
  refine literal_extract P lanes w x allow loc _ a ?_ hl
  intro hc
  obtain ⟨i,hi⟩ := ReplayLocalTable.sound (fun j => (entries j).val) loc sel a hc
  rw [show a ∘ loc = (entries i).val from funext hi]
  exact (entries i).property

end GordieHowe.Folding.PacketReplayCircuit
