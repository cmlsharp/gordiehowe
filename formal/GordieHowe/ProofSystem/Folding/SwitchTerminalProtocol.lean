-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminal

@[expose] public section

/-!
# Fixed-shape twelve-round terminal switch

The parent message is an N-leaf table. Batch coefficients are drawn next,
followed by four alternating sumcheck messages and scalar challenges. The
small child disclosure is round 10; the exact-size parent query is round 11.
The child shape is a parameter of the protocol, so disclosure is a fixed type
and needs no final child root or existential format.
-/

namespace GordieHowe.Folding.SwitchTerminalProtocol

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchLink
open GordieHowe.Folding.SwitchTerminal

variable {K : Type} [Field K] (state : State K) (shape : Shape K state.O.code.k)

abbrev ParentColumns := Fin state.O.n → Fin 16 → K

/-- Fixed-shape terminal schedule, with a query of exactly `min 178 N`
distinct columns. -/
def spec : ProtocolSpec 12 where
  dir i := match i.val with
    | 1 | 3 | 5 | 7 | 9 | 11 => .V_to_P
    | _ => .P_to_V
  «Type» i := match i.val with
    | 0 => ParentColumns state
    | 1 => Fin state.num → K
    | 2 | 4 | 6 | 8 => K × K
    | 3 | 5 | 7 | 9 => K
    | 10 => Message K shape.code.k 16
    | 11 => AdaptiveSwitchProtocol.Query state.O.n
    | _ => PUnit

/-- Finite message and challenge types at every literal round. This is
recursion on the round index itself, before restricting to challenge rounds. -/
@[instance_reducible] def typeFintype [Fintype K] :
    (i : Fin 12) → Fintype ((spec state shape).Type i) := by
  intro i
  refine Fin.cases (show Fintype (ParentColumns state) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (Fin state.num → K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (Message K shape.code.k 16) from inferInstance) (fun i => ?_) i
  exact Fin.cases (show Fintype (AdaptiveSwitchProtocol.Query state.O.n) from inferInstance) (fun i => i.elim0) i

instance [Fintype K] (i : (spec state shape).ChallengeIdx) :
    Fintype ((spec state shape).Challenge i) := typeFintype state shape i.1

/-- There is a distinct-column subset of the deployed size, including
when the domain has fewer than 178 columns. -/
noncomputable instance queryNonempty (n : ℕ) :
    Nonempty (AdaptiveSwitchProtocol.Query n) := by
  classical
  have hbound : min 178 n ≤ (Finset.univ : Finset (Fin n)).card := by simp
  obtain ⟨Q, _, hcard⟩ := Finset.exists_subset_card_eq hbound
  exact ⟨⟨Q, hcard⟩⟩

/-- Every literal terminal round has an inhabited message or challenge type. -/
theorem typeNonempty : (i : Fin 12) → Nonempty ((spec state shape).Type i) := by
  intro i
  refine Fin.cases (show Nonempty (ParentColumns state) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (Fin state.num → K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (Message K shape.code.k 16) from inferInstance) (fun i => ?_) i
  exact Fin.cases (queryNonempty state.O.n) (fun i => i.elim0) i

instance (i : (spec state shape).ChallengeIdx) :
    Nonempty ((spec state shape).Challenge i) := typeNonempty state shape i.1

noncomputable instance (i : (spec state shape).ChallengeIdx) :
    DecidableEq ((spec state shape).Challenge i) := Classical.decEq _

/-- A causal terminal strategy fills every prover round. The child message
appears before the verifier's sampled parent columns. -/
def transcript (T : Strategy state) (hshape : T.shape = shape)
    (weights : Fin state.num → K) (point : Fin 4 → K)
    (Q : AdaptiveSwitchProtocol.Query state.O.n) :
    (spec state shape).Transcript (Fin.last 12) := by
  intro i
  change (spec state shape).Type i
  refine Fin.cases (fun j row => state.O.table row j) (fun i => ?_) i
  refine Fin.cases weights (fun i => ?_) i
  refine Fin.cases (T.roundMsg weights 0 (AdaptiveSwitch.earlier point 0)) (fun i => ?_) i
  refine Fin.cases (point 0) (fun i => ?_) i
  refine Fin.cases (T.roundMsg weights 1 (AdaptiveSwitch.earlier point 1)) (fun i => ?_) i
  refine Fin.cases (point 1) (fun i => ?_) i
  refine Fin.cases (T.roundMsg weights 2 (AdaptiveSwitch.earlier point 2)) (fun i => ?_) i
  refine Fin.cases (point 2) (fun i => ?_) i
  refine Fin.cases (T.roundMsg weights 3 (AdaptiveSwitch.earlier point 3)) (fun i => ?_) i
  refine Fin.cases (point 3) (fun i => ?_) i
  refine Fin.cases (hshape ▸ T.disclose weights point) (fun i => ?_) i
  exact Fin.cases Q (fun i => i.elim0) i

/-- Read a fixed round without the transcript's `Fin.castLE` wrapper. -/
def read (tr : (spec state shape).Transcript (Fin.last 12)) (i : Fin 12) :
    (spec state shape).Type i := tr i

/-- The four scalar verifier challenges in transcript order. -/
def pointOf (tr : (spec state shape).Transcript (Fin.last 12)) : Fin 4 → K :=
  Fin.cases (read state shape tr 3) (fun i => Fin.cases (read state shape tr 5)
    (fun i => Fin.cases (read state shape tr 7)
      (fun i => Fin.cases (read state shape tr 9) (fun i => i.elim0) i) i) i)

/-- The four sumcheck messages sent before their corresponding scalars. -/
def roundMsgOf (tr : (spec state shape).Transcript (Fin.last 12)) : Fin 4 → K × K :=
  Fin.cases (read state shape tr 2) (fun i => Fin.cases (read state shape tr 4)
    (fun i => Fin.cases (read state shape tr 6)
      (fun i => Fin.cases (read state shape tr 8) (fun i => i.elim0) i) i) i)

/-- The sampled parent-column subset of the final verifier round. -/
def queryOf (tr : (spec state shape).Transcript (Fin.last 12)) :
    AdaptiveSwitchProtocol.Query state.O.n := read state shape tr 11

/-- Every final query contains exactly the deployed number of columns. -/
theorem query_card (tr : (spec state shape).Transcript (Fin.last 12)) :
    (queryOf state shape tr).val.card = min 178 state.O.n :=
  (queryOf state shape tr).property

end GordieHowe.Folding.SwitchTerminalProtocol
