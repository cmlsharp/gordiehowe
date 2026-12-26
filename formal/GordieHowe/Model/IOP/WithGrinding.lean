-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.Grind
public import GordieHowe.Model.IOP.RBR
public import GordieHowe.Model.IOP.HVZK
public import GordieHowe.Foundations.Probability.Probability
public import GordieHowe.Foundations.Probability.UniformProduct

/-!
# A protocol with grinding

Grinding is a proof-of-work step before a challenge (ethSTARK Documentation v1.2, ePrint
2021/582, §6.3 and Theorem 6; ArkLib PR #1807, `ArkLib/Interactive/ProtocolSpec/Grind.lean`).
The prover sends a nonce, the verifier's challenge carries a proof-of-work word next to it, and
the verifier rejects unless the word passes a test (a `GrindingCheck`).

`P.withGrinding r` is the protocol `P` with grinding at the roles `r : Fin n → GrindRound`. It has
the same rounds and directions as `P`. Each round's message type is widened by its role
(`GrindRound.widen`): nothing at `off`, a nonce of `nb` bytes on the prover's message at
`nonce nb`, a word of the check `c` on the verifier's challenge at `check c`.

Our placement differs from ArkLib's, which inserts a nonce round before every challenge and pairs
every challenge with a word (a one-value word at `GrindingCheck.off`). Here the nonce widens the
prover message right before the ground challenge, as ethSTARK's `pow_i` is part of the prover's
round message, and `off` adds nothing. So `Fin n`, the directions and the challenge rounds are
those of `P` by definition, and `P.withGrinding (fun _ => .off) = P` holds by `rfl`
(`withGrinding_off`). The C++ writes the nonce as its own transcript write just before the point
(`lib/random/transcript.h:157-176`, `:400-408`).

* `GrindingCheck`, `GrindingCheck.powBytes w`: a check, and the C++ check of `w` bits.
* `GrindRound`: a round's role. `widen`, `drop`, `Passes`, `passProb` per role.
* `ProtocolSpec.withGrinding`, `Transcript.dropGrinding`, `Transcript.GrindPasses`,
  `Verifier.withGrinding`, `Prover.withGrinding`: the transform and its maps.
* `GrindRound.searchLaw`: the law of a challenge with grinding under the honest search.
* `GrindRoles.WF`: the roles the compiled honest search needs.
-/

@[expose] public section

namespace GordieHowe.IOP

open scoped NNReal ENNReal

/-! ## Checks -/

/-- **A proof-of-work check** (ArkLib `GrindingCheck`, PR #1807; ethSTARK v1.2 §6.3): the type of
the word drawn with a challenge and the test the verifier applies to it. Unlike ArkLib's, the test
is a decidable proposition, and a passing word is named (`passing`): the honest search's law is
uniform on the passing words, so it needs one. -/
structure GrindingCheck where
  /-- The type of the proof-of-work word. -/
  Word : Type
  [fintype : Fintype Word]
  [decEq : DecidableEq Word]
  /-- The test the verifier applies to the word. -/
  pass : Word → Prop
  [decPass : DecidablePred pass]
  /-- A passing word. -/
  passing : Word
  /-- The named word passes. -/
  pass_passing : pass passing

attribute [instance] GrindingCheck.fintype GrindingCheck.decEq GrindingCheck.decPass

namespace GrindingCheck

instance (c : GrindingCheck) : Nonempty c.Word := ⟨c.passing⟩

instance (c : GrindingCheck) : Nonempty {w : c.Word // c.pass w} := ⟨⟨c.passing, c.pass_passing⟩⟩

/-- **The C++ check of `w` bits**: the word is the first `⌈w/8⌉` stream bytes and passes when its
first `w` bits are zero (`GrindOk`; `lib/random/transcript.h:184`, `grind_ok`). The zero string
passes. -/
def powBytes (w : ℕ) : GrindingCheck where
  Word := GrindBytes w
  pass := GrindOk w
  passing := fun _ => 0
  pass_passing := fun _ => Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)

/-- **The pass probability of a check as a rational**: the passing words' share of the words. -/
def passProbQ (c : GrindingCheck) : ℚ≥0 :=
  (Fintype.card {w : c.Word // c.pass w} : ℚ≥0) / Fintype.card c.Word

/-- **The pass probability of a check**: a uniform word passes with this probability. It is the
rational `passProbQ` read as a real number directly, so the errors with grinding (and the
extractors that carry them) stay computable; `passProb_eq` gives the quotient of the counts. -/
def passProb (c : GrindingCheck) : ℝ≥0 :=
  (⟨((c.passProbQ : ℚ) : ℝ), by exact_mod_cast c.passProbQ.2⟩ : ℝ≥0)

/-- **The pass probability is the passing words' count over the words' count.** -/
theorem passProb_eq (c : GrindingCheck) :
    c.passProb = (Fintype.card {w : c.Word // c.pass w} : ℝ≥0) / Fintype.card c.Word := by
  ext
  change ((c.passProbQ : ℚ) : ℝ) = _
  rw [NNReal.coe_div, passProbQ]
  push_cast
  rfl

/-- A pass probability is at most `1`. -/
theorem passProb_le_one (c : GrindingCheck) : c.passProb ≤ 1 := by
  rw [passProb_eq]
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Fintype.card_subtype_le _)) (by positivity)

/-- The pass probability of `powBytes w` is `2^-w` (`card_grindOk`). -/
theorem passProb_powBytes (w : ℕ) : (powBytes w).passProb = (2 ^ w)⁻¹ := by
  have : Nonempty {g : GrindBytes w // GrindOk w g} := ⟨⟨_, (powBytes w).pass_passing⟩⟩
  have hpos : (Fintype.card {g : GrindBytes w // GrindOk w g} : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [passProb_eq]
  change (Fintype.card {g : GrindBytes w // GrindOk w g} : ℝ≥0) / Fintype.card (GrindBytes w) = _
  rw [← card_grindOk w, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div,
    div_self hpos, one_div]

/-- A uniform word passes with probability `passProb`. -/
theorem prob_pass (c : GrindingCheck) : Pr[w ← c.Word : c.pass w] = c.passProb := by
  rw [probUniform_eq_card_div, passProb_eq, ENNReal.coe_div (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
    Fintype.card_subtype]
  simp

/-- **The product bound of a check** (ethSTARK v1.2 Theorem 6; the count `card_grindOk_and_le` of
the byte check, for any check): a uniform word and an independent uniform `x` pass the check with
`x` in `E` with probability at most `passProb c · ε`, when `x` lies in `E` with probability at most
`ε`. -/
theorem prob_pass_and_le (c : GrindingCheck) {X : Type} [Fintype X] [Nonempty X] (E : X → Prop)
    {ε : ℝ≥0∞} (hE : Pr[x ← X : E x] ≤ ε) :
    Pr[y ← (c.Word × X) : c.pass y.1 ∧ E y.2] ≤ c.passProb * ε := by
  rw [probUniform_prod_and, prob_pass]
  gcongr

/-- **The failure probability of the honest search** at the check `c` with a nonce of `nb` bytes:
`(1 − passProb c)^(2^(8 nb))`, the probability that the words of `2^(8 nb)` nonces, independent and
uniform, all fail (`lib/random/transcript.h:192-216`, `grind_failure_log2`). -/
noncomputable def searchFailure (c : GrindingCheck) (nb : ℕ) : ℝ≥0∞ :=
  (1 - (c.passProb : ℝ≥0∞)) ^ (2 ^ (8 * nb))

/-- The search failure of the byte check of `w` bits is `grindFailure w nb`. -/
theorem searchFailure_powBytes (w nb : ℕ) : (powBytes w).searchFailure nb = grindFailure w nb := by
  rw [searchFailure, grindFailure, passProb_powBytes, ENNReal.coe_inv (pow_ne_zero _ two_ne_zero)]
  push_cast
  rfl

end GrindingCheck

/-! ## Uniform laws on products -/

namespace PMF

variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

/-- **The first coordinate of a uniform pair is uniform.** About Mathlib objects only; a candidate
for `GordieHowe/Foundations/ToMathlib/PMFTV.lean`. -/
theorem uniformOfFintype_prod_map_fst :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  have h (a : α) : (PMF.uniformOfFintype β).map (Prod.fst ∘ Prod.mk a) = PMF.pure a :=
    PMF.map_const _ a
  rw [PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  simp only [PMF.map_comp, h, PMF.bind_pure]

/-- **A uniform pair, swapped, is uniform.** About Mathlib objects only; a candidate for
`GordieHowe/Foundations/ToMathlib/PMFTV.lean`. -/
theorem uniformOfFintype_prod_map_swap :
    (PMF.uniformOfFintype (α × β)).map Prod.swap = PMF.uniformOfFintype (β × α) := by
  rw [PMF.uniformOfFintype_prod_eq_bind, PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  rw [PMF.bind_comm]
  rfl

end PMF

/-! ## Roles -/

/-- **What grinding adds to a round**: nothing, a nonce of `nb` bytes on the prover's message, or
a word tested by `c` on the verifier's challenge. -/
inductive GrindRound
  /-- No grinding at this round. -/
  | off
  /-- The prover's message carries a nonce of `nb` bytes. -/
  | nonce (nb : ℕ)
  /-- The verifier's challenge carries a word tested by `c`. -/
  | check (c : GrindingCheck)

namespace GrindRound

/-- **A round's message type with grinding**. -/
def widen : GrindRound → Type → Type
  | .off, X => X
  | .nonce nb, X => X × Nonce nb
  | .check c, X => c.Word × X

/-- **The message without grinding** (ArkLib `dropGrinding`, per round). -/
def drop : (r : GrindRound) → {X : Type} → r.widen X → X
  | .off, _, x => x
  | .nonce _, _, x => x.1
  | .check _, _, x => x.2

/-- **A map of messages, applied under the round's grinding**: the nonce and the word are kept.
The compiled model reads a widened write this way (`ComponentModel.withGrinding`). -/
def map : (r : GrindRound) → {X Y : Type} → (X → Y) → r.widen X → r.widen Y
  | .off, _, _, f, x => f x
  | .nonce _, _, _, f, x => (f x.1, x.2)
  | .check _, _, _, f, x => (x.1, f x.2)

/-- Dropping a mapped message is mapping the dropped message. -/
@[simp] theorem drop_map : (r : GrindRound) → {X Y : Type} → (f : X → Y) → (x : r.widen X) →
    r.drop (r.map f x) = f (r.drop x)
  | .off, _, _, _, _ => rfl
  | .nonce _, _, _, _, _ => rfl
  | .check _, _, _, _, _ => rfl

/-- Mapping twice is mapping the composite. -/
theorem map_map : (r : GrindRound) → {X Y Z : Type} → (g : Y → Z) → (f : X → Y) →
    (x : r.widen X) → r.map g (r.map f x) = r.map (g ∘ f) x
  | .off, _, _, _, _, _, _ => rfl
  | .nonce _, _, _, _, _, _, _ => rfl
  | .check _, _, _, _, _, _, _ => rfl

/-- A map fixing the dropped message fixes the message. -/
theorem map_eq_self : (r : GrindRound) → {X : Type} → (f : X → X) → (x : r.widen X) →
    f (r.drop x) = r.drop x → r.map f x = x
  | .off, _, _, _, h => h
  | .nonce _, _, _, _, h => Prod.ext h rfl
  | .check _, _, _, _, h => Prod.ext rfl h

/-- **The message with grinding** from one without: the nonce `0` at `nonce`, the named passing
word at `check`. The honest prover of the interactive protocol writes this; only the compiled
prover searches the nonce. -/
def lift : (r : GrindRound) → {X : Type} → X → r.widen X
  | .off, _, x => x
  | .nonce nb, _, x => (x, nonceOf nb 0)
  | .check c, _, x => (c.passing, x)

/-- **The round's gate**: the word passes; `True` at the other roles. -/
def Passes : (r : GrindRound) → {X : Type} → r.widen X → Prop
  | .off, _, _ => True
  | .nonce _, _, _ => True
  | .check c, _, x => c.pass x.1

instance decPasses : (r : GrindRound) → {X : Type} → DecidablePred (r.Passes (X := X))
  | .off, _ => fun _ => inferInstanceAs (Decidable True)
  | .nonce _, _ => fun _ => inferInstanceAs (Decidable True)
  | .check c, _ => fun x => inferInstanceAs (Decidable (c.pass x.1))

/-- **The pass probability of a round**: the check's; `1` at the other roles. -/
def passProb : GrindRound → ℝ≥0
  | .off => 1
  | .nonce _ => 1
  | .check c => c.passProb

/-- A round's pass probability is at most `1`. -/
theorem passProb_le_one : (r : GrindRound) → r.passProb ≤ 1
  | .off => le_rfl
  | .nonce _ => le_rfl
  | .check c => c.passProb_le_one

/-- Dropping a lifted message gives the message. -/
@[simp] theorem drop_lift : (r : GrindRound) → {X : Type} → (x : X) → r.drop (r.lift x) = x
  | .off, _, _ => rfl
  | .nonce _, _, _ => rfl
  | .check _, _, _ => rfl

/-- **Every message passes the gate of a role that checks nothing.** -/
theorem passes_of_ne_check : (r : GrindRound) → (∀ c, r ≠ .check c) → {X : Type} →
    (x : r.widen X) → r.Passes x
  | .off, _, _, _ => trivial
  | .nonce _, _, _, _ => trivial
  | .check c, h, _, _ => absurd rfl (h c)

/-- A lifted message passes its gate: `lift` writes the named passing word. -/
theorem passes_lift : (r : GrindRound) → {X : Type} → (x : X) → r.Passes (r.lift x)
  | .off, _, _ => trivial
  | .nonce _, _, _ => trivial
  | .check c, _, _ => c.pass_passing

@[simp] theorem drop_off {X : Type} (x : X) : GrindRound.off.drop x = x := rfl

@[simp] theorem drop_nonce {nb : ℕ} {X : Type} (x : X × Nonce nb) :
    (GrindRound.nonce nb).drop x = x.1 := rfl

@[simp] theorem drop_check {c : GrindingCheck} {X : Type} (x : c.Word × X) :
    (GrindRound.check c).drop x = x.2 := rfl

@[simp] theorem lift_off {X : Type} (x : X) : GrindRound.off.lift x = x := rfl

@[simp] theorem lift_nonce {nb : ℕ} {X : Type} (x : X) :
    (GrindRound.nonce nb).lift x = (x, nonceOf nb 0) := rfl

@[simp] theorem lift_check {c : GrindingCheck} {X : Type} (x : X) :
    (GrindRound.check c).lift x = (c.passing, x) := rfl

@[simp] theorem passProb_off : GrindRound.off.passProb = 1 := rfl

@[simp] theorem passProb_nonce (nb : ℕ) : (GrindRound.nonce nb).passProb = 1 := rfl

@[simp] theorem passProb_check (c : GrindingCheck) : (GrindRound.check c).passProb = c.passProb :=
  rfl

instance widenFintype : (r : GrindRound) → (X : Type) → [Fintype X] → Fintype (r.widen X)
  | .off, X, _ => inferInstanceAs (Fintype X)
  | .nonce nb, X, _ => inferInstanceAs (Fintype (X × Nonce nb))
  | .check c, X, _ => inferInstanceAs (Fintype (c.Word × X))

instance widenNonempty : (r : GrindRound) → (X : Type) → [Nonempty X] → Nonempty (r.widen X)
  | .off, X, _ => inferInstanceAs (Nonempty X)
  | .nonce nb, X, _ => inferInstanceAs (Nonempty (X × Nonce nb))
  | .check c, X, _ => inferInstanceAs (Nonempty (c.Word × X))

instance widenInhabited : (r : GrindRound) → (X : Type) → [Inhabited X] → Inhabited (r.widen X)
  | .off, X, _ => inferInstanceAs (Inhabited X)
  | .nonce nb, _, _ => ⟨(default, nonceOf nb 0)⟩
  | .check c, _, _ => ⟨(c.passing, default)⟩

instance widenDecEq : (r : GrindRound) → (X : Type) → [DecidableEq X] → DecidableEq (r.widen X)
  | .off, X, _ => inferInstanceAs (DecidableEq X)
  | .nonce nb, X, _ => inferInstanceAs (DecidableEq (X × Nonce nb))
  | .check c, X, _ => inferInstanceAs (DecidableEq (c.Word × X))

/-- **What grinding adds to a round's message**: nothing, the nonce, or the word. A message with
grinding is the message without grinding together with this (`attach`). -/
def Extra : GrindRound → Type
  | .off => Unit
  | .nonce nb => Nonce nb
  | .check c => c.Word

instance extraFintype : (r : GrindRound) → Fintype r.Extra
  | .off => inferInstanceAs (Fintype Unit)
  | .nonce nb => inferInstanceAs (Fintype (Nonce nb))
  | .check c => inferInstanceAs (Fintype c.Word)

instance extraNonempty : (r : GrindRound) → Nonempty r.Extra
  | .off => inferInstanceAs (Nonempty Unit)
  | .nonce nb => inferInstanceAs (Nonempty (Nonce nb))
  | .check c => inferInstanceAs (Nonempty c.Word)

/-- **A message with grinding** from the message without grinding and what grinding adds. -/
def attach : (r : GrindRound) → {X : Type} → X → r.Extra → r.widen X
  | .off, _, x, _ => x
  | .nonce _, _, x, e => (x, e)
  | .check _, _, x, e => (e, x)

/-- Dropping an attached message gives the message. -/
@[simp] theorem drop_attach : (r : GrindRound) → {X : Type} → (x : X) → (e : r.Extra) →
    r.drop (r.attach x e) = x
  | .off, _, _, _ => rfl
  | .nonce _, _, _, _ => rfl
  | .check _, _, _, _ => rfl

/-- **What grinding adds to a message with grinding**: nothing, its nonce, or its word
(`attach` read backwards). -/
def extraOf : (r : GrindRound) → {Y : Type} → r.widen Y → r.Extra
  | .off, _, _ => ()
  | .nonce _, _, y => y.2
  | .check _, _, y => y.1

/-- **A message with grinding is its message without grinding with what grinding adds.** -/
@[simp] theorem attach_drop_extraOf :
    (r : GrindRound) → {Y : Type} → (y : r.widen Y) → r.attach (r.drop y) (r.extraOf y) = y
  | .off, _, _ => rfl
  | .nonce _, _, _ => rfl
  | .check _, _, _ => rfl

/-- **Mapping a message is attaching what it adds to the mapped message without grinding.** -/
theorem attach_map_drop : (r : GrindRound) → {X Y : Type} → (f : X → Y) → (x : r.widen X) →
    r.attach (f (r.drop x)) (r.extraOf x) = r.map f x
  | .off, _, _, _, _ => rfl
  | .nonce _, _, _, _, _ => rfl
  | .check _, _, _, _, _ => rfl

/-- **What the honest search adds to a challenge**: a passing word at a `check` round, what
grinding adds at the other roles. -/
def SearchExtra : GrindRound → Type
  | .off => Unit
  | .nonce nb => Nonce nb
  | .check c => {w : c.Word // c.pass w}

instance searchExtraFintype : (r : GrindRound) → Fintype r.SearchExtra
  | .off => inferInstanceAs (Fintype Unit)
  | .nonce nb => inferInstanceAs (Fintype (Nonce nb))
  | .check c => inferInstanceAs (Fintype {w : c.Word // c.pass w})

instance searchExtraNonempty : (r : GrindRound) → Nonempty r.SearchExtra
  | .off => inferInstanceAs (Nonempty Unit)
  | .nonce nb => inferInstanceAs (Nonempty (Nonce nb))
  | .check c => inferInstanceAs (Nonempty {w : c.Word // c.pass w})

/-- What the honest search adds, as what grinding adds: the passing word as a word. -/
def ofSearch : (r : GrindRound) → r.SearchExtra → r.Extra
  | .off, e => e
  | .nonce _, e => e
  | .check _, e => e.1

/-- A challenge with what the honest search adds passes its gate. -/
theorem passes_attach_ofSearch : (r : GrindRound) → {X : Type} → (x : X) → (e : r.SearchExtra) →
    r.Passes (r.attach x (r.ofSearch e))
  | .off, _, _, _ => trivial
  | .nonce _, _, _, _ => trivial
  | .check _, _, _, e => e.2

/-- **The law of a challenge with grinding under the honest search**: at a `check c` round, a word
uniform on the passing words and an independent uniform challenge (`prob_grindPass_snd`); uniform
at the other roles. -/
noncomputable def searchLaw : (r : GrindRound) → (X : Type) → [Fintype X] → [Nonempty X] →
    PMF (r.widen X)
  | .off, X, _, _ => PMF.uniformOfFintype X
  | .nonce nb, X, _, _ => PMF.uniformOfFintype (X × Nonce nb)
  | .check c, X, _, _ =>
    (PMF.uniformOfFintype ({w : c.Word // c.pass w} × X)).map fun p => (p.1.1, p.2)

/-- **The word of a check round, and back** (`check c` widens `X` to `c.Word × X`). The one
place a ground round's type is read at a variable role. -/
def checkEquiv {r : GrindRound} {c : GrindingCheck} (h : r = .check c) (X : Type) :
    r.widen X ≃ c.Word × X := by
  subst h
  exact Equiv.refl _

/-- **The product bound** (ethSTARK v1.2 Theorem 6, per round): a uniform challenge with grinding
passes its gate with its dropped challenge in `E` with probability at most `passProb r · ε`, when
a uniform challenge lies in `E` with probability at most `ε`. -/
theorem prob_passes_and_le (r : GrindRound) {X : Type} [Fintype X] [Nonempty X] (E : X → Prop)
    {ε : ℝ≥0∞} (hE : Pr[x ← X : E x] ≤ ε) :
    Pr[y ← r.widen X : r.Passes y ∧ E (r.drop y)] ≤ r.passProb * ε := by
  cases r with
  | off =>
    change Pr[y ← X : True ∧ E y] ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ε
    simpa using hE
  | nonce nb =>
    change Pr[y ← (X × Nonce nb) : True ∧ E y.1] ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ε
    calc Pr[y ← (X × Nonce nb) : True ∧ E y.1]
        = Pr[y ← (X × Nonce nb) : E y.1 ∧ (fun _ => True) y.2] := by simp only [true_and, and_true]
      _ = Pr[x ← X : E x] * Pr[_v ← Nonce nb : True] := probUniform_prod_and E fun _ => True
      _ ≤ ε * 1 := mul_le_mul' hE (PMF.toOuterMeasure_apply_le_one _ _)
      _ = ((1 : ℝ≥0) : ℝ≥0∞) * ε := by rw [ENNReal.coe_one, one_mul, mul_one]
  | check c => exact c.prob_pass_and_le E hE

/-- **The search law is a uniform challenge with what the honest search adds, drawn
independently.** -/
theorem searchLaw_eq_map_attach (r : GrindRound) (X : Type) [Fintype X] [Nonempty X] :
    r.searchLaw X =
      (PMF.uniformOfFintype (X × r.SearchExtra)).map fun p => r.attach p.1 (r.ofSearch p.2) := by
  cases r with
  | off => exact (PMF.uniformOfFintype_prod_map_fst (α := X) (β := Unit)).symm
  | nonce nb => exact (PMF.map_id _).symm
  | check c =>
    change (PMF.uniformOfFintype ({w : c.Word // c.pass w} × X)).map (fun p => (p.1.1, p.2)) =
      (PMF.uniformOfFintype (X × {w : c.Word // c.pass w})).map fun p => (p.2.1, p.1)
    rw [← PMF.uniformOfFintype_prod_map_swap (α := X), PMF.map_comp]
    rfl

/-- **The search law passes, and its dropped challenge is uniform** (`prob_grindPass_snd`). -/
theorem searchLaw_map_drop (r : GrindRound) (X : Type) [Fintype X] [Nonempty X] :
    (r.searchLaw X).map r.drop = PMF.uniformOfFintype X := by
  rw [searchLaw_eq_map_attach, PMF.map_comp]
  simp only [Function.comp_def, drop_attach]
  exact PMF.uniformOfFintype_prod_map_fst

/-- Every challenge in the support of the search law passes its gate. -/
theorem passes_of_mem_support_searchLaw (r : GrindRound) {X : Type} [Fintype X] [Nonempty X]
    {y : r.widen X} (hy : y ∈ (r.searchLaw X).support) : r.Passes y := by
  rw [searchLaw_eq_map_attach, PMF.mem_support_map_iff] at hy
  obtain ⟨p, -, rfl⟩ := hy
  exact r.passes_attach_ofSearch p.1 p.2

end GrindRound

/-! ## The transform -/

namespace ProtocolSpec

variable {n : ℕ}

/-- **The protocol with grinding** (ethSTARK v1.2 Theorem 6, ArkLib `ProtocolSpec.withGrinding`,
PR #1807): the same rounds and directions, each round's type widened by its role. -/
def withGrinding (P : ProtocolSpec n) (r : Fin n → GrindRound) : ProtocolSpec n :=
  ⟨P.dir, fun i => (r i).widen (P.Type i)⟩

/-- At no grinding the protocol is `P`. -/
theorem withGrinding_off (P : ProtocolSpec n) : P.withGrinding (fun _ => .off) = P := rfl

variable {P : ProtocolSpec n} {r : Fin n → GrindRound}

@[simp] theorem withGrinding_dir : (P.withGrinding r).dir = P.dir := rfl

/-- The challenges with grinding are finite (`GrindRound.widenFintype`). -/
instance withGrinding.challengeFintype [hP : ∀ i, Fintype (P.Challenge i)] :
    ∀ i, Fintype ((P.withGrinding r).Challenge i) :=
  fun i => @GrindRound.widenFintype (r i.1) (P.Type i.1) (hP ⟨i.1, i.2⟩)

/-- The challenges with grinding have decidable equality (`GrindRound.widenDecEq`). -/
instance withGrinding.challengeDecidableEq [hP : ∀ i, DecidableEq (P.Challenge i)] :
    ∀ i, DecidableEq ((P.withGrinding r).Challenge i) :=
  fun i => @GrindRound.widenDecEq (r i.1) (P.Type i.1) (hP ⟨i.1, i.2⟩)

@[simp] theorem withGrinding_type (i : Fin n) :
    (P.withGrinding r).Type i = (r i).widen (P.Type i) := rfl

/-- **A transcript without grinding** (ArkLib `Transcript.dropGrinding`). -/
def Transcript.dropGrinding {k : Fin (n + 1)} (tr : (P.withGrinding r).Transcript k) :
    P.Transcript k :=
  fun i => (r _).drop (tr i)

/-- **Every gate of a transcript passes** (ArkLib `Transcript.GrindPasses`): every challenge
passes the gate of its round. A gate gates a challenge (ethSTARK v1.2 §6.3), so a `check` role on a
prover round gates nothing; where every check sits on a challenge round (`GrindRoles.WF`) this is
ArkLib's every-round form (`Transcript.grindPasses_iff_forall`). -/
def Transcript.GrindPasses {k : Fin (n + 1)} (tr : (P.withGrinding r).Transcript k) : Prop :=
  ∀ i, P.dir (Fin.castLE (by omega) i) = .V_to_P → (r _).Passes (tr i)

instance {k : Fin (n + 1)} (tr : (P.withGrinding r).Transcript k) : Decidable tr.GrindPasses :=
  @Fintype.decidableForallFintype _ _ (fun i => @instDecidableForall _ _ inferInstance
    (GrindRound.decPasses (r _) (X := P.Type _) (tr i))) _

/-- Appending a message and dropping grinding is dropping grinding and appending the dropped
message. -/
theorem Transcript.dropGrinding_concat {m : Fin n}
    (tr : (P.withGrinding r).Transcript m.castSucc) (msg : (P.withGrinding r).Type m) :
    ((P.withGrinding r).concat tr msg).dropGrinding =
      P.concat tr.dropGrinding ((r m).drop msg) := by
  funext i
  by_cases hi : (i : ℕ) < m
  · simp only [Transcript.dropGrinding, concat, Fin.snoc, hi, dite_true]
    rfl
  · obtain ⟨i, hi'⟩ := i
    obtain rfl : i = m := by simp only [Fin.val_succ] at hi'; simp only at hi; omega
    simp only [Transcript.dropGrinding, concat, Fin.snoc, lt_irrefl, dite_false]
    rfl

/-- The first messages of a transcript without grinding are the first messages without grinding. -/
theorem Transcript.dropGrinding_take {k : Fin (n + 1)} (m : Fin (n + 1)) (hm : m ≤ k)
    (tr : (P.withGrinding r).Transcript k) :
    (tr.take m hm).dropGrinding = tr.dropGrinding.take m hm := rfl

/-- Every gate of the first messages passes when every gate passes. -/
theorem Transcript.GrindPasses.take {k : Fin (n + 1)} {tr : (P.withGrinding r).Transcript k}
    (h : tr.GrindPasses) (m : Fin (n + 1)) (hm : m ≤ k) : (tr.take m hm).GrindPasses :=
  fun i => h (Fin.castLE (by omega) i)

/-- **A transcript extended by a challenge passes** exactly when the transcript passes and the
challenge passes its gate. -/
theorem Transcript.grindPasses_concat {m : Fin n} (hm : P.dir m = .V_to_P)
    (tr : (P.withGrinding r).Transcript m.castSucc) (msg : (P.withGrinding r).Type m) :
    ((P.withGrinding r).concat tr msg).GrindPasses ↔ tr.GrindPasses ∧ (r m).Passes msg := by
  constructor
  · intro h
    refine ⟨fun i hi' => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := i
      have hlt : i < m := by simpa only [Fin.val_castSucc] using hi
      have hc := h ⟨i, by simp only [Fin.val_succ]; omega⟩ hi'
      rw [ProtocolSpec.concat_apply_of_lt tr msg i hlt] at hc
      exact hc
    · have hc := h ⟨m, by simp⟩ hm
      rw [ProtocolSpec.concat_apply_last] at hc
      exact hc
  · rintro ⟨htr, hmsg⟩ ⟨i, hi⟩ hi'
    by_cases hlt : i < m
    · rw [ProtocolSpec.concat_apply_of_lt tr msg i hlt]
      exact htr ⟨i, by simpa only [Fin.val_castSucc] using hlt⟩ hi'
    · obtain rfl : i = m := by simp only [Fin.val_succ] at hi; omega
      rw [ProtocolSpec.concat_apply_last]
      exact hmsg

/-- **Challenges without grinding**. -/
def Challenges.dropGrinding (ch : (P.withGrinding r).Challenges) : P.Challenges :=
  fun i => (r i.1).drop (ch i)

end ProtocolSpec

variable {n : ℕ} {P : ProtocolSpec n} {StmtIn : Type}

/-- **The verifier with grinding** (ArkLib `Verifier.withGrinding`, PR #1807; ethSTARK v1.2 §6.3,
`V′`): it rejects unless every gate passes, and otherwise runs `V` on the transcript without
grinding. -/
def Verifier.withGrinding (V : Verifier P StmtIn) (r : Fin n → GrindRound) :
    Verifier (P.withGrinding r) StmtIn :=
  fun x tr => decide tr.GrindPasses && V x tr.dropGrinding

/-- At no grinding the verifier is `V`. -/
theorem Verifier.withGrinding_off (V : Verifier P StmtIn) :
    V.withGrinding (fun _ => .off) = V := by
  funext x tr
  have h : tr.GrindPasses (r := fun _ => .off) := fun _ _ => trivial
  simp only [Verifier.withGrinding, decide_eq_true h, Bool.true_and]
  rfl

/-- **The prover with grinding** of the interactive protocol: `prv` on the transcript without
grinding, its message lifted (`GrindRound.lift`). -/
def Prover.withGrinding (prv : Prover P StmtIn) (r : Fin n → GrindRound) :
    Prover (P.withGrinding r) StmtIn :=
  fun i x tr => (r i.1).lift (prv ⟨i.1, i.2⟩ x tr.dropGrinding)

/-- At no grinding the prover is `prv`. -/
theorem Prover.withGrinding_off (prv : Prover P StmtIn) :
    prv.withGrinding (fun _ => .off) = prv := rfl

/-- The first rounds of the prover with grinding, without grinding, are those of `prv` on the
challenges without grinding. -/
theorem Prover.dropGrinding_runTo_withGrinding (prv : Prover P StmtIn) (r : Fin n → GrindRound)
    (x : StmtIn) (ch : (P.withGrinding r).Challenges) (k : ℕ) (hk : k ≤ n) :
    ((prv.withGrinding r).runTo x ch k hk).dropGrinding = prv.runTo x ch.dropGrinding k hk := by
  induction k with
  | zero =>
    funext i
    exact i.elim0
  | succ k ih =>
    by_cases hdir : P.dir ⟨k, by omega⟩ = .P_to_V
    · have hdir' : (P.withGrinding r).dir ⟨k, by omega⟩ = .P_to_V := hdir
      rw [Prover.runTo, Prover.runTo]
      simp only [hdir, hdir', dite_true]
      refine (ProtocolSpec.Transcript.dropGrinding_concat _ _).trans ?_
      simp only [Prover.withGrinding, GrindRound.drop_lift, ih]
    · have hdir' : ¬ (P.withGrinding r).dir ⟨k, by omega⟩ = .P_to_V := hdir
      rw [Prover.runTo, Prover.runTo]
      simp only [hdir, hdir', dite_false]
      rw [ProtocolSpec.Transcript.dropGrinding_concat, ih]
      rfl

/-- The run of the prover with grinding, without grinding, is the run of `prv` on the challenges
without grinding. -/
theorem Prover.dropGrinding_run_withGrinding (prv : Prover P StmtIn) (r : Fin n → GrindRound)
    (x : StmtIn) (ch : (P.withGrinding r).Challenges) :
    ((prv.withGrinding r).run x ch).dropGrinding = prv.run x ch.dropGrinding :=
  prv.dropGrinding_runTo_withGrinding r x ch n le_rfl

/-- **A prover message of the run with grinding** is the lifted message of the run without
grinding. -/
theorem Prover.run_withGrinding_message (prv : Prover P StmtIn) (r : Fin n → GrindRound)
    (x : StmtIn) (ch : (P.withGrinding r).Challenges) (i : P.MessageIdx) :
    (prv.withGrinding r).run x ch i.1 = (r i.1).lift (prv.run x ch.dropGrinding i.1) := by
  rw [Prover.run_apply,
    Prover.runTo_succ_of_message (i := (⟨i.1, i.2⟩ : (P.withGrinding r).MessageIdx)),
    ProtocolSpec.concat_apply_last, Prover.run_apply, Prover.runTo_succ_of_message,
    ProtocolSpec.concat_apply_last, ← prv.dropGrinding_runTo_withGrinding r x ch]
  rfl

/-- Every gate of the run with grinding passes when every challenge passes its gate. -/
theorem Prover.grindPasses_run_withGrinding (prv : Prover P StmtIn) (r : Fin n → GrindRound)
    (x : StmtIn) {ch : (P.withGrinding r).Challenges}
    (hch : ∀ i : P.ChallengeIdx, (r i.1).Passes (X := P.Type i.1) (ch ⟨i.1, i.2⟩)) :
    ((prv.withGrinding r).run x ch).GrindPasses := by
  intro i hd
  change (r i).Passes ((prv.withGrinding r).run x ch i)
  rw [Prover.run_challenge (prv.withGrinding r) x ch ⟨i, hd⟩]
  exact hch ⟨i, hd⟩

/-! ## Message views with grinding -/

namespace GrindRound

/-- The positions of a message view with grinding: one more position for the nonce or the word. -/
def widenIdx : GrindRound → Type → Type
  | .off, ι => ι
  | .nonce _, ι => ι ⊕ Unit
  | .check _, ι => ι ⊕ Unit

/-- The entries of a message view with grinding: the nonce or the word as one more kind. -/
def widenAns : GrindRound → Type → Type
  | .off, A => A
  | .nonce nb, A => A ⊕ Nonce nb
  | .check c, A => A ⊕ c.Word

/-- **A message view with one more entry**: the view `O` of the part `f m` of a message `m`, and
the entry `g m` at one more position, always queried. `m` is determined by `f m` and `g m`. -/
def _root_.GordieHowe.IOP.MessageView.withEntry {M M' Ch ι A B : Type} (O : MessageView M Ch ι A)
    (f : M' → M) (g : M' → B) (hfg : Function.Injective fun m => (f m, g m)) :
    MessageView M' Ch (ι ⊕ Unit) (A ⊕ B) where
  read m := Sum.elim (fun j => .inl (O.read (f m) j)) (fun _ => .inr (g m))
  read_injective _ _ h := hfg (Prod.ext
    (O.read_injective (funext fun j => Sum.inl_injective (congrFun h (.inl j))))
    (Sum.inr_injective (congrFun h (.inr ()))))
  queries ch := (O.queries ch).disjSum Finset.univ
  decEq := letI := O.decEq; inferInstance

/-- What the verifier sees of a view with one more entry: what `O` sees of the part, and the
entry. -/
theorem _root_.GordieHowe.IOP.MessageView.see_withEntry {M M' Ch ι A B : Type}
    (O : MessageView M Ch ι A) (f : M' → M) (g : M' → B)
    (hfg : Function.Injective fun m => (f m, g m)) (ch : Ch) (m : M') :
    (O.withEntry f g hfg).see ch m =
      Sum.elim (fun j => (O.see ch (f m) j).map .inl) fun _ => some (.inr (g m)) := by
  funext j
  cases j with
  | inl j =>
    by_cases hj : j ∈ O.queries ch <;>
      simp [MessageView.see, MessageView.withEntry, hj, Finset.inl_mem_disjSum]
  | inr _ => simp [MessageView.see, MessageView.withEntry, Finset.inr_mem_disjSum]

/-- **A message view with grinding**: the view of the message without grinding, and the nonce (or
the word, at a `check` role on a prover round) read in full. -/
def widenView {M Ch ι A : Type} :
    (r : GrindRound) → MessageView M Ch ι A → MessageView (r.widen M) Ch (r.widenIdx ι) (r.widenAns A)
  | .off, O => O
  | .nonce _, O => O.withEntry Prod.fst Prod.snd fun _ _ h => h
  | .check _, O => O.withEntry Prod.snd Prod.fst fun _ _ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- **What the verifier sees of a lifted message**: the seen entries of the message without
grinding, and the nonce `0` (or the named passing word) at the extra position. -/
def widenSee {ι A : Type} :
    (r : GrindRound) → (ι → Option A) → r.widenIdx ι → Option (r.widenAns A)
  | .off, v => v
  | .nonce nb, v => Sum.elim (fun j => (v j).map .inl) fun _ => some (.inr (nonceOf nb 0))
  | .check c, v => Sum.elim (fun j => (v j).map .inl) fun _ => some (.inr c.passing)

/-- What the verifier sees of a lifted message is read off what it sees of the message. -/
theorem see_widenView_lift {M Ch ι A : Type} (r : GrindRound) (O : MessageView M Ch ι A) (ch : Ch)
    (m : M) : (r.widenView O).see ch (r.lift m) = r.widenSee (O.see ch m) := by
  cases r with
  | off => rfl
  | nonce nb => exact MessageView.see_withEntry _ _ _ (fun _ _ h => h) ch _
  | check c =>
    exact MessageView.see_withEntry _ _ _
      (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ch _

/-- **The seen entries without grinding**: the entries at the positions of the message without
grinding. -/
def dropSee {ι A : Type} : (r : GrindRound) → (r.widenIdx ι → Option (r.widenAns A)) → ι → Option A
  | .off, v => v
  | .nonce _, v => fun j => (v (.inl j)).bind (Sum.elim some fun _ => none)
  | .check _, v => fun j => (v (.inl j)).bind (Sum.elim some fun _ => none)

/-- **What grinding adds, read off the seen entries**: the entry at the extra position. -/
def extraSee {ι A : Type} : (r : GrindRound) → (r.widenIdx ι → Option (r.widenAns A)) →
    Option r.Extra
  | .off, _ => some ()
  | .nonce _, v => (v (.inr ())).bind (Sum.elim (fun _ => none) some)
  | .check _, v => (v (.inr ())).bind (Sum.elim (fun _ => none) some)

/-- **What the verifier sees of a message without grinding** is read off what it sees of the
message with grinding. -/
theorem dropSee_see_widenView {M Ch ι A : Type} (r : GrindRound) (O : MessageView M Ch ι A)
    (ch : Ch) (m : r.widen M) : r.dropSee ((r.widenView O).see ch m) = O.see ch (r.drop m) := by
  cases r with
  | off => rfl
  | nonce nb =>
    funext j
    refine (congrArg (fun o => Option.bind o (Sum.elim some fun _ => none))
      (congrFun (MessageView.see_withEntry O Prod.fst Prod.snd (fun _ _ h => h) ch
        (m : M × Nonce nb)) (.inl j))).trans ?_
    change Option.bind ((O.see ch m.1 j).map Sum.inl) _ = O.see ch m.1 j
    cases O.see ch m.1 j <;> rfl
  | check c =>
    funext j
    refine (congrArg (fun o => Option.bind o (Sum.elim some fun _ => none))
      (congrFun (MessageView.see_withEntry O Prod.snd Prod.fst
        (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ch
        (m : c.Word × M)) (.inl j))).trans ?_
    change Option.bind ((O.see ch m.2 j).map Sum.inl) _ = O.see ch m.2 j
    cases O.see ch m.2 j <;> rfl

/-- **What grinding adds is read off what the verifier sees** of a message with grinding: the
extra position is always queried. -/
theorem extraSee_see_widenView {M Ch ι A : Type} (r : GrindRound) (O : MessageView M Ch ι A)
    (ch : Ch) (m : r.widen M) : r.extraSee ((r.widenView O).see ch m) = some (r.extraOf m) := by
  cases r with
  | off => rfl
  | nonce nb =>
    exact (congrArg (fun o => Option.bind o (Sum.elim (fun _ => none) some))
      (congrFun (MessageView.see_withEntry O Prod.fst Prod.snd (fun _ _ h => h) ch
        (m : M × Nonce nb)) (.inr ()))).trans rfl
  | check c =>
    exact (congrArg (fun o => Option.bind o (Sum.elim (fun _ => none) some))
      (congrFun (MessageView.see_withEntry O Prod.snd Prod.fst
        (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ch
        (m : c.Word × M)) (.inr ()))).trans rfl

end GrindRound

/-! ## Well-formed roles -/

/-- **Every check gates a challenge**: a `check` role sits on a challenge round (ethSTARK v1.2
§6.3: the proof of work precedes a verifier message). The compiled verifier reads the gates off
the challenges alone. -/
def GrindRoles.ChecksOnChallenges (P : ProtocolSpec n) (r : Fin n → GrindRound) : Prop :=
  ∀ i c, r i = .check c → P.dir i = .V_to_P

/-- **The roles are well formed for the honest search**: a `check` sits on a challenge round right
after a prover round with a `nonce` role, and every `nonce` sits on a prover round right before a
`check`. Soundness needs no condition; the compiled honest search reads the nonce round of each
check through `nonceRound`. -/
structure GrindRoles.WF (P : ProtocolSpec n) (r : Fin n → GrindRound) : Prop where
  /-- A `check` sits on a challenge round. -/
  check_dir : ∀ i c, r i = .check c → P.dir i = .V_to_P
  /-- A `check` follows a prover round with a `nonce` role. -/
  check_after_nonce : ∀ i c, r i = .check c →
    ∃ (j : Fin n) (nb : ℕ), j.1 + 1 = i.1 ∧ P.dir j = .P_to_V ∧ r j = .nonce nb
  /-- A `nonce` precedes a `check`. -/
  nonce_before_check : ∀ j nb, r j = .nonce nb →
    ∃ (i : Fin n) (c : GrindingCheck), j.1 + 1 = i.1 ∧ r i = .check c

/-- Well-formed roles check only challenges (`GrindRoles.WF.check_dir`). -/
theorem GrindRoles.WF.checksOnChallenges {P : ProtocolSpec n} {r : Fin n → GrindRound}
    (h : GrindRoles.WF P r) : GrindRoles.ChecksOnChallenges P r :=
  h.check_dir

/-- **A `nonce` of well-formed roles sits on a prover round**: the `check` after it follows a
prover round with a `nonce` role, which is this round (`check_after_nonce`). -/
theorem GrindRoles.WF.nonce_dir {P : ProtocolSpec n} {r : Fin n → GrindRound}
    (h : GrindRoles.WF P r) {j : Fin n} {nb : ℕ} (hj : r j = .nonce nb) : P.dir j = .P_to_V := by
  obtain ⟨i, c, hji, hc⟩ := h.nonce_before_check j nb hj
  obtain ⟨j', _, hj'i, hd, _⟩ := h.check_after_nonce i c hc
  rwa [show j = j' from Fin.ext (by omega)]

/-- **No `check` sits on a prover round** of well-formed roles (`GrindRoles.WF.check_dir`). -/
theorem GrindRoles.WF.not_check_message {n : ℕ} {P : ProtocolSpec n}
    {r : Fin n → GrindRound} (hr : GrindRoles.WF P r) (i : P.MessageIdx) :
    ∀ c, r i.1 ≠ .check c := fun c hc => by
  have h := hr.check_dir i.1 c hc
  rw [i.2] at h
  exact absurd h (by decide)

/-- **No challenge round of well-formed roles carries a `nonce`** (`WF.nonce_dir`). -/
theorem GrindRoles.WF.not_nonce_challenge {P : ProtocolSpec n} {r : Fin n → GrindRound}
    (h : GrindRoles.WF P r) (i : P.ChallengeIdx) (nb : ℕ) : r i.1 ≠ .nonce nb := fun hn => by
  have hd := h.nonce_dir hn
  rw [i.2] at hd
  exact absurd hd (by decide)

/-- **Where every check sits on a challenge round, a transcript passes exactly when every round
passes its gate** (ArkLib's `Transcript.GrindPasses`, over all rounds): the prover rounds have no
check (`GrindRound.passes_of_ne_check`). -/
theorem ProtocolSpec.Transcript.grindPasses_iff_forall {P : ProtocolSpec n} {r : Fin n → GrindRound}
    (h : GrindRoles.ChecksOnChallenges P r) {k : Fin (n + 1)}
    (tr : (P.withGrinding r).Transcript k) :
    tr.GrindPasses ↔ ∀ i, (r (Fin.castLE (by omega) i)).Passes (tr i) := by
  refine ⟨fun hp i => ?_, fun hp i _ => hp i⟩
  by_cases hd : P.dir (Fin.castLE (by omega) i) = .V_to_P
  · exact hp i hd
  · exact GrindRound.passes_of_ne_check _ (fun c hr => hd (h _ c hr)) _

end GordieHowe.IOP
