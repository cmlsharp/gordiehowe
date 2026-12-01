-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.RingSignature.BaseCompleteness

@[expose] public section

/-!
# Statements that verify base signatures for the ring relation

- `StmtVerifiesRing rel relH B adm`: statements `X₀` with the relation `rel` verify base
  signatures of `B` for the ring relation `ringRel B adm H` at every oracle `H`: a statement map,
  a statement check, a witness map (soundness at every oracle), and a partial map of ring
  witnesses to honest inputs, defined on the ring relation (the honest direction).
- `StmtVerifiesRing.ofVerifiesWithoutOracle`: for a base signer whose verification and public value
  read no oracle, the conditions at one oracle suffice.
- `StmtVerifiesRing.mem_ringRelAll`: a sound witness gives a pair of the ring relation at every
  oracle (`ringRelAll`).
- `StmtVerifiesRing.ZKFacts`: the statement-side facts of the zero-knowledge route (a test of the
  statements of the empty ring, an injective statement map, no honest statement of the empty ring).
-/

namespace GordieHowe.Ring

open GordieHowe.RingSignature

/-- **Statements `X₀` with the relation `rel` verify base signatures of `B` for the ring relation**
`RingSignature.ringRel B adm H` at every oracle `H` (BKM06 Definition 1, ePrint 2005/304, p. 3,
with `Vrfy_R(M, σ)` the verifier on the statement of `(R, M, y)`): for honest inputs `relH`, a map
`stmt` of ring statements to statements and a statement check `check`, with

* soundness: a witness of `rel` at the statement of a checked ring statement gives a ring witness
  (`wit`) at every oracle;
* the honest direction: at every oracle, the statements of the ring relation pass the check, and a
  ring witness has an honest input (`input`, defined on the ring relation) at the statement. -/
structure StmtVerifiesRing {X₀ W Inp : Type} (rel : Set (X₀ × W)) (relH : Set (X₀ × Inp))
    {Xo Yo : Type} {N : ℕ} {T : Signature.SchemeTypes} {RMsg : Type}
    (B : BaseSigner Xo Yo N T RMsg) (adm : KeyRing B.PK N → Prop) where
  /-- The statement of a ring statement. -/
  stmt : RingSignature.RingStmt B → X₀
  /-- The check of a ring statement. -/
  check : RingSignature.RingStmt B → Bool
  /-- The ring witness of a witness of the relation. -/
  wit : RingSignature.RingStmt B → W → RingSignature.RingWit B
  /-- A witness of the relation at a checked statement gives a ring witness. -/
  sound : ∀ (H : Xo → Yo) x w, check x = true → (stmt x, w) ∈ rel →
    (x, wit x w) ∈ RingSignature.ringRel B adm H
  /-- The honest input of a ring statement and a ring witness, if any. -/
  input : RingSignature.RingStmt B → RingSignature.RingWit B → Option Inp
  /-- The statements of the ring relation pass the check. -/
  check_eq_true : ∀ (H : Xo → Yo) x w, (x, w) ∈ RingSignature.ringRel B adm H → check x = true
  /-- A ring witness has an honest input. -/
  input_mem : ∀ (H : Xo → Yo) x w, (x, w) ∈ RingSignature.ringRel B adm H →
    ∃ y ∈ input x w, (stmt x, y) ∈ relH

namespace StmtVerifiesRing

/-- **For a base signer verifying without the oracle, the conditions at one oracle suffice**: the
ring relation is the same at every oracle (`VerifiesWithoutOracle.ringRel_eq`). -/
def ofVerifiesWithoutOracle {X₀ W Inp : Type} {rel : Set (X₀ × W)} {relH : Set (X₀ × Inp)}
    {Xo Yo : Type} {N : ℕ} {T : Signature.SchemeTypes} {RMsg : Type}
    {B : BaseSigner Xo Yo N T RMsg} {adm : KeyRing B.PK N → Prop}
    (hB : B.VerifiesWithoutOracle) (H₀ : Xo → Yo) (stmt : RingSignature.RingStmt B → X₀)
    (check : RingSignature.RingStmt B → Bool)
    (wit : RingSignature.RingStmt B → W → RingSignature.RingWit B)
    (sound : ∀ x w, check x = true → (stmt x, w) ∈ rel →
      (x, wit x w) ∈ RingSignature.ringRel B adm H₀)
    (input : RingSignature.RingStmt B → RingSignature.RingWit B → Option Inp)
    (check_eq_true : ∀ x w, (x, w) ∈ RingSignature.ringRel B adm H₀ → check x = true)
    (input_mem : ∀ x w, (x, w) ∈ RingSignature.ringRel B adm H₀ →
      ∃ y ∈ input x w, (stmt x, y) ∈ relH) :
    StmtVerifiesRing rel relH B adm where
  stmt := stmt
  check := check
  wit := wit
  sound H x w hx hw := by
    rw [← hB.ringRel_eq adm H₀ H]
    exact sound x w hx hw
  input := input
  check_eq_true H x w h := check_eq_true x w (by rw [hB.ringRel_eq adm H₀ H]; exact h)
  input_mem H x w h := input_mem x w (by rw [hB.ringRel_eq adm H₀ H]; exact h)

/-- **A sound witness gives a ring witness at every oracle.** -/
theorem mem_ringRelAll {X₀ W Inp : Type} {rel : Set (X₀ × W)} {relH : Set (X₀ × Inp)}
    {Xo Yo : Type} {N : ℕ} {T : Signature.SchemeTypes} {RMsg : Type}
    {B : BaseSigner Xo Yo N T RMsg} {adm : KeyRing B.PK N → Prop}
    (V : StmtVerifiesRing rel relH B adm) (x : RingSignature.RingStmt B) (w : W)
    (hx : V.check x = true) (hw : (V.stmt x, w) ∈ rel) : (x, V.wit x w) ∈ ringRelAll B adm :=
  fun H => V.sound H x w hx hw

/-- **The statement-side facts of the zero-knowledge route** for `V`: a decided test of the
statements of the empty ring (`RingSignature.EmptyRingTest`, read by the simulator of the route),
the statement map is injective, and no statement of the empty ring has an honest input in
`relH`. -/
structure ZKFacts {Xo Yo : Type} {N : ℕ} {T : Signature.SchemeTypes} {RMsg : Type}
    {B : BaseSigner Xo Yo N T RMsg} {adm : KeyRing B.PK N → Prop} {X₀ W Inp : Type}
    {rel : Set (X₀ × W)} {relH : Set (X₀ × Inp)} (V : StmtVerifiesRing rel relH B adm) where
  /-- The test of the statements of the empty ring. -/
  emptyTest : RingSignature.EmptyRingTest V.stmt
  /-- The statement map is injective. -/
  stmt_injective : Function.Injective V.stmt
  /-- No statement of the empty ring has an honest input. -/
  not_mem_relH_nil : ∀ x : RingSignature.RingStmt B, x.ring.IsEmpty → ∀ y, (V.stmt x, y) ∉ relH

end StmtVerifiesRing

end GordieHowe.Ring
