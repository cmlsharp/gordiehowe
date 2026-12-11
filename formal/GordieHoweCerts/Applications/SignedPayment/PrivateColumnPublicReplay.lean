-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnKnowledge

@[expose] public section

/-! Public replay of a signed private-column lane. The only certificate input
to `checked_of_verify` is the selected physical column certificate. The test
branches on the actual surrogate load and checks the scalar endpoint, both
native public branch results, the seal, row tags, path, and compressed root.

The upstream `V2OpeningReplay.load` and response sampler are noncomputable,
so the composite test is a logical Boolean verifier rather than an `#eval`
program. Its conditions are explicit Boolean tests of the public data. -/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnPublicReplay

open GordieHowe.SPBCS GordieHowe.QROM
open SignedPaymentFreshOpening SignedPaymentPrivateColumnBlock
open SignedPaymentPrivateColumnKnowledge V2AuthenticatedOpening
open V2SignedPublicDigestOpening Multiproof
open V2WalletWireSigned V2WalletWireOuter V2WalletWireNativeTranscript
open V2SignedOpeningPair

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {H : SwitchChain.Oracle GF2_256} {b m : ℕ}
variable {R : AggregateNativeScheme.Branch H b m}

def nodeCount : ℕ :=
  9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block

/-- The five independent shape and root conditions of the native compressed
opening, evaluated on the public mixture of claimed and replayed digests. -/
noncomputable def digestTest (v : Lane R) (cap : ℕ) (i : HInput) : Bool := by
  classical
  let js := positions i.ix
  let ds := replayDigests v.hidden v.binary cap i v.claims
  exact
    decide js.Nodup &&
    (decide (∀ j ∈ js, j < nodeCount) &&
    (decide (ds.length = js.length) &&
    (decide (v.path.length = (sibNodes nodeCount js).length) &&
    decide ((reconProg nodeCount js (lookupAns js ds)
      (lookupAns (sibNodes nodeCount js) v.path) 1).run (hashOracle cap) =
        some v.binary.root))))

theorem digestTest_sound (v : Lane R) (cap : ℕ) (i : HInput)
    (ok : digestTest v cap i = true) :
    DigestCheck (hashOracle cap) nodeCount v.binary.root (positions i.ix)
      (replayDigests v.hidden v.binary cap i v.claims) v.path := by
  classical
  simp only [digestTest, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2⟩

/-- The scalar endpoint and the two public branch results on a loaded lane. -/
noncomputable def replayTest (v : Lane R) (cap : ℕ) (sys : SystemMeta)
    (params statement : ByteArray) (i : HInput) : Bool := by
  classical
  exact decide (endpoint i) &&
      (decide ((aProgram cap sys (SignedPaymentReductions.concrete params sys)).finish
        ((aProgram cap sys (SignedPaymentReductions.concrete params sys)).run
          ((), statement, v.surrogate.wire v.binary) (Fin.last 2)) = true) &&
      (decide (joint sys ((), statement, v.surrogate.wire v.binary)
        ((aProgram cap sys (SignedPaymentReductions.concrete params sys)).run
          ((), statement, v.surrogate.wire v.binary) (Fin.last 2))
        ((hProgram cap sys (SignedPaymentReductions.concrete params sys)).run
          ((), statement, v.surrogate.wire v.binary) (Fin.last 2)) = true)))

theorem replayTest_sound (v : Lane R) (cap : ℕ) (sys : SystemMeta)
    (params statement : ByteArray) (i : HInput)
    (ok : replayTest v cap sys params statement i = true) :
    endpoint i ∧
    (aProgram cap sys (SignedPaymentReductions.concrete params sys)).finish
      ((aProgram cap sys (SignedPaymentReductions.concrete params sys)).run
        ((), statement, v.surrogate.wire v.binary) (Fin.last 2)) = true ∧
    joint sys ((), statement, v.surrogate.wire v.binary)
      ((aProgram cap sys (SignedPaymentReductions.concrete params sys)).run
        ((), statement, v.surrogate.wire v.binary) (Fin.last 2))
      ((hProgram cap sys (SignedPaymentReductions.concrete params sys)).run
        ((), statement, v.surrogate.wire v.binary) (Fin.last 2)) = true := by
  classical
  unfold replayTest at ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨(decide_eq_true_eq.mp ok.1), (decide_eq_true_eq.mp ok.2.1),
    (decide_eq_true_eq.mp ok.2.2)⟩

noncomputable def shapeTest (v : Lane R) (cap : ℕ) : Bool := by
  classical
  exact decide (56 * 16 ≤ cap) &&
    (decide (∀ j : Fin 34, V2SignedFreshCompletion.flagAt v.binary.rows
      (34 + j.val) = some true) &&
    decide (V2AuthenticatedOpening.path (parsed v.binary) = some v.path))

theorem shapeTest_sound (v : Lane R) (cap : ℕ) (ok : shapeTest v cap = true) :
    56 * 16 ≤ cap ∧
    (∀ j : Fin 34, V2SignedFreshCompletion.flagAt v.binary.rows
      (34 + j.val) = some true) ∧
    V2AuthenticatedOpening.path (parsed v.binary) = some v.path := by
  simpa only [shapeTest, Bool.and_eq_true, decide_eq_true_eq] using ok

def optionTest {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | none => false
  | some x => f x

def option_test_sound {α : Type} (o : Option α) (f : α → Bool)
    (ok : optionTest o f = true) :
    {x : α // o = some x ∧ f x = true} := by
  cases o with
  | none => cases ok
  | some x => exact ⟨x, rfl, ok⟩

/-- Test every public obligation on the surrogate wallet. No private row,
nonce, payload, extracted assignment, or literal is an argument. -/
noncomputable def verify (v : Lane R) (cap : ℕ) (sys : SystemMeta)
    (params statement : ByteArray) : Bool :=
  optionTest (loadH v.surrogate cap sys params statement v.binary)
    (fun i => shapeTest v cap &&
      (replayTest v cap sys params statement i && digestTest v cap i))

theorem verify_as_option (v : Lane R) (cap : ℕ) (sys : SystemMeta)
    (params statement : ByteArray) :
    verify v cap sys params statement =
      optionTest (loadH v.surrogate cap sys params statement v.binary)
        (fun i => shapeTest v cap &&
          (replayTest v cap sys params statement i && digestTest v cap i)) := rfl

/-- A successful public test and the genuine physical selected-column
certificates construct the full lane certificate consumed by `recover`. -/
noncomputable def checked_of_verify (v : Lane R) (cap : ℕ) (sys : SystemMeta)
    (params statement : ByteArray) (ok : verify v cap sys params statement = true)
    (physical : ∀ (i : HInput),
      loadH v.surrogate cap sys params statement v.binary = some i →
      ∀ j : Fin 34, (hj : j.val < v.hidden) →
        Nonempty (SignedPaymentPrivateColumnDecode.PublicColumn R v.binary v.hidden
          v.layout i j hj (v.claims j))) :
    Checked v cap sys params statement := by
  classical
  rw [verify_as_option] at ok
  obtain ⟨i, hload, htests⟩ := option_test_sound
    (loadH v.surrogate cap sys params statement v.binary)
    (fun i => shapeTest v cap &&
      (replayTest v cap sys params statement i && digestTest v cap i)) ok
  simp only [Bool.and_eq_true] at htests
  have hs := shapeTest_sound v cap htests.1
  have hr := replayTest_sound v cap sys params statement i htests.2.1
  have hp : publicReplay v.surrogate cap sys params statement :=
    ⟨i, hload, hr.1, hr.2.1, hr.2.2⟩
  have ho : DigestCheck (hashOracle cap) nodeCount v.binary.root (positions i.ix)
      (replayDigests v.hidden v.binary cap i v.claims) v.path :=
    digestTest_sound v cap i htests.2.2
  exact {
    input := i
    loaded := hload
    replay := hp
    capacity := hs.1
    firstRowTags := hs.2.1
    siblings := hs.2.2
    opening := ho
    column := fun j hj => Classical.choice (physical i hload j hj)
  }

variable {B : ℕ}

/-- Passing lane tests and physical certificates give the ordered native
wallet acceptance used by the fixed-query recovery theorem. -/
theorem accepts_of_verify (R : AggregateNativeScheme.Branch H b m)
    (lanes : Fin B → Lane R) (cap : ℕ) (sys : SystemMeta)
    (params : ByteArray) (statements : Fin B → ByteArray)
    (ok : ∀ j, verify (lanes j) cap sys params (statements j) = true)
    (physical : ∀ j (i : HInput),
      loadH (lanes j).surrogate cap sys params (statements j) (lanes j).binary = some i →
      ∀ z : Fin 34, (hz : z.val < (lanes j).hidden) →
        Nonempty (SignedPaymentPrivateColumnDecode.PublicColumn R (lanes j).binary
          (lanes j).hidden (lanes j).layout i z hz ((lanes j).claims z)))
    (w : GKRClaims.Coordinate H.code.k → GF2_256)
    (hw : AggregateNativeScheme.Literal R w) :
    PairedWalletReplay.accepts
      (aProgram cap sys (SignedPaymentReductions.concrete params sys))
      (hProgram cap sys (SignedPaymentReductions.concrete params sys))
      (joint sys) (fun _ => ()) statements
      (SignedPaymentPrivateColumnKnowledge.packets R lanes w hw) := by
  exact SignedPaymentPrivateColumnKnowledge.checked_accepts R lanes cap params sys statements
    (fun j => checked_of_verify (lanes j) cap sys params (statements j)
      (ok j) (physical j)) w hw

end GordieHowe.Folding.SignedPaymentPrivateColumnPublicReplay
