-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.FieldProof.Part
public import GordieHowe.ProofSystem.FieldProof.NonzeroChallenge
public import GordieHowe.ProofSystem.Program.Transcript.GrantedLoads
public import GordieHoweNative.ProofSystem.FieldProof.OpeningNums

public section

/-!
# The codec of a part of a domain's proof

The transcript side of a part (`FieldProof.Part`) on a masked reduction `M`, computable and
separate from the part's soundness:

* `FieldReaders K`: the challenge readers of a field that a part reads its challenges with, a
  reader of field elements and a reader of nonzero field elements (the terminal challenges of the
  batch's linear terminal and of the single-hand GKR).
* `Part.Codec M`: the bytes its messages need at a field width (`writeBytes`), the write codec of
  every prover message at any budget at least those bytes (`writes`), the challenge reader of
  every verifier message at a field width and field readers (`readers`), the bound on their loads
  (`loadBound`) and their largest stream grant (`grant`), with the two laws: every load within the
  bound, and the largest grant the stated one when the field readers grant nothing.

The combinators follow the parts': two codecs in sequence (`Part.Codec.append`), a list in
sequence (`Part.Codec.ofList`).
-/

namespace GordieHowe.SPBCS

/-- **A reader's load is at most that of `m ≥ 1` of its runs.** -/
theorem CReader.load_le_nsmul {C : Type} (r : CReader C) {m : ℕ} (hm : 1 ≤ m) :
    r.load ≤ r.load.nsmul m :=
  ⟨Nat.le_mul_of_pos_left _ hm, le_rfl⟩

/-- **The sumcheck rounds' loads are at most any bound on the field reader's.** -/
theorem SpecReaders.gkrRounds_allLoads_of {F : Type} {r : CReader F} {L : Load} (h : r.load ≤ L) :
    ∀ m, (SpecReaders.gkrRounds r m).AllLoads (· ≤ L)
  | 0 => SpecReaders.empty_allLoads _
  | m + 1 => SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
      (SpecReaders.append_allLoads (SpecReaders.one_allLoads _ h) (gkrRounds_allLoads_of h m))

end GordieHowe.SPBCS

namespace GordieHowe.FieldProof

open IOP GordieHowe.SPBCS

/-- **The challenge readers of a field**: the reader of a field element and the reader of a
nonzero field element. -/
structure FieldReaders (K : Type) [Field K] where
  /-- The reader of a field element. -/
  elem : CReader K
  /-- The reader of a nonzero field element. -/
  nonzero : CReader (NonzeroCh K)

/-- **Neither reader grants stream bytes.** -/
structure FieldReaders.Ungranted {K : Type} [Field K] (r : FieldReaders K) : Prop where
  /-- The field element reader grants nothing. -/
  elem : r.elem.grant = 0
  /-- The nonzero reader grants nothing. -/
  nonzero : r.nonzero.grant = 0

variable {K ι : Type} [Field K] [Fintype ι] {Pub Wit V : Type} {cells : Wit → ι → K} {nc : ℕ}

/-- **The codec of a part** on the masked reduction `M`: the bytes its messages need at a field
width (`writeBytes`), the codecs of its messages at any budget at least those bytes (`writes`),
its challenge readers at a field width and field readers (`readers`), the bound on the readers'
loads (`loadBound`) and their largest grant at a field width (`grant`), with the laws: every load
within `loadBound`, and with field readers that grant nothing the largest grant `grant`. -/
structure Part.Codec (M : MaskedReduction K ι Pub Wit cells V nc) where
  /-- The bytes the messages need at a field width. -/
  writeBytes : ℕ → ℕ
  /-- The codecs of the messages. -/
  writes : {fb B : ℕ} → SPBCS.Codec.FieldBytes K fb → writeBytes fb ≤ B → SpecWrites M.spec B
  /-- The challenge readers at a field width. -/
  readers : ℕ → FieldReaders K → SpecReaders M.spec
  /-- The bound on the readers' loads. -/
  loadBound : FieldReaders K → Load
  /-- The largest grant at a field width. -/
  grant : ℕ → ℕ
  /-- Every load is at most `loadBound`. -/
  readers_allLoads : ∀ fb r, (readers fb r).AllLoads (· ≤ loadBound r)
  /-- With field readers that grant nothing, the largest grant is `grant`. -/
  maxGrant_readers : ∀ fb {r : FieldReaders K}, r.Ungranted → (readers fb r).maxGrant = grant fb

namespace Part.Codec

/-- **A codec's readers grant nothing** with field readers that grant nothing, when its grant at
the field width is `0` (`maxGrant_readers`). -/
theorem readers_ungranted {M : MaskedReduction K ι Pub Wit cells V nc} (C : Part.Codec M)
    (fb : ℕ) {r : FieldReaders K} (hr : r.Ungranted) (hg : C.grant fb = 0) :
    (C.readers fb r).Ungranted := fun i =>
  Nat.le_zero.1 ((SpecReaders.grant_le_maxGrant _ i).trans_eq ((C.maxGrant_readers fb hr).trans hg))

variable {n₁ n₂ : ℕ} {M₁ : MaskedReduction K ι Pub Wit cells V n₁}
  {M₂ : MaskedReduction K ι Pub Wit cells V n₂}

/-- **Two codecs in sequence** (`MaskedReduction.append`): the larger bytes, the codecs and the
readers of the first followed by the second's, the larger load bound and the larger grant. -/
@[expose] def append (A : Part.Codec M₁) (B : Part.Codec M₂) : Part.Codec (M₁.append M₂) where
  writeBytes fb := max (A.writeBytes fb) (B.writeBytes fb)
  writes FB h := A.writes FB ((le_max_left _ _).trans h) ++ B.writes FB ((le_max_right _ _).trans h)
  readers fb r := A.readers fb r ++ B.readers fb r
  loadBound r := (A.loadBound r).max (B.loadBound r)
  grant fb := max (A.grant fb) (B.grant fb)
  readers_allLoads fb r := SpecReaders.append_allLoads
    ((A.readers_allLoads fb r).mono fun _ h => h.trans (Load.le_max_left _ _))
    ((B.readers_allLoads fb r).mono fun _ h => h.trans (Load.le_max_right _ _))
  maxGrant_readers fb r hr := by
    change (A.readers fb r ++ B.readers fb r).maxGrant = _
    rw [SpecReaders.maxGrant_append, A.maxGrant_readers fb hr, B.maxGrant_readers fb hr]

/-- **A list of codecs in sequence** (`MaskedReduction.ofList`): the largest bytes, every entry's
codecs and readers in order, the largest load bound and the largest grant. -/
@[expose] def ofList {β : Type} {ncOf : β → ℕ}
    {M : (b : β) → MaskedReduction K ι Pub Wit cells V (ncOf b)}
    (C : ∀ b, Part.Codec (M b)) : (l : List β) → Part.Codec (MaskedReduction.ofList M l)
  | [] =>
    { writeBytes := fun _ => 0
      writes := fun _ _ => SpecWrites.ofNone fun i => i.elim0
      readers := fun _ _ i => i.1.elim0
      loadBound := fun _ => ⟨0, 0⟩
      grant := fun _ => 0
      readers_allLoads := fun _ _ i => i.1.elim0
      maxGrant_readers := fun _ _ _ =>
        SpecReaders.Ungranted.maxGrant_eq fun i => i.1.elim0 }
  | b :: l => (C b).append (ofList C l)

variable {β : Type} {ncOf : β → ℕ} {M : (b : β) → MaskedReduction K ι Pub Wit cells V (ncOf b)}
  (C : ∀ b, Part.Codec (M b))

/-- **A list's bytes are within `B`** when every entry's are. -/
theorem ofList_writeBytes_le {fb B : ℕ} (h : ∀ b, (C b).writeBytes fb ≤ B) :
    ∀ l, (ofList C l).writeBytes fb ≤ B
  | [] => Nat.zero_le _
  | b :: l => max_le (h b) (ofList_writeBytes_le h l)

/-- **A list's readers' loads satisfy `good`** when every entry's do. -/
theorem ofList_readers_allLoads (fb : ℕ) (r : FieldReaders K) {good : Load → Prop}
    (h : ∀ b, ((C b).readers fb r).AllLoads good) : ∀ l, ((ofList C l).readers fb r).AllLoads good
  | [] => fun i => i.1.elim0
  | b :: l => SpecReaders.append_allLoads (h b) (ofList_readers_allLoads fb r h l)

/-- **A list's readers' grants and loads satisfy `good`** when every entry's do. -/
theorem ofList_readers_allGranted (fb : ℕ) (r : FieldReaders K) {good : ℕ → Load → Prop}
    (h : ∀ b, ((C b).readers fb r).AllGranted good) :
    ∀ l, ((ofList C l).readers fb r).AllGranted good
  | [] => fun i => i.1.elim0
  | b :: l => SpecReaders.AllGranted.append (h b) (ofList_readers_allGranted fb r h l)

end Part.Codec

end GordieHowe.FieldProof
