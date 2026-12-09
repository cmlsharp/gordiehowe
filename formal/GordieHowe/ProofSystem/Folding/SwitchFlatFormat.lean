-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatReaders
public import GordieHowe.ProofSystem.Folding.SwitchFields
public import GordieHowe.ProofSystem.Folding.SwitchFlatView
public import GordieHowe.ProofSystem.Folding.V2ResponseReplay
public import GordieHowe.SPBCS.Format.FieldCodecs
public import GordieHowe.SPBCS.Format.SpecWrites
public import GordieHowe.SPBCS.Setting

@[expose] public section

/-!
# Byte format of the public recursive code switch

Each parent commitment has one tree. Its leaves are sixteen canonical
field elements in row order, with no length prefix or salt. Sumcheck pairs
and the final disclosed matrix use the ordinary GH array transcript write.
One initial label binds this subprotocol to the surrounding public transcript.
The verifier reconstructs the typed query set from its own byte stream.
-/

namespace GordieHowe.Folding.SwitchFlatFormat

open IOP SPBCS QROM SwitchChain SwitchFlatSchedule
open scoped Classical

/-- The canonical untagged field-array codec for an authenticated column. -/
@[simp] theorem rawFields_length {F : Type} {fb : ℕ} (FB : Codec.FieldBytes F fb)
    (m : ℕ) (v : Fin m → F) : ((V2ResponseReplay.rawFieldArray FB m).ser v).length = m * fb := by
  simp [V2ResponseReplay.rawFieldArray, Codec.mapPartial, Codec.framed]

/-- Final coefficients are written in parent-message order, one consecutive
group of sixteen for each message position. -/
def disclosure {F : Type} {fb : ℕ} (FB : Codec.FieldBytes F fb) (w : ℕ) :
    WriteCodec (Fin w → Fin 16 → F) :=
  (WriteCodec.fieldArray FB (w * 16)).mapEquiv
    (((finProdFinEquiv.arrowCongr (Equiv.refl F)).symm.trans (Equiv.curry _ _ _)).symm)

structure Frame (A : Type) (t k fb : ℕ) (leafType : Fin t → Type) where
  write : WriteCodec (Write A t k)
  leaf : ∀ j, Codec (leafType j)
  leafLength : ∀ j v, ((leaf j).ser v).length = 16 * fb
  trees : t ≤ 1

def tree {F : Type} {fb : ℕ} (FB : Codec.FieldBytes F fb) (k : ℕ) :
    Frame Unit 1 k fb (fun _ => Fin 16 → F) where
  write := (WriteCodec.roots 1 k).mapEquiv (Write.rootsEquiv 1 k)
  leaf _ := V2ResponseReplay.rawFieldArray FB 16
  leafLength _ v := rawFields_length FB 16 v
  trees := le_rfl

def plain {A : Type} (W : WriteCodec A) (k fb : ℕ) :
    Frame A 0 k fb (MessageShape.plain A).Leaf where
  write := W.mapEquiv (Write.nonOracleEquiv A k)
  leaf j := j.elim0
  leafLength j := j.elim0
  trees := by decide

variable {K : Type} [Field K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) {fb : ℕ} (FB : Codec.FieldBytes K fb)

def plainWrite (FB : Codec.FieldBytes K fb) (i : (spec state d sh).MessageIdx) (hr : i.1.val ≠ 0)
    (hs : stageOf d i.1 < d)
    (hfinal : slotOf d i.1 = 9 → stageOf d i.1 + 1 = d) :
    WriteCodec ((spec state d sh).Type i.1) := by
  have hn : i.1 ≠ 0 := fun h => hr (congrArg Fin.val h)
  by_cases h9 : slotOf d i.1 = 9
  · have ht : (spec state d sh).Type i.1 = SwitchLink.Message K sh.finalK 16 := by
      simp [spec, hn, hs, h9, hfinal h9]
    exact (disclosure FB sh.finalK).mapEquiv (Equiv.cast ht)
  · have hp := i.2
    have hno : ¬(slotOf d i.1 = 0 ∨ slotOf d i.1 = 2 ∨ slotOf d i.1 = 4 ∨
        slotOf d i.1 = 6 ∨ slotOf d i.1 = 8 ∨ slotOf d i.1 = 10) := by
      intro hc
      simp [spec, hn, hc] at hp
    have hb : slotOf d i.1 < 11 := Nat.mod_lt _ (by decide)
    have hpairs : slotOf d i.1 = 1 ∨ slotOf d i.1 = 3 ∨
        slotOf d i.1 = 5 ∨ slotOf d i.1 = 7 := by omega
    have ht : (spec state d sh).Type i.1 = (K × K) := by
      rcases hpairs with h | h | h | h <;> simp [spec, hn, hs, h]
    exact (WriteCodec.pairArray FB).mapEquiv (Equiv.cast ht)

abbrev ShapeFrame {M : Type} (S : MessageShape M) (k fb : ℕ) :=
  Frame S.NonOracle S.nTrees k fb S.Leaf

noncomputable def frame (FB : Codec.FieldBytes K fb) (k : ℕ) (i : (spec state d sh).MessageIdx) :
    ShapeFrame (messageShape state d sh i) k fb := by
  unfold messageShape
  by_cases hr : i.1.val = 0
  · simp only [hr, ↓reduceDIte]
    exact tree FB k
  have hs := stageOf_lt d i.1 hr
  simp only [hr, hs, ↓reduceDIte]
  by_cases h9 : slotOf d i.1 = 9
  · simp only [h9, ↓reduceDIte]
    split
    next hinner => exact tree FB k
    next hinner => exact plain (plainWrite state d sh FB i hr hs (fun _ => not_not.mp hinner)) k fb
  · simp only [h9, ↓reduceDIte]
    exact plain (plainWrite state d sh FB i hr hs (fun h => (h9 h).elim)) k fb

noncomputable def bound (k : ℕ) : ℕ :=
  Finset.univ.sup fun i => (frame state d sh FB k i).write.B

def layout : SiteLayout (Merges.none term) where
  sites := []
  nodup := .nil
  mem_sites s := s.elim
  code s := s.elim
  code_append_inj {s} := s.elim

private theorem observerLength (o : (Merges.none term).Obs) :
    (MergeBytes.label layout o).length = 1 := by
  cases o with
  | leaf p => cases p; rfl
  | sink s => exact s.elim

def emptyStatement : Codec PUnit where
  ser _ := []
  parse s := some (PUnit.unit, s)
  parse_ser _ _ := rfl
  ser_parse h := by cases h; rfl

/-- The binary and odd switches have distinct literal transcript tags even
when they use the same public context digest. -/
noncomputable def role (K : Type) [Field K] : Byte := by
  classical
  exact if (2 : K) = 0 then 1 else 0

theorem role_binary : role GF2_256 = 1 := by
  have hz : (2 : GF2_256) = 0 := by exact_mod_cast (CharP.cast_eq_zero GF2_256 2)
  simp [role, hz]

theorem role_odd : role GoldilocksExt4 = 0 := by
  have hz : (2 : GoldilocksExt4) ≠ 0 :=
    goldilocksExt4_natCast_ne_zero (a := 2) (by decide) (by rw [pGold_eq]; decide)
  simp [role, hz]

def label (fieldRole : Byte) (context : Digest 32) : List Byte :=
  TranscriptEncoding.labelBytes
    ("GH-switch-v1".toUTF8.data.toList.map fun b => (⟨b.toNat, b.toNat_lt⟩ : Byte)) ++
    [fieldRole] ++ (Codec.bstr 32).ser context

variable [Fintype K]

noncomputable def maxInput (k : ℕ) (context : Digest 32) : ℕ :=
  max (16 * fb) ((label (role K) context).length + 1 +
    (∑ _ : term.Leaf, (11*d + 1)) * max (bound state d sh FB k) (9 + k))

/-- Concrete unmasked classical format. `e` is the byte grant after the
digest prefix; a reader can reject an insufficient grant. -/
noncomputable def setting (FB : Codec.FieldBytes K fb)
    (check : FullTr (fun _ : PUnit => spec state d sh) term → Bool)
    (field : CReader K) (context : Digest 32) (k e : ℕ) :
    Setting (SwitchFlatView.modelOfCheck state d sh check) (Merges.none term) k where
  k := k
  kN := 0
  kS := 0
  L := maxInput state d sh FB k context
  e := e
  kMin_le_k := le_rfl
  label := label (role K) context
  stmt := emptyStatement
  layout := layout
  write _ i := (frame state d sh FB k i).write
  leaf _ i := (frame state d sh FB k i).leaf
  leaf_fit _ i j v := (le_of_eq ((frame state d sh FB k i).leafLength j v)).trans
    (le_max_left _ _)
  nd := 1
  one_le_nd := le_rfl
  nTrees_le _ i := (frame state d sh FB k i).trees
  B := bound state d sh FB k
  write_B_le _ i := Finset.le_sup (f := fun j => (frame state d sh FB k j).write.B)
    (Finset.mem_univ i)
  fits x o := by
    rw [observerLength, Merges.nJ_none, Nat.zero_mul, Nat.add_zero]
    simp only [TranscriptEncoding.saltedCodec, TranscriptEncoding.saltBytes, ↓reduceIte,
      emptyStatement, List.append_nil]
    exact Nat.le_max_right (16 * fb) _
  sampler _ i := SwitchFlatReaders.sampler state d sh field k e i

/-- A constructive preimage for every sampler in this byte setting. -/
noncomputable def preimages
    (check : FullTr (fun _ : PUnit => spec state d sh) term → Bool)
    (field : CReader K) (context : Digest 32) (k e : ℕ) :
    (setting state d sh FB check field context k e).model.Preimages :=
  fun c => SwitchFlatReaders.preimage state d sh field k e c.idx

end GordieHowe.Folding.SwitchFlatFormat
