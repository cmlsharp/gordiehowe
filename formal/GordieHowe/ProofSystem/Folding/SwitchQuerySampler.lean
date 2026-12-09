-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AdaptiveSwitchProtocol
public import GordieHowe.SPBCS.Sampler.ChallengeReader

@[expose] public section

/-!
# Exact-size parent queries from the native Fisher--Yates reader

The verifier samples an ordered injection using bounded rejection sampling.
It then authenticates the set of selected columns in their canonical order.
All sets of the specified size have equally many orders. The preimage reader
must recover that discarded order, as well as the original stream for the
ordered injection.
-/

namespace GordieHowe.Folding.SwitchQuerySampler

open SPBCS Finset
open scoped Classical

/-- Fixed-size subsets of an explicit parent domain. -/
abbrev SubsetOf (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def positions {n k : ℕ} (y : Fin k ↪ Fin n) : SubsetOf n k :=
  ⟨univ.map y, by simp⟩

def columns {n k : ℕ} (s : SubsetOf n k) : Fin k ↪ Fin n :=
  (s.val.orderIsoOfFin s.property).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem positions_after_order {n k : ℕ} (s : SubsetOf n k) (order : Fin k ↪ Fin k) :
    positions (order.trans (columns s)) = s := by
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (s.val.orderIsoOfFin s.property (order i)).property
  · intro hx
    let i := (s.val.orderIsoOfFin s.property).symm ⟨x,hx⟩
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective order.injective i
    apply mem_map.mpr
    refine ⟨a, mem_univ _, ?_⟩
    change ((s.val.orderIsoOfFin s.property) (order a)).val = x
    rw [ha]
    exact congrArg Subtype.val ((s.val.orderIsoOfFin s.property).apply_symm_apply ⟨x,hx⟩)

def member {n k : ℕ} (s : SubsetOf n k) (y : {y : Fin k ↪ Fin n // positions y = s})
    (i : Fin k) : ↥s.val :=
  ⟨y.val i, (congrArg (fun t : SubsetOf n k => y.val i ∈ t.val) y.property).mp
    (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩

def orderOf {n k : ℕ} (s : SubsetOf n k) (y : {y : Fin k ↪ Fin n // positions y = s}) :
    Fin k ↪ Fin k where
  toFun i := (s.val.orderIsoOfFin s.property).symm (member s y i)
  inj' := by
    intro i j h
    exact y.val.injective (congrArg Subtype.val ((s.val.orderIsoOfFin s.property).symm.injective h))

/-- The orderings in every fiber are exactly the permutations of k items. -/
def orders {n k : ℕ} (s : SubsetOf n k) :
    (Fin k ↪ Fin k) ≃ {y : Fin k ↪ Fin n // positions y = s} where
  toFun v := ⟨v.trans (columns s), positions_after_order s v⟩
  invFun := orderOf s
  left_inv v := by
    apply DFunLike.ext
    intro i
    exact (s.val.orderIsoOfFin s.property).symm_apply_apply (v i)
  right_inv y := by
    apply Subtype.ext
    apply DFunLike.ext
    intro i
    exact congrArg Subtype.val ((s.val.orderIsoOfFin s.property).apply_symm_apply (member s y i))

/-- The forward direction computes just the set and its optional ordering.
An unordered challenge uses only the first projection. -/
def ordered {n k : ℕ} : (Fin k ↪ Fin n) ≃ SubsetOf n k × (Fin k ↪ Fin k) :=
  (Equiv.sigmaFiberEquiv positions).symm.trans (Equiv.sigmaEquivProdOfEquiv (fun s => (orders s).symm))

theorem ordered_fst {n k : ℕ} (y : Fin k ↪ Fin n) : (ordered y).1 = positions y := rfl

/-- Mixed-radix indexing gives one explicit rank for every possible order.
The inverse uses division and remainder at each of the k positions. -/
def digits : (k : ℕ) → (f : Fin k → ℕ) →
    ((i : Fin k) → Fin (f i)) ≃ Fin (∏ i, f i)
  | 0, f => (Equiv.ofUnique ((i : Fin 0) → Fin (f i)) (Fin 1)).trans (finCongr (by simp))
  | k+1, f =>
    (Fin.consEquiv (fun i => Fin (f i))).symm.trans
      ((Equiv.prodCongr (Equiv.refl _) (digits k (fun i => f i.succ))).trans
        (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ f).symm)))

def indexOrders (k : ℕ) : (Fin k ↪ Fin k) ≃ Fin (∏ i : Fin k, (k-i.val)) :=
  FisherYates.equiv.symm.trans (digits k _)

variable {C D : Type} [Fintype C] [Fintype D] {d : ℕ}

/-- All ordered streams over a pair whose first component is specified.
The discarded second component has an explicit finite ranking. -/
def forgetUnrank {R : Reader (C × D)} (U : R.Unrank) (index : D ≃ Fin d) :
    (R.map Prod.fst).Unrank where
  cnt j := d * U.cnt j
  path j c i := if hi : i < d * U.cnt j then
    let t := (finProdFinEquiv (m := d) (n := U.cnt j)).symm ⟨i,hi⟩
    U.path j (c, index.symm t.1) t.2.val else []
  length_path j c i hi := by
    simp only [hi, ↓reduceDIte]
    exact U.length_path _ _ _ (Fin.isLt _)
  run_path j c i rest hi := by
    simp only [hi, ↓reduceDIte, Reader.run_map, U.run_path _ _ _ _ (Fin.isLt _), Option.map_some]
  path_inj j c i i' hi hi' hp := by
    let a := (finProdFinEquiv (m := d) (n := U.cnt j)).symm ⟨i,hi⟩
    let b := (finProdFinEquiv (m := d) (n := U.cnt j)).symm ⟨i',hi'⟩
    simp only [hi, hi', ↓reduceDIte] at hp
    change U.path j (c, index.symm a.1) a.2 = U.path j (c, index.symm b.1) b.2 at hp
    have hr₁ := U.run_path j (c,index.symm a.1) a.2 [] a.2.isLt
    have hr₂ := U.run_path j (c,index.symm b.1) b.2 [] b.2.isLt
    rw [hp, hr₂] at hr₁
    have hd := congrArg (fun z : (C × D) × List QROM.Byte => z.1.2) (Option.some.inj hr₁)
    have hab : a.1 = b.1 := (index.symm.injective hd).symm
    rw [← hab] at hp
    have hl := U.path_inj j (c,index.symm a.1) _ _ a.2.isLt b.2.isLt hp
    have he := (finProdFinEquiv (m := d) (n := U.cnt j)).symm.injective
      (show a = b from Prod.ext hab (Fin.ext hl))
    exact congrArg Fin.val he
  exact_eq j c := by
    classical
    rw [Reader.exact_map, Fintype.sum_prod_type]
    simp [U.exact_eq, Fintype.card_congr index, Finset.sum_ite_eq']

def forget (r : CReader (C × D)) (index : D ≃ Fin d) : CReader C where
  R t := (r.R t).map Prod.fst
  uniform t := by
    intro j a b
    exact ((forgetUnrank (r.unrank t) index).exact_eq j a).trans
      ((forgetUnrank (r.unrank t) index).exact_eq j b).symm
  load := r.load
  pgf_le hz hzb t := by rw [Reader.pgf_map]; exact r.pgf_le hz hzb t
  pfail_le t := by rw [Reader.pfail_map]; exact r.pfail_le t
  unrank t := forgetUnrank (r.unrank t) index
  default := r.default.1
  grant := r.grant

/-- The native ordered draw with its order erased. The preimage sampler
and load apply to any supported query count, including the wider profile. -/
noncomputable def subsetReader (n k : ℕ) (hk : k ≤ n) : CReader (SubsetOf n k) :=
  forget ((CReader.choose n k hk).map ordered) (indexOrders _)

noncomputable abbrev reader (n : ℕ) : CReader (AdaptiveSwitchProtocol.Query n) :=
  subsetReader n (min 178 n) (min_le_right _ _)

theorem reader_load (n : ℕ) : (reader n).load = ⟨min 178 n * 1, Rejection.byteLen n⟩ := rfl

theorem reader_run (n t : ℕ) (bs : List QROM.Byte) :
    ((reader n).R t).run bs =
      (((CReader.choose n (min 178 n) (min_le_right _ _)).R t).run bs).map
        (fun p => (positions p.1, p.2)) := by
  simp only [reader, subsetReader, forget, CReader.map, Reader.run_map, Option.map_map]
  rfl

end GordieHowe.Folding.SwitchQuerySampler
