-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletCryptoPacket
public import GordieHowe.ProofSystem.Folding.V2WalletXofCircuit
public import Mathlib.Data.Fin.Tuple.Take

@[expose] public section

/-! Native cSHAKE prefix consistency through finite rejection-sampling readers. -/

namespace GordieHowe.Folding.V2WalletCryptoPrefix

open GordieHowe.QROM GordieHowe.SPBCS

theorem run_append_of_some {α : Type} (R : Reader α)
    (s t : List Byte) (a : α) (rest : List Byte)
    (h : R.run s = some (a, rest)) :
    R.run (s ++ t) = some (a, rest ++ t) := by
  induction R generalizing s with
  | done v =>
    simp only [Reader.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | fail => simp [Reader.run] at h
  | read f ih =>
    cases s with
    | nil => simp [Reader.run] at h
    | cons b s =>
      simp only [Reader.run] at h
      simpa only [List.cons_append, Reader.run] using ih b s h

theorem run_success_prefix {α : Type} (R : Reader α)
    (s : List Byte) (a : α) (rest : List Byte)
    (h : R.run s = some (a, rest)) :
    ∃ pre, s = pre ++ rest ∧ R.run pre = some (a, []) := by
  induction R generalizing s with
  | done v =>
    simp only [Reader.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl⟩
  | fail => simp [Reader.run] at h
  | read f ih =>
    cases s with
    | nil => simp [Reader.run] at h
    | cons b s =>
      simp only [Reader.run] at h
      obtain ⟨pre, hs, hr⟩ := ih b s h
      exact ⟨b :: pre, by simp [hs], by simpa only [Reader.run] using hr⟩

theorem sampleOf_success_prefix {α : Type} (R : Reader α)
    {N : ℕ} (s : Fin N → Byte) (a : α)
    (h : R.sampleOf s = some a) :
    ∃ n, ∃ hn : n ≤ N, R.sampleOf (Fin.take n hn s) = some a := by
  unfold Reader.sampleOf at h
  cases hr : R.run (List.ofFn s) with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨v, rest⟩ := p
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst v
    obtain ⟨pre, hs, hpre⟩ := run_success_prefix R _ a rest hr
    let n := pre.length
    have hn : n ≤ N := by
      have hh := congrArg List.length hs
      simp only [List.length_ofFn, List.length_append] at hh
      dsimp [n]
      omega
    refine ⟨n, hn, ?_⟩
    simp only [Reader.sampleOf, Fin.ofFn_take_eq_take_ofFn]
    have htake : (List.ofFn s).take n = pre := by
      rw [hs]
      simp [n]
    rw [htake, hpre]
    rfl

theorem sampleOf_extend_of_some {α : Type} (R : Reader α)
    {n N : ℕ} (hn : n ≤ N) (short : Fin n → Byte)
    (full : Fin N → Byte) (hprefix : ∀ i, short i = full (Fin.castLE hn i))
    (a : α) (h : R.sampleOf short = some a) :
    R.sampleOf full = some a := by
  have hlist : List.ofFn short = (List.ofFn full).take n := by
    rw [← Fin.ofFn_take_eq_take_ofFn hn full]
    congr 1
    funext i
    exact hprefix i
  have hrun : ∃ rest, R.run (List.ofFn short) = some (a, rest) := by
    unfold Reader.sampleOf at h
    cases hr : R.run (List.ofFn short) with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨v, rest⟩ := p
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst v
      exact ⟨rest, rfl⟩
  obtain ⟨rest, hr⟩ := hrun
  have hfull := run_append_of_some R (List.ofFn short)
    ((List.ofFn full).drop n) a rest hr
  rw [hlist, List.take_append_drop] at hfull
  simpa only [Reader.sampleOf, hfull, Option.map_some] using rfl

theorem run_limit_append {α : Type} (R : Reader α)
    (n : ℕ) (s t : List Byte) (hs : s.length = n) :
    ((R.limit n).run (s ++ t)).map Prod.fst =
      ((R.limit n).run s).map Prod.fst := by
  induction n generalizing R s with
  | zero =>
    have he : s = [] := List.length_eq_zero_iff.mp hs
    subst s
    cases R <;> rfl
  | succ n ih =>
    cases s with
    | nil => simp at hs
    | cons b s =>
      have hs' : s.length = n := by simpa using hs
      cases R with
      | done v => rfl
      | fail => rfl
      | read f =>
        simpa only [Reader.limit, Reader.run, List.cons_append] using ih (f b) s hs'

theorem sampleOf_limit_prefix {α : Type} (R : Reader α)
    {n N : ℕ} (hn : n ≤ N) (short : Fin n → Byte)
    (full : Fin N → Byte) (hprefix : ∀ i, short i = full (Fin.castLE hn i)) :
    (R.limit n).sampleOf full = (R.limit n).sampleOf short := by
  have hlist : List.ofFn short = (List.ofFn full).take n := by
    rw [← Fin.ofFn_take_eq_take_ofFn hn full]
    congr 1
    funext i
    exact hprefix i
  simp only [Reader.sampleOf]
  conv_lhs => rw [← List.take_append_drop n (List.ofFn full)]
  rw [← hlist]
  exact run_limit_append R n (List.ofFn short) ((List.ofFn full).drop n)
    (by simp)

/-- A successful shorter native wallet XOF reader returns the same value
on a larger granted stream, including all rejection-sampling branches. -/
theorem wallet_sample_success {α : Type} (R : Reader α)
    {n N : ℕ} (hn : n ≤ N) (key : Digest 32)
    (salt : FiatShamirSalt 32) (a : α)
    (h : R.sampleOf (V2WalletHash.fsXof (m := n) key salt) = some a) :
    R.sampleOf (V2WalletHash.fsXof (m := N) key salt) = some a := by
  exact sampleOf_extend_of_some R hn _ _
    (fun i => V2WalletXofCircuit.fsXof_prefix key salt hn i) a h

/-- A reader limited to the observed `n` bytes has exactly the same result,
including `none`, on the full native XOF grant. -/
theorem wallet_sample_limit {α : Type} (R : Reader α)
    {n N : ℕ} (hn : n ≤ N) (key : Digest 32)
    (salt : FiatShamirSalt 32) :
    (R.limit n).sampleOf (V2WalletHash.fsXof (m := N) key salt) =
      (R.limit n).sampleOf (V2WalletHash.fsXof (m := n) key salt) := by
  exact sampleOf_limit_prefix R hn _ _
    (fun i => V2WalletXofCircuit.fsXof_prefix key salt hn i)

/-- Every successful full-grant read has a finite consumed prefix. Its size
can be charged `1 + ceil(n/136)` Keccak permutations for `n > 0`, including
the two wallet absorb permutations. -/
theorem wallet_success_has_prefix {α : Type} (R : Reader α)
    {N : ℕ} (key : Digest 32) (salt : FiatShamirSalt 32)
    (a : α)
    (h : R.sampleOf (V2WalletHash.fsXof (m := N) key salt) = some a) :
    ∃ n, ∃ hn : n ≤ N,
      R.sampleOf (V2WalletHash.fsXof (m := n) key salt) = some a ∧
      V2CSHAKEFixed.permutationCount n =
        if n = 0 then 2 else 1 + n ⌈/⌉ 136 := by
  obtain ⟨n, hn, hs⟩ := sampleOf_success_prefix R _ a h
  refine ⟨n, hn, ?_, V2CSHAKEFixed.permutationCount_eq_ceilDiv n⟩
  have hp : Fin.take n hn (V2WalletHash.fsXof (m := N) key salt) =
      V2WalletHash.fsXof (m := n) key salt := by
    funext i
    exact (V2WalletXofCircuit.fsXof_prefix key salt hn i).symm
  rw [← hp]
  exact hs

/-- A short `none` from an unbounded reader can mean input exhaustion;
the same reader can succeed after another byte. `wallet_sample_limit` is the
result-preserving statement for bounded failure semantics. -/
theorem unbounded_failure_can_extend :
    (Reader.read (fun _ : Byte => Reader.done ()) : Reader Unit).sampleOf
      (fun i : Fin 0 => i.elim0) = none ∧
    (Reader.read (fun _ : Byte => Reader.done ()) : Reader Unit).sampleOf
      (fun _ : Fin 1 => (0 : Byte)) = some () := by
  decide

end GordieHowe.Folding.V2WalletCryptoPrefix
