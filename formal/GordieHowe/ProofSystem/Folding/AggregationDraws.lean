-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationContext
public import GordieHowe.ProofSystem.Folding.WalletPairGame
public import GordieHowe.ProofSystem.Program.Transcript.FieldReaders

@[expose] public section

/-!
# The common projection challenge and cross-field count message

One native reader draws the binary reconciliation point followed by the
odd and binary vectors of lane coordinates. The prover answers after that
draw with 256 unsigned little-endian counts. Each integer is checked
against the number of committed bits and its original four bytes.
-/

namespace GordieHowe.Folding.AggregationDraws

open QROM SPBCS WalletBitEquality WalletBlockReader WalletPairGame
open scoped Classical ENNReal NNReal

def reader (b : ℕ) : CReader (Coins b) :=
  CReader.gf2_256.prod ((CReader.pi b CReader.goldilocksExt4).prod (CReader.pi b CReader.gf2_256))

noncomputable def sampler (b grant : ℕ) : Sampler 32 grant (Coins b) :=
  Sampler.ofReader (((reader b).R (32+grant)).limit (32+grant))
    (((reader b).uniform' _).limit _) (reader b).default

noncomputable def preimage (b grant : ℕ) : (sampler b grant).Preimage :=
  Sampler.Preimage.ofUnrank _ (((reader b).unrank (32+grant)).limit (32+grant))

def words {m : ℕ} (s : Counts m) : Fin 256 → Fin 4 → Byte := fun t => lengthDigits 4 (s t).val

def readCounts (m : ℕ) (w : Fin 256 → Fin 4 → Byte) : Option (Counts m) :=
  if h : ∀ i, magnitude (w i) ≤ m * 256 ∧ lengthDigits 4 (magnitude (w i)) = w i then
    some fun i => ⟨magnitude (w i),Nat.lt_succ_of_le (h i).1⟩ else none

theorem read_words {m : ℕ} (fits : m*256 < 2^32) (s : Counts m) : readCounts m (words s) = some s := by
  have he (i : Fin 256) : magnitude (words s i) = (s i).val := by
    rw [words,read_digits,show 256^4 = 2^32 by norm_num,Nat.mod_eq_of_lt]
    exact (Nat.le_of_lt_succ (s i).isLt).trans_lt fits
  have hg : ∀ i, magnitude (words s i) ≤ m * 256 ∧ lengthDigits 4 (magnitude (words s i)) = words s i := by
    intro i
    rw [he]
    exact ⟨Nat.le_of_lt_succ (s i).isLt,rfl⟩
  unfold readCounts
  rw [dite_eq_left hg]
  exact congrArg some (funext fun i => Fin.ext (he i))

theorem words_read {m : ℕ} {s : Counts m} {w : Fin 256 → Fin 4 → Byte} (h : readCounts m w = some s) :
    words s = w := by
  unfold readCounts at h
  split at h
  next hg =>
    obtain rfl := Option.some.inj h
    exact funext fun i => (hg i).2
  next => contradiction

def countCodec {m : ℕ} (fits : m*256 < 2^32) : Codec (Counts m) :=
  ((Codec.framed [] (256*4)).mapEquiv (Codec.chunks 256 4).symm).mapPartial words (readCounts m)
    (read_words fits) words_read

theorem count_length {m : ℕ} (fits : m*256 < 2^32) (s : Counts m) :
    ((countCodec fits).ser s).length = 1024 :=
  Codec.length_ser_framed [] (256*4) _

/-- The bad prefix event already quantifies over every possible subsequent
count message, so it can be localized at the single projection draw. -/
theorem prefix_probability {b m : ℕ} {OA : SwitchChain.Oracle GoldilocksExt4} {OH : SwitchChain.Oracle GF2_256}
    (P : Pair OA OH b m) (size : m*256 < pGold) (hn : ¬P.Literal) :
    IOP.probUniform (Coins b) (fun c => ∃ s, P.Good c s) ≤ Pair.challengeError b m := by
  let witness (c : Coins b) : Counts m := if h : ∃ s, P.Good c s then h.choose else fun _ => 0
  have hf (c : Coins b) (h : ∃ s, P.Good c s) : P.Good c (witness c) := by
    simpa only [witness,dite_eq_left h] using h.choose_spec
  exact (IOP.probUniform_mono hf).trans (P.good_probability size witness hn)

end GordieHowe.Folding.AggregationDraws
