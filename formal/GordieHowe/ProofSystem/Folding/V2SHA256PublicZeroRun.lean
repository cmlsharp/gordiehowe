-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireLengthSchedule
public import GordieHowe.ProofSystem.Folding.V2SHA256Midstate

@[expose] public section

/-! A public SHA midstate skips the signed wallet's long, fixed zero run. -/

namespace GordieHowe.Folding.V2SHA256PublicZeroRun

open V2WalletHash GordieHowe.QROM GordieHowe.SPBCS.Enc V2SHA256Midstate
open V2WalletWireLengthSchedule
open V2WalletWireNativeTranscript
open V2WalletWireSystem

/-- The public transition for one all-zero SHA input block. -/
def zeroWords : Fin 16 → UInt32 := fun _ => 0

def skipZero : ℕ → SHA256.State → SHA256.State
  | 0, s => s
  | n + 1, s => SHA256.compress (skipZero n s) zeroWords

theorem skipZero_succ (n : ℕ) (s : SHA256.State) :
    skipZero (n + 1) s = SHA256.compress (skipZero n s) zeroWords := rfl

theorem skipZero_add (m n : ℕ) (s : SHA256.State) :
    skipZero (m + n) s = skipZero n (skipZero m s) := by
  induction n with
  | zero => simp [skipZero]
  | succ n ih =>
    rw [Nat.add_succ, skipZero_succ, ih, skipZero_succ]

/-- An explicit byte-level certificate that the selected full blocks are zero. -/
def ZeroBlocks (p : Array Byte) (start count : ℕ) : Prop :=
  start + count ≤ p.size / 64 ∧
    ∀ b : Fin count, ∀ (hb : start + b.val < p.size / 64), ∀ i : Fin 16,
      SHA256.wordAt p ⟨start + b.val, hb⟩ i = 0

theorem state_after_zero (p : Array Byte) (start count : ℕ)
    (h : ZeroBlocks p start count) :
    prefixState p (start + count) =
      skipZero count (prefixState p start) := by
  induction count with
  | zero => simp [skipZero]
  | succ count ih =>
    have hb : start + count < p.size / 64 := by
      have := h.1
      omega
    rw [Nat.add_succ, prefixState_succ p (start + count) hb]
    have hprev : ZeroBlocks p start count := by
      constructor
      · omega
      · intro b hb' i
        exact h.2 (Fin.castLE (Nat.le_succ count) b) hb' i
    have hz := h.2 (Fin.last count)
    have hstep : step p (prefixState p (start + count))
        ⟨start + count, hb⟩ =
        SHA256.compress (prefixState p (start + count)) zeroWords := by
      simp only [step]
      congr 1
      funext i
      exact hz hb i
    rw [hstep]
    rw [ih hprev, skipZero_succ]

/-- The suffix includes the original remaining message bytes and the exact
FIPS close padding. It is evaluated from the state after the skipped blocks. -/
theorem digest_after_zero (msg : List Byte) (start count : ℕ)
    (hzero : ZeroBlocks (SHA256.pad msg).toArray start count) :
    SHA256.digest msg =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad msg).toArray (start + count)
          (skipZero count (prefixState (SHA256.pad msg).toArray start))) := by
  rw [digest_from_midstate msg (start + count), state_after_zero _ _ _ hzero]

/-- The published checkpoint is determined by the committed prefix. The
verifier must check this equality at the cut; equality of final digests alone
would require a separate collision-resistance assumption. -/
theorem checkpoint_unique (p : Array Byte) (start : ℕ) :
    ∃! s : SHA256.State, s = prefixState p start :=
  ⟨prefixState p start, rfl, fun _s hs => hs⟩

/-- Eight published 32-bit words bind exactly one SHA chaining state. -/
theorem stateWord_injective (s t : SHA256.State)
    (h : ∀ i : Fin 8, V2SHA256RoundGates.stateWord s i =
      V2SHA256RoundGates.stateWord t i) : s = t := by
  cases s with
  | mk a b c d e f g h₀ =>
    cases t with
    | mk a' b' c' d' e' f' g' h' =>
      have ha := h 0
      have hb := h 1
      have hc := h 2
      have hd := h 3
      have he := h 4
      have hf := h 5
      have hg := h 6
      have hh := h 7
      simp [V2SHA256RoundGates.stateWord] at ha hb hc hd he hf hg hh
      cases ha; cases hb; cases hc; cases hd
      cases he; cases hf; cases hg; cases hh
      rfl

theorem checkpoint_words_iff (p : Array Byte) (start : ℕ)
    (publicState : SHA256.State) :
    (∀ i : Fin 8, V2SHA256RoundGates.stateWord publicState i =
      V2SHA256RoundGates.stateWord (prefixState p start) i) ↔
      publicState = prefixState p start := by
  constructor
  · exact stateWord_injective _ _
  · intro h
    subst publicState
    intro i
    rfl

theorem digest_from_checked_checkpoint (msg : List Byte) (start count : ℕ)
    (publicState : SHA256.State)
    (hcheckpoint : publicState = prefixState (SHA256.pad msg).toArray start)
    (hzero : ZeroBlocks (SHA256.pad msg).toArray start count) :
    SHA256.digest msg =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad msg).toArray (start + count)
          (skipZero count publicState)) := by
  rw [hcheckpoint]
  exact digest_after_zero msg start count hzero

/-- The two native signed first-GKR branches expose 64 bytes total: one
eight-word (32-byte) checkpoint per branch. -/
theorem signed_shortcut_sizes :
    4266 * 64 = 273024 ∧ 1061 * 64 = 67904 ∧
    51 + 273024 + 62 = 273137 ∧
    57 + 67904 + 35 = 67996 ∧
    8 * 4 * 2 = 64 := by decide

def firstHeader (q : ℕ) (prior : List Byte) : List Byte :=
  prior ++ [tagFieldElem] ++ List.replicate 16 0 ++
    [tagBstr] ++ le64 q

theorem firstGkrInput_split (q priorLen lead count tail : ℕ)
    (prior : List Byte) (_hprior : prior.length = priorLen)
    (_hstart : priorLen + 26 + lead = 64 * 401)
    (hsize : q = lead + 64 * count + tail) :
    firstGkrInput q prior =
      (firstHeader q prior ++ List.replicate lead 0) ++
        List.replicate (64 * count) 0 ++ List.replicate tail 0 := by
  have hrep : (List.replicate q (0 : Byte)) =
      List.replicate lead 0 ++ List.replicate (64 * count) 0 ++
        List.replicate tail 0 := by
    rw [hsize, List.replicate_add, List.replicate_add]
  simp only [firstGkrInput, bstrWrite, firstHeader, List.length_replicate]
  rw [hrep]
  simp only [List.append_assoc, List.singleton_append]

theorem a_firstGkrInput_split (prior : List Byte) (h : prior.length = 25587) :
    firstGkrInput 273137 prior =
      (firstHeader 273137 prior ++ List.replicate 51 0) ++
        List.replicate (64 * 4266) 0 ++ List.replicate 62 0 := by
  exact firstGkrInput_split 273137 25587 51 4266 62 prior h (by decide) (by decide)

theorem h_firstGkrInput_split (prior : List Byte) (h : prior.length = 25581) :
    firstGkrInput 67996 prior =
      (firstHeader 67996 prior ++ List.replicate 57 0) ++
        List.replicate (64 * 1061) 0 ++ List.replicate 35 0 := by
  exact firstGkrInput_split 67996 25581 57 1061 35 prior h (by decide) (by decide)

theorem zeroBlocks_of_segment (pre post : List Byte) (start count : ℕ)
    (hpre : pre.length = 64 * start)
    (hdiv : (pre ++ List.replicate (64 * count) (0 : Byte) ++ post).length % 64 = 0) :
    ZeroBlocks (pre ++ List.replicate (64 * count) 0 ++ post).toArray start count := by
  let p := pre ++ List.replicate (64 * count) (0 : Byte) ++ post
  have hlen : p.length = 64 * start + 64 * count + post.length := by
    simp only [p, List.length_append, List.length_replicate, hpre]
  have hbound : start + count ≤ p.toArray.size / 64 := by
    simp only [List.size_toArray]
    omega
  constructor
  · exact hbound
  · intro b hb i
    change SHA256.wordAt p.toArray ⟨start + b.val, hb⟩ i = 0
    have hbyte (k : Fin 4) :
        p.toArray[64 * (start + b.val) + 4 * i.val + k.val]'(by
          have := hb; simp only [List.size_toArray] at this; omega) = 0 := by
      have hindex : 64 * (start + b.val) + 4 * i.val + k.val =
          pre.length + (64 * b.val + 4 * i.val + k.val) := by omega
      have hoff : 64 * b.val + 4 * i.val + k.val < 64 * count := by
        have := b.isLt
        have := i.isLt
        have := k.isLt
        omega
      have hpindex : 64 * (start + b.val) + 4 * i.val + k.val < p.length := by
        rw [hindex, hpre]
        omega
      rw [List.getElem_toArray]
      rw [← List.getD_eq_getElem (l := p) (d := (0 : Byte))
        (n := 64 * (start + b.val) + 4 * i.val + k.val) hpindex]
      rw [hindex]
      change (pre ++ List.replicate (64 * count) (0 : Byte) ++ post).getD
        (pre.length + (64 * b.val + 4 * i.val + k.val)) 0 = 0
      rw [List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [List.getD_append _ _ _ _ (by simpa using hoff)]
      simp
    have h0 := hbyte 0
    have h1 := hbyte 1
    have h2 := hbyte 2
    have h3 := hbyte 3
    simp only [List.getElem_toArray] at h0 h1 h2 h3
    change p[64 * (start + b.val) + 4 * i.val] = 0 at h0
    change p[64 * (start + b.val) + 4 * i.val + 1] = 0 at h1
    change p[64 * (start + b.val) + 4 * i.val + 2] = 0 at h2
    change p[64 * (start + b.val) + 4 * i.val + 3] = 0 at h3
    simp [SHA256.wordAt, h0, h1, h2, h3]

theorem zeroBlocks_of_message (msg pre suffix : List Byte) (start count : ℕ)
    (hmsg : msg = pre ++ List.replicate (64 * count) (0 : Byte) ++ suffix)
    (hpre : pre.length = 64 * start) :
    ZeroBlocks (SHA256.pad msg).toArray start count := by
  let tail : List Byte := [(128 : Byte)] ++
    List.replicate ((119 - msg.length % 64) % 64) (0 : Byte) ++
    (List.finRange 8).map (fun i => (Fin.ofNat 256 ((8 * msg.length) >>> (8 * (7-i.val))) : Byte))
  have hpad : SHA256.pad msg =
      pre ++ List.replicate (64 * count) (0 : Byte) ++ (suffix ++ tail) := by
    simp [SHA256.pad, tail, hmsg, List.append_assoc]
  rw [hpad]
  apply zeroBlocks_of_segment pre (suffix ++ tail) start count hpre
  simpa only [← hpad] using SHA256.pad_multiple msg

theorem a_zeroBlocks (prior continuation : List Byte)
    (hprior : prior.length = 25587) :
    ZeroBlocks (SHA256.pad (firstGkrInput 273137 prior ++ continuation)).toArray
      401 4266 := by
  let pre := firstHeader 273137 prior ++ List.replicate 51 (0 : Byte)
  have hpre : pre.length = 64 * 401 := by
    simp [pre, firstHeader, hprior]
  have hmsg : firstGkrInput 273137 prior ++ continuation =
      pre ++ List.replicate (64 * 4266) (0 : Byte) ++
        (List.replicate 62 0 ++ continuation) := by
    rw [a_firstGkrInput_split prior hprior]
    simp only [pre, List.append_assoc]
  exact zeroBlocks_of_message _ pre _ 401 4266 hmsg hpre

theorem h_zeroBlocks (prior continuation : List Byte)
    (hprior : prior.length = 25581) :
    ZeroBlocks (SHA256.pad (firstGkrInput 67996 prior ++ continuation)).toArray
      401 1061 := by
  let pre := firstHeader 67996 prior ++ List.replicate 57 (0 : Byte)
  have hpre : pre.length = 64 * 401 := by
    simp [pre, firstHeader, hprior]
  have hmsg : firstGkrInput 67996 prior ++ continuation =
      pre ++ List.replicate (64 * 1061) (0 : Byte) ++
        (List.replicate 35 0 ++ continuation) := by
    rw [h_firstGkrInput_split prior hprior]
    simp only [pre, List.append_assoc]
  exact zeroBlocks_of_message _ pre _ 401 1061 hmsg hpre

/-- Signed A: the inherited private prefix and the 51 leading zero bytes
determine block 401's input state; 4,266 fixed zero blocks can be skipped. -/
theorem a_digest_from_checkpoint (prior continuation : List Byte)
    (hprior : prior.length = 25587) (publicState : SHA256.State)
    (hcheckpoint : publicState =
      prefixState (SHA256.pad (firstGkrInput 273137 prior ++ continuation)).toArray 401) :
    SHA256.digest (firstGkrInput 273137 prior ++ continuation) =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad (firstGkrInput 273137 prior ++ continuation)).toArray
          (401 + 4266) (skipZero 4266 publicState)) := by
  exact digest_from_checked_checkpoint _ 401 4266 publicState hcheckpoint
    (a_zeroBlocks prior continuation hprior)

/-- Signed H: the same cut skips 1,061 fixed zero blocks. -/
theorem h_digest_from_checkpoint (prior continuation : List Byte)
    (hprior : prior.length = 25581) (publicState : SHA256.State)
    (hcheckpoint : publicState =
      prefixState (SHA256.pad (firstGkrInput 67996 prior ++ continuation)).toArray 401) :
    SHA256.digest (firstGkrInput 67996 prior ++ continuation) =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad (firstGkrInput 67996 prior ++ continuation)).toArray
          (401 + 1061) (skipZero 1061 publicState)) := by
  exact digest_from_checked_checkpoint _ 401 1061 publicState hcheckpoint
    (h_zeroBlocks prior continuation hprior)

/-- Complete-block states depend only on the bytes before their cut. -/
theorem wordAt_prefix (pre rest : List Byte) (q : ℕ)
    (hpre : pre.length = 64 * q) (b : Fin q) :
    SHA256.wordAt (pre ++ rest).toArray
      ⟨b.val, by simp only [List.size_toArray, List.length_append]; omega⟩ =
    SHA256.wordAt pre.toArray
      ⟨b.val, by simp only [List.size_toArray]; omega⟩ := by
  funext i
  have hbyte (k : Fin 4) :
      (pre ++ rest).toArray[64 * b.val + 4 * i.val + k.val]'(by
        simp only [List.size_toArray, List.length_append]
        have := b.isLt; have := i.isLt; have := k.isLt; omega) =
      pre.toArray[64 * b.val + 4 * i.val + k.val]'(by
        simp only [List.size_toArray]
        have := b.isLt; have := i.isLt; have := k.isLt; omega) := by
    simp only [List.getElem_toArray]
    exact List.getElem_append_left (by
      have := b.isLt; have := i.isLt; have := k.isLt; omega)
  have h0 := hbyte 0
  have h1 := hbyte 1
  have h2 := hbyte 2
  have h3 := hbyte 3
  simp only [List.getElem_toArray] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  simp [SHA256.wordAt, h0, h1, h2, h3]

theorem prefixState_of_prefix (pre rest : List Byte) (q : ℕ)
    (hpre : pre.length = 64 * q) :
    prefixState (pre ++ rest).toArray q = prefixState pre.toArray q := by
  refine prefixState_eq_of_blocks _ _ q ?_ ?_ ?_
  · change q ≤ (pre ++ rest).length / 64
    have hle : q * 64 ≤ (pre ++ rest).length := by
      simp only [List.length_append]
      omega
    exact (Nat.le_div_iff_mul_le (by decide)).2 hle
  · change q ≤ pre.length / 64
    have hle : q * 64 ≤ pre.length := by omega
    exact (Nat.le_div_iff_mul_le (by decide)).2 hle
  · intro b
    simpa only [Fin.castLE, Fin.val_mk] using wordAt_prefix pre rest q hpre b

def padTail (msg : List Byte) : List Byte :=
  [(128 : Byte)] ++ List.replicate ((119 - msg.length % 64) % 64) (0 : Byte) ++
    (List.finRange 8).map (fun i => (Fin.ofNat 256
      ((8 * msg.length) >>> (8 * (7-i.val))) : Byte))

theorem pad_eq_append_tail (msg : List Byte) :
    SHA256.pad msg = msg ++ padTail msg := by
  simp only [SHA256.pad, padTail, List.append_assoc, List.singleton_append]

theorem a_checkpoint_is_prefix (prior continuation : List Byte)
    (hprior : prior.length = 25587) :
    prefixState (SHA256.pad (firstGkrInput 273137 prior ++ continuation)).toArray 401 =
      prefixState (firstHeader 273137 prior ++ List.replicate 51 (0 : Byte)).toArray 401 := by
  let pre := firstHeader 273137 prior ++ List.replicate 51 (0 : Byte)
  have hpre : pre.length = 64 * 401 := by simp [pre, firstHeader, hprior]
  have hsplit := a_firstGkrInput_split prior hprior
  have hpad : ∃ rest : List Byte,
      SHA256.pad (firstGkrInput 273137 prior ++ continuation) = pre ++ rest := by
    refine ⟨List.replicate (64 * 4266) (0 : Byte) ++ List.replicate 62 0 ++
      continuation ++ padTail (firstGkrInput 273137 prior ++ continuation), ?_⟩
    rw [pad_eq_append_tail, hsplit]
    simp only [pre, List.append_assoc]
  obtain ⟨rest, hpad⟩ := hpad
  rw [hpad]
  exact prefixState_of_prefix pre rest 401 hpre

theorem h_checkpoint_is_prefix (prior continuation : List Byte)
    (hprior : prior.length = 25581) :
    prefixState (SHA256.pad (firstGkrInput 67996 prior ++ continuation)).toArray 401 =
      prefixState (firstHeader 67996 prior ++ List.replicate 57 (0 : Byte)).toArray 401 := by
  let pre := firstHeader 67996 prior ++ List.replicate 57 (0 : Byte)
  have hpre : pre.length = 64 * 401 := by simp [pre, firstHeader, hprior]
  have hsplit := h_firstGkrInput_split prior hprior
  have hpad : ∃ rest : List Byte,
      SHA256.pad (firstGkrInput 67996 prior ++ continuation) = pre ++ rest := by
    refine ⟨List.replicate (64 * 1061) (0 : Byte) ++ List.replicate 35 0 ++
      continuation ++ padTail (firstGkrInput 67996 prior ++ continuation), ?_⟩
    rw [pad_eq_append_tail, hsplit]
    simp only [pre, List.append_assoc]
  obtain ⟨rest, hpad⟩ := hpad
  rw [hpad]
  exact prefixState_of_prefix pre rest 401 hpre

/-- The public A checkpoint is checked against precisely the committed
pre-zero 25,664 bytes, independently of any later continuation. -/
theorem a_digest_from_public_prefix (prior continuation : List Byte)
    (hprior : prior.length = 25587) (publicState : SHA256.State)
    (hcheckpoint : publicState =
      prefixState (firstHeader 273137 prior ++ List.replicate 51 (0 : Byte)).toArray 401) :
    SHA256.digest (firstGkrInput 273137 prior ++ continuation) =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad (firstGkrInput 273137 prior ++ continuation)).toArray
          (401 + 4266) (skipZero 4266 publicState)) := by
  apply a_digest_from_checkpoint prior continuation hprior publicState
  rw [a_checkpoint_is_prefix prior continuation hprior]
  exact hcheckpoint

/-- The public H checkpoint has the same 25,664-byte cut and a shorter fixed run. -/
theorem h_digest_from_public_prefix (prior continuation : List Byte)
    (hprior : prior.length = 25581) (publicState : SHA256.State)
    (hcheckpoint : publicState =
      prefixState (firstHeader 67996 prior ++ List.replicate 57 (0 : Byte)).toArray 401) :
    SHA256.digest (firstGkrInput 67996 prior ++ continuation) =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad (firstGkrInput 67996 prior ++ continuation)).toArray
          (401 + 1061) (skipZero 1061 publicState)) := by
  apply h_digest_from_checkpoint prior continuation hprior publicState
  rw [h_checkpoint_is_prefix prior continuation hprior]
  exact hcheckpoint

/-- The actual public interface consists of eight checked 32-bit words. -/
theorem a_digest_from_public_words (prior continuation : List Byte)
    (hprior : prior.length = 25587) (publicState : SHA256.State)
    (hwords : ∀ i : Fin 8,
      V2SHA256RoundGates.stateWord publicState i =
        V2SHA256RoundGates.stateWord
          (prefixState (firstHeader 273137 prior ++ List.replicate 51 (0 : Byte)).toArray 401) i) :
    SHA256.digest (firstGkrInput 273137 prior ++ continuation) =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad (firstGkrInput 273137 prior ++ continuation)).toArray
          (401 + 4266) (skipZero 4266 publicState)) := by
  apply a_digest_from_public_prefix prior continuation hprior publicState
  exact (checkpoint_words_iff _ 401 publicState).mp hwords

theorem h_digest_from_public_words (prior continuation : List Byte)
    (hprior : prior.length = 25581) (publicState : SHA256.State)
    (hwords : ∀ i : Fin 8,
      V2SHA256RoundGates.stateWord publicState i =
        V2SHA256RoundGates.stateWord
          (prefixState (firstHeader 67996 prior ++ List.replicate 57 (0 : Byte)).toArray 401) i) :
    SHA256.digest (firstGkrInput 67996 prior ++ continuation) =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad (firstGkrInput 67996 prior ++ continuation)).toArray
          (401 + 1061) (skipZero 1061 publicState)) := by
  apply h_digest_from_public_prefix prior continuation hprior publicState
  exact (checkpoint_words_iff _ 401 publicState).mp hwords

end GordieHowe.Folding.V2SHA256PublicZeroRun
