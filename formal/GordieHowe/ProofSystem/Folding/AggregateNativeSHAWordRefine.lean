-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHASchedule

@[expose] public section

/-!
# A native full-adder stream realizes 32-bit modular addition

The bit conditions below are exactly the outputs certified by
`AggregateNativeSHANormalize.fullAdder_rows` (or by the shortcut cases).
The proof uses the reference `BitVec.carry` recurrence, so it covers every
Boolean input word, including long carry chains.
-/

namespace GordieHowe.Folding.AggregateNativeSHAWordRefine

open AggregateNativeSHAGates

def wordBV (b : Fin 32 → Bool) : BitVec 32 :=
  V2SHA256WordGates.evalBV b (fun i => V2SHA256GateCore.Gate.input i)

theorem wordBV_bit (b : Fin 32 → Bool) (i : Fin 32) :
    (wordBV b).getLsbD i.val = b i := by
  simpa [wordBV, V2SHA256GateCore.Gate.eval] using
    (V2SHA256WordGates.evalBV_bit b
      (fun j => V2SHA256GateCore.Gate.input j) i)

def carryBit (x y : Fin 32 → Bool) (i : ℕ) : Bool :=
  BitVec.carry i (wordBV x) (wordBV y) false

theorem carryBit_zero (x y : Fin 32 → Bool) : carryBit x y 0 = false := by
  simp [carryBit, BitVec.carry_zero]

theorem carryBit_succ (x y : Fin 32 → Bool) (i : Fin 32) :
    carryBit x y (i.val + 1) =
      Bool.atLeastTwo (x i) (y i) (carryBit x y i.val) := by
  rw [carryBit, BitVec.carry_succ, wordBV_bit, wordBV_bit]
  rfl

def bitsOf (v : ℕ → GF2_256) (w : Fin 32 → ℕ) : Fin 32 → Bool :=
  fun i => AggregateNativeSHAEmitter.extractedBits v (w i)

def wireBV (v : ℕ → GF2_256) (w : Fin 32 → ℕ) : BitVec 32 :=
  wordBV (bitsOf v w)

structure AddRows (v : ℕ → GF2_256)
    (x y sum carry : Fin 32 → ℕ) : Prop where
  initial : v (carry 0) = 0
  sumBit : ∀ i : Fin 32,
    v (sum i) = bit ((bitsOf v x i ^^ bitsOf v y i) ^^ bitsOf v carry i)
  carryBit : ∀ i : Fin 31,
    v (carry ⟨i.val + 1, by have hi := i.isLt; omega⟩) =
      bit (Bool.atLeastTwo
        (bitsOf v x ⟨i.val, by have hi := i.isLt; omega⟩)
        (bitsOf v y ⟨i.val, by have hi := i.isLt; omega⟩)
        (bitsOf v carry ⟨i.val, by have hi := i.isLt; omega⟩))

private theorem extracted_bit (v : ℕ → GF2_256) (j : ℕ) (b : Bool)
    (h : v j = bit b) : AggregateNativeSHAEmitter.extractedBits v j = b := by
  cases b <;> simp [AggregateNativeSHAEmitter.extractedBits, bit, h]

theorem carry_eq_reference (v : ℕ → GF2_256)
    (x y sum carry : Fin 32 → ℕ) (h : AddRows v x y sum carry)
    (i : Fin 32) :
    v (carry i) = bit (carryBit (bitsOf v x) (bitsOf v y) i.val) := by
  have main : ∀ n (hn : n < 32),
      v (carry ⟨n,hn⟩) =
        bit (carryBit (bitsOf v x) (bitsOf v y) n) := by
    intro n
    induction n with
    | zero =>
        intro hn
        simpa [carryBit_zero, bit] using h.initial
    | succ n ih =>
        intro hn
        have hi : n < 31 := by omega
        have hs := h.carryBit ⟨n,hi⟩
        have hprev := ih (by omega)
        have hb := extracted_bit v (carry ⟨n, by omega⟩)
          (carryBit (bitsOf v x) (bitsOf v y) n) hprev
        have hstep := carryBit_succ (bitsOf v x) (bitsOf v y)
          (⟨n, by omega⟩ : Fin 32)
        rw [hstep]
        simpa [bitsOf, hb] using hs
  simpa using main i.val i.isLt

theorem add_eq_reference (v : ℕ → GF2_256)
    (x y sum carry : Fin 32 → ℕ) (h : AddRows v x y sum carry)
    (i : Fin 32) :
    v (sum i) = bit (((wordBV (bitsOf v x) + wordBV (bitsOf v y)).getLsbD i.val)) := by
  have hc := carry_eq_reference v x y sum carry h i
  have hb := extracted_bit v (carry i)
    (carryBit (bitsOf v x) (bitsOf v y) i.val) hc
  rw [h.sumBit i]
  rw [BitVec.getLsbD_add i.isLt, wordBV_bit, wordBV_bit]
  simpa [carryBit, bitsOf, hb, Bool.xor_assoc]

theorem add_word_eq_reference (v : ℕ → GF2_256)
    (x y sum carry : Fin 32 → ℕ) (h : AddRows v x y sum carry) :
    wireBV v sum = wireBV v x + wireBV v y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 32 := ⟨j,hj⟩
  change (wireBV v sum).getLsbD i.val =
    (wireBV v x + wireBV v y).getLsbD i.val
  rw [wireBV, wordBV_bit]
  exact extracted_bit v (sum i) _ (add_eq_reference v x y sum carry h i)

def xWire (r : AggregateNativeSHASchedule.AddRecord) : Fin 32 → ℕ :=
  fun i => r.x[i.val]!

def yWire (r : AggregateNativeSHASchedule.AddRecord) : Fin 32 → ℕ :=
  fun i => r.y[i.val]!

def outWire (r : AggregateNativeSHASchedule.AddRecord) : Fin 32 → ℕ :=
  fun i => r.out[i.val]!

def carryWire (r : AggregateNativeSHASchedule.AddRecord) : Fin 32 → ℕ :=
  fun i => r.carries[i.val]!

def arrayWire (xs : Array ℕ) : Fin 32 → ℕ :=
  fun i => xs[i.val]!

/-- The concrete replayed `add` records yield the local full-adder relation
directly from their indexed authenticated call rows. No helper-row premise is
left free for a recorded native addition. -/
theorem replay_add_rows (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hfull : AggregateNativeSHASchedule.fullCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.adds.size) :
    let r := AggregateNativeSHASchedule.replay.2.adds[j]
    AddRows v (xWire r) (yWire r) (outWire r) (carryWire r) := by
  let r := AggregateNativeSHASchedule.replay.2.adds[j]
  have hl := AggregateNativeSHASchedule.fullCheck_add_layout t hfull j hj
  rcases hl with ⟨hx,hy,ho,hc,hsz,hcz,hinit,hsum,hcarry⟩
  have hsched := AggregateNativeSHASchedule.fullCheck_schedule t hfull
  have hb0 : AggregateNativeSHAEmitter.extractedBits v 0 = true := by
    simp [AggregateNativeSHAEmitter.extractedBits, hone]
  constructor
  · simpa [carryWire, hinit] using hzero
  · intro i
    obtain ⟨hidx,hraw,hout⟩ := hsum i
    have hv := AggregateNativeSHASchedule.schedule_call_value! t htrace hsched
      v hone hzero hbase hrows (r.sumCalls[i.val]!) hidx
    dsimp [r] at hv
    rw [hraw, hout] at hv
    rw [AggregateNativeSHANormalize.gateBool_sum _ hb0] at hv
    simpa [r, xWire, yWire, outWire, carryWire, bitsOf] using hv

  · intro i
    obtain ⟨hidx,hraw,hout⟩ := hcarry i
    have hv := AggregateNativeSHASchedule.schedule_call_value! t htrace hsched
      v hone hzero hbase hrows (r.carryCalls[i.val]!) hidx
    dsimp [r] at hv
    rw [hraw, hout] at hv
    rw [AggregateNativeSHANormalize.gateBool_carry] at hv
    simpa [r, xWire, yWire, outWire, carryWire, bitsOf] using hv

theorem replay_add_word_eq_reference (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hfull : AggregateNativeSHASchedule.fullCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.adds.size) :
    let r := AggregateNativeSHASchedule.replay.2.adds[j]
    wireBV v (outWire r) = wireBV v (xWire r) + wireBV v (yWire r) := by
  let r := AggregateNativeSHASchedule.replay.2.adds[j]
  exact add_word_eq_reference v (xWire r) (yWire r) (outWire r)
    (carryWire r) (replay_add_rows t htrace hfull v hone hzero hbase hrows j hj)

structure SigmaRows (v : ℕ → GF2_256)
    (x out : Fin 32 → ℕ) (a b c : Fin 32) (shift : Bool) : Prop where
  bit : ∀ i : Fin 32,
    v (out i) = nativeSigma
      (fun j => bit (bitsOf v x j)) a b c shift i

private theorem sigma_raw_semantics (bits : ℕ → Bool)
    (h0 : bits 0 = true) (h1 : bits 1 = false)
    (w : Array ℕ) (a b c : Fin 32) (shift : Bool) (i : Fin 32) :
    bit (AggregateNativeSHAEmitter.gateBool bits
      [(w[(i.val+a.val)%32]!,0), (w[(i.val+b.val)%32]!,0),
        (if shift && 32 ≤ i.val+c.val then 1 else w[(i.val+c.val)%32]!,0)]) =
      nativeSigma (fun j => bit (bits (w[j.val]!))) a b c shift i := by
  rw [AggregateNativeSHANormalize.gateBool_sum _ h0]
  cases shift
  · simp [nativeSigma, bit_xor, add_assoc]
  · by_cases hi : i.val + c.val < 32
    · have hm : (i.val+c.val)%32 = i.val+c.val := Nat.mod_eq_of_lt hi
      simp only [nativeSigma, if_pos hi, hm]
      simp only [Nat.not_le.mpr hi, ↓reduceIte]
      simpa [hi, Bool.xor_assoc] using
        (xor3 (bits (w[(i.val+a.val)%32]!))
          (bits (w[(i.val+b.val)%32]!)) (bits (w[i.val+c.val]!)))
    · have hge : 32 ≤ i.val+c.val := by omega
      simp only [nativeSigma, if_neg hi, hge, h1, ↓reduceIte]
      simpa [hi, h1] using
        (bit_xor (bits (w[(i.val+a.val)%32]!))
          (bits (w[(i.val+b.val)%32]!)))

theorem replay_sigma_rows (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.sigmas.size) :
    let r := AggregateNativeSHASchedule.replay.2.sigmas[j]
    SigmaRows v (arrayWire r.x) (arrayWire r.out)
      ⟨r.a, (AggregateNativeSHASchedule.allCheck_sigma_layout t hall j hj).2.2.2.1⟩
      ⟨r.b, (AggregateNativeSHASchedule.allCheck_sigma_layout t hall j hj).2.2.2.2.1⟩
      ⟨r.c, (AggregateNativeSHASchedule.allCheck_sigma_layout t hall j hj).2.2.2.2.2.1⟩
      r.shift := by
  let r := AggregateNativeSHASchedule.replay.2.sigmas[j]
  have hl := AggregateNativeSHASchedule.allCheck_sigma_layout t hall j hj
  rcases hl with ⟨hx,ho,hc,ha,hb,hcc,hper⟩
  have hsched := AggregateNativeSHASchedule.fullCheck_schedule t
    (AggregateNativeSHASchedule.allCheck_full t hall)
  have hb0 : AggregateNativeSHAEmitter.extractedBits v 0 = true := by
    simp [AggregateNativeSHAEmitter.extractedBits, hone]
  have hb1 : AggregateNativeSHAEmitter.extractedBits v 1 = false := by
    simp [AggregateNativeSHAEmitter.extractedBits, hzero]
  constructor
  intro i
  obtain ⟨hidx,hraw,hout⟩ := hper i
  have hv := AggregateNativeSHASchedule.schedule_call_value! t htrace hsched
    v hone hzero hbase hrows (r.calls[i.val]!) hidx
  dsimp [r] at hv
  rw [hraw,hout] at hv
  have hsem := sigma_raw_semantics (AggregateNativeSHAEmitter.extractedBits v)
    hb0 hb1 r.x ⟨r.a,ha⟩ ⟨r.b,hb⟩ ⟨r.c,hcc⟩ r.shift i
  rw [hsem] at hv
  simpa [r, arrayWire, bitsOf] using hv

theorem sigma_eq_reference (v : ℕ → GF2_256)
    (x out : Fin 32 → ℕ) (a b c : Fin 32) (shift : Bool)
    (h : SigmaRows v x out a b c shift) (i : Fin 32) :
    v (out i) = bit
      (((wordBV (bitsOf v x)).rotateRight a.val ^^^
        (wordBV (bitsOf v x)).rotateRight b.val ^^^
        (if shift then wordBV (bitsOf v x) >>> c.val
          else (wordBV (bitsOf v x)).rotateRight c.val)).getLsbD i.val) := by
  let w : V2SHA256WordGates.Word (Fin 32) :=
    fun j => V2SHA256GateCore.Gate.input j
  have hs := nativeSigma_agrees (bitsOf v x) w a b c shift i
  simp only [w, V2SHA256GateCore.Gate.eval] at hs
  rw [h.bit i, hs]
  rw [← V2SHA256WordGates.evalBV_bit]
  simp only [AggregateNativeSHAGates.sigmaGates,
    V2SHA256WordGates.evalBV_wxor,
    V2SHA256WordGates.evalBV_ror,
    V2SHA256WordGates.evalBV_shr]
  cases shift <;>
    simp [wordBV, V2SHA256WordGates.evalBV_ror, V2SHA256WordGates.evalBV_shr]

theorem sigma_word_eq_reference (v : ℕ → GF2_256)
    (x out : Fin 32 → ℕ) (a b c : Fin 32) (shift : Bool)
    (h : SigmaRows v x out a b c shift) :
    wireBV v out =
      (wireBV v x).rotateRight a.val ^^^ (wireBV v x).rotateRight b.val ^^^
        (if shift then wireBV v x >>> c.val else (wireBV v x).rotateRight c.val) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 32 := ⟨j,hj⟩
  change (wireBV v out).getLsbD i.val = _
  rw [wireBV, wordBV_bit]
  exact extracted_bit v (out i) _ (sigma_eq_reference v x out a b c shift h i)

theorem replay_sigma_word_eq_reference (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.sigmas.size) :
    let r := AggregateNativeSHASchedule.replay.2.sigmas[j]
    let x := wireBV v (arrayWire r.x)
    wireBV v (arrayWire r.out) =
      x.rotateRight r.a ^^^ x.rotateRight r.b ^^^
        (if r.shift then x >>> r.c else x.rotateRight r.c) := by
  let r := AggregateNativeSHASchedule.replay.2.sigmas[j]
  have hl := AggregateNativeSHASchedule.allCheck_sigma_layout t hall j hj
  rcases hl with ⟨_,_,_,ha,hb,hc,_⟩
  have hr := replay_sigma_rows t htrace hall v hone hzero hbase hrows j hj
  exact sigma_word_eq_reference v (arrayWire r.x) (arrayWire r.out)
    ⟨r.a,ha⟩ ⟨r.b,hb⟩ ⟨r.c,hc⟩ r.shift hr

def chooseBV (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def majorityBV (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

structure ChoiceRows (v : ℕ → GF2_256)
    (e f g out : Fin 32 → ℕ) : Prop where
  bit : ∀ i : Fin 32,
    v (out i) = AggregateNativeSHAGates.bit
      (((bitsOf v e i && bitsOf v f i) ^^ (!bitsOf v e i && bitsOf v g i)))

theorem choice_eq_reference (v : ℕ → GF2_256)
    (e f g out : Fin 32 → ℕ) (h : ChoiceRows v e f g out)
    (i : Fin 32) :
    v (out i) = AggregateNativeSHAGates.bit
      ((chooseBV (wordBV (bitsOf v e)) (wordBV (bitsOf v f))
        (wordBV (bitsOf v g))).getLsbD i.val) := by
  rw [h.bit i]
  simp only [chooseBV, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not, wordBV_bit]
  simp [i.isLt]

theorem choice_word_eq_reference (v : ℕ → GF2_256)
    (e f g out : Fin 32 → ℕ) (h : ChoiceRows v e f g out) :
    wireBV v out = chooseBV (wireBV v e) (wireBV v f) (wireBV v g) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 32 := ⟨j,hj⟩
  change (wireBV v out).getLsbD i.val = _
  rw [wireBV, wordBV_bit]
  exact extracted_bit v (out i) _ (choice_eq_reference v e f g out h i)

structure MajorityRows (v : ℕ → GF2_256)
    (a b c out : Fin 32 → ℕ) : Prop where
  bit : ∀ i : Fin 32,
    v (out i) = AggregateNativeSHAGates.bit
      (Bool.atLeastTwo (bitsOf v a i) (bitsOf v b i) (bitsOf v c i))

theorem majority_eq_reference (v : ℕ → GF2_256)
    (a b c out : Fin 32 → ℕ) (h : MajorityRows v a b c out)
    (i : Fin 32) :
    v (out i) = AggregateNativeSHAGates.bit
      ((majorityBV (wordBV (bitsOf v a)) (wordBV (bitsOf v b))
        (wordBV (bitsOf v c))).getLsbD i.val) := by
  rw [h.bit i]
  simp only [majorityBV, BitVec.getLsbD_xor, BitVec.getLsbD_and, wordBV_bit]
  cases ha : bitsOf v a i <;>
    cases hb : bitsOf v b i <;>
    cases hc : bitsOf v c i <;> rfl

theorem majority_word_eq_reference (v : ℕ → GF2_256)
    (a b c out : Fin 32 → ℕ) (h : MajorityRows v a b c out) :
    wireBV v out = majorityBV (wireBV v a) (wireBV v b) (wireBV v c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 32 := ⟨j,hj⟩
  change (wireBV v out).getLsbD i.val = _
  rw [wireBV, wordBV_bit]
  exact extracted_bit v (out i) _ (majority_eq_reference v a b c out h i)

theorem replay_choice_rows (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.choices.size) :
    let r := AggregateNativeSHASchedule.replay.2.choices[j]
    ChoiceRows v (arrayWire r.e) (arrayWire r.f) (arrayWire r.g) (arrayWire r.out) := by
  let r := AggregateNativeSHASchedule.replay.2.choices[j]
  have hl := AggregateNativeSHASchedule.allCheck_choice_layout t hall j hj
  rcases hl with ⟨he,hf,hg,ho,hc,hper⟩
  have hsched := AggregateNativeSHASchedule.fullCheck_schedule t
    (AggregateNativeSHASchedule.allCheck_full t hall)
  have hb0 : AggregateNativeSHAEmitter.extractedBits v 0 = true := by
    simp [AggregateNativeSHAEmitter.extractedBits, hone]
  constructor
  intro i
  obtain ⟨hidx,hraw,hout⟩ := hper i
  have hv := AggregateNativeSHASchedule.schedule_call_value! t htrace hsched
    v hone hzero hbase hrows (r.calls[i.val]!) hidx
  dsimp [r] at hv
  rw [hraw,hout] at hv
  rw [AggregateNativeSHANormalize.gateBool_choice _ hb0] at hv
  simpa [r, arrayWire, bitsOf] using hv

theorem replay_majority_rows (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.majorities.size) :
    let r := AggregateNativeSHASchedule.replay.2.majorities[j]
    MajorityRows v (arrayWire r.a) (arrayWire r.b) (arrayWire r.c) (arrayWire r.out) := by
  let r := AggregateNativeSHASchedule.replay.2.majorities[j]
  have hl := AggregateNativeSHASchedule.allCheck_majority_layout t hall j hj
  rcases hl with ⟨ha,hb,hc,ho,hcalls,hper⟩
  have hsched := AggregateNativeSHASchedule.fullCheck_schedule t
    (AggregateNativeSHASchedule.allCheck_full t hall)
  constructor
  intro i
  obtain ⟨hidx,hraw,hout⟩ := hper i
  have hv := AggregateNativeSHASchedule.schedule_call_value! t htrace hsched
    v hone hzero hbase hrows (r.calls[i.val]!) hidx
  dsimp [r] at hv
  rw [hraw,hout] at hv
  rw [AggregateNativeSHANormalize.gateBool_carry] at hv
  simpa [r, arrayWire, bitsOf] using hv

theorem replay_choice_word_eq_reference (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.choices.size) :
    let r := AggregateNativeSHASchedule.replay.2.choices[j]
    wireBV v (arrayWire r.out) = chooseBV
      (wireBV v (arrayWire r.e)) (wireBV v (arrayWire r.f))
      (wireBV v (arrayWire r.g)) := by
  let r := AggregateNativeSHASchedule.replay.2.choices[j]
  exact choice_word_eq_reference v (arrayWire r.e) (arrayWire r.f)
    (arrayWire r.g) (arrayWire r.out)
    (replay_choice_rows t htrace hall v hone hzero hbase hrows j hj)

theorem replay_majority_word_eq_reference (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.majorities.size) :
    let r := AggregateNativeSHASchedule.replay.2.majorities[j]
    wireBV v (arrayWire r.out) = majorityBV
      (wireBV v (arrayWire r.a)) (wireBV v (arrayWire r.b))
      (wireBV v (arrayWire r.c)) := by
  let r := AggregateNativeSHASchedule.replay.2.majorities[j]
  exact majority_word_eq_reference v (arrayWire r.a) (arrayWire r.b)
    (arrayWire r.c) (arrayWire r.out)
    (replay_majority_rows t htrace hall v hone hzero hbase hrows j hj)

end GordieHowe.Folding.AggregateNativeSHAWordRefine
