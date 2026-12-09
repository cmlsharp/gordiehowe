-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnKnowledge
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateEnvelopeHeader

@[expose] public section

/-! Bind the context, ordered statements and selected digest claims of the
fixed-query wallet theorem to the inputs of the standalone file verifier. -/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnWire

open GordieHowe.QROM SignedPaymentPrivateColumnContext
open V2WalletWireParseRows (proofOfList proofOfList_bytes)

abbrev Statements (n : ℕ) := Fin n → Fin 1344 → Byte

def readStatements (n : ℕ) (raw : ByteArray) : Option (Statements n) :=
  if h : raw.size = n * 1344 then
    some fun i j => (raw[1344*i.val+j.val]'(by have := i.isLt; have := j.isLt; omega)).toFin
  else none

theorem statement_source {n : ℕ} {raw : ByteArray} {xs : Statements n}
    (read : readStatements n raw = some xs) (i : Fin n) (j : Fin 1344) :
    raw.size = n * 1344 ∧ raw[1344*i.val+j.val]? = some (UInt8.ofFin (xs i j)) := by
  unfold readStatements at read
  split at read
  · rename_i h
    cases read
    refine ⟨h, ?_⟩
    have hb : 1344*i.val+j.val < raw.size := by have := i.isLt; have := j.isLt; omega
    exact getElem?_pos raw _ hb
  · contradiction

private theorem lane_at {q : ℕ} {ps : List V2SignedPrivateEnvelope.LanePlan}
    {ls : List V2SignedPrivateEnvelope.Lane} (fits : V2SignedPrivateEnvelope.Fits q ps ls)
    (j : ℕ) (bound : j < ps.length) :
    ∃ l, ls[j]? = some l ∧ l.claimedDigests.length = 32*q := by
  induction fits generalizing j with
  | nil => simp at bound
  | @cons p ps l ls hf _ ih =>
    cases j with
    | zero => exact ⟨l, rfl, hf.2⟩
    | succ j => simpa using ih j (by simpa using bound)

structure Block where
  lanes : List V2SignedPrivateEnvelope.Lane
  outerProof : List Byte

def read (plan : V2SignedPrivateEnvelope.Plan) (wire : ByteArray) : Option Block := do
  let (lanes, outer) ← V2SignedPrivateEnvelope.readAll plan (wire.data.toList.map UInt8.toFin)
  return ⟨lanes, outer⟩

def publicInput (plan : V2SignedPrivateEnvelope.Plan) (z : Block)
    (xs : Statements plan.count.val) (pin : Digest 32) :
    SignedPaymentPrivateColumnContext.Public plan.count.val :=
  ⟨xs, proofOfList (V2SignedPrivateEnvelope.prefixBytes plan z.lanes), pin⟩

/-- The suffix starts at the original four-byte outer-proof length.
The hash context uses exactly the bytes consumed before this length. -/
theorem read_sound (plan : V2SignedPrivateEnvelope.Plan) (wire : ByteArray) (z : Block)
    (ok : read plan wire = some z) :
    V2SignedPrivateEnvelope.Fits plan.hidden.val plan.lanes z.lanes ∧
    ∃ suffix, wire.data.toList.map UInt8.toFin =
      V2SignedPrivateEnvelope.prefixBytes plan z.lanes ++ suffix ∧
      V2WalletWire.readU32 suffix = some (z.outerProof.length, z.outerProof) := by
  unfold read V2SignedPrivateEnvelope.readAll at ok
  cases h : V2SignedPrivateEnvelope.readPrefix plan (wire.data.toList.map UInt8.toFin) with
  | none => simp [h] at ok
  | some v =>
    obtain ⟨lanes, tail⟩ := v
    cases t : V2WalletWire.readU32 tail with
    | none => simp [h, t] at ok
    | some pair =>
      obtain ⟨len, outer⟩ := pair
      by_cases hl : len = outer.length
      · simp [h, t, hl] at ok
        subst z
        obtain ⟨hf, hs⟩ := V2SignedPrivateEnvelope.readPrefix_sound _ _ _ _ h
        exact ⟨hf, tail, hs, hl ▸ t⟩
      · simp [h, t, hl] at ok

def claim (z : Block) (i j : ℕ) : Digest 32 := fun k =>
  ((z.lanes[i]?).bind (fun l => l.claimedDigests[32*j+k.val]?)).getD 0

/-- Every claimed byte at a selected query is present in its own lane.
The default for an absent position is unreachable on an accepted file. -/
theorem selected_claim (plan : V2SignedPrivateEnvelope.Plan) (wire : ByteArray) (z : Block)
    (ok : read plan wire = some z) (i : Fin plan.count.val) (j : Fin plan.hidden.val) :
    ∃ lane, z.lanes[i.val]? = some lane ∧ ∀ k : Fin 32,
      lane.claimedDigests[32*j.val+k.val]? = some (claim z i.val j.val k) := by
  obtain ⟨lane, hl, hlen⟩ := lane_at (read_sound plan wire z ok).1 i.val
    (plan.countEq ▸ i.isLt)
  refine ⟨lane, hl, fun k => ?_⟩
  have bound : 32*j.val+k.val < lane.claimedDigests.length := by
    rw [hlen]
    have := j.isLt
    have := k.isLt
    omega
  simp only [claim, hl, Option.bind_some, List.getElem?_eq_getElem bound, Option.getD_some]

theorem context_source (plan : V2SignedPrivateEnvelope.Plan) (wire : ByteArray) (z : Block)
    (ok : read plan wire = some z) (xs : Statements plan.count.val) (pin : Digest 32) :
    ∃ suffix, wire.data.toList.map UInt8.toFin =
      (publicInput plan z xs pin).disclosed.data.toList.map UInt8.toFin ++ suffix ∧
      V2WalletWire.readU32 suffix = some (z.outerProof.length, z.outerProof) := by
  simpa only [publicInput, proofOfList_bytes] using (read_sound plan wire z ok).2

open SignedPaymentPrivateColumnKnowledge

variable {H : SwitchChain.Oracle GF2_256} {b m : ℕ} {R : AggregateNativeScheme.Branch H b m}

/-- Reconstruct the public placeholder bytes independently of the typed
sections. The candidate sections must serialize to the same byte string. -/
def matchesLane (plan : V2SignedPrivateEnvelope.Plan) (z : Block) (i : Fin plan.count.val)
    (v : Lane R) : Bool :=
  match plan.lanes[i.val]?, z.lanes[i.val]? with
  | some lp, some l => decide (v.hidden = plan.hidden.val ∧
      v.surrogate.wire v.binary = proofOfList (V2SignedPrivateEnvelopeHeader.surrogate lp plan.hidden.val l))
  | _, _ => false

def bind (z : Block) (i : ℕ) (v : Lane R) : Lane R :=
  { v with claims := fun j => claim z i j.val }

structure Prepared (R : AggregateNativeScheme.Branch H b m) (n : ℕ) where
  context : SignedPaymentPrivateColumnContext.Public n
  wallets : Fin n → Lane R
  outer : ByteArray

/-- Prepare the fixed-query protocol by reading the standalone file and its
external ordered 1,344-byte statements. The binary program has 512 shared
nonce bits per selected column, grouped in 256-bit reconciliation words. -/
noncomputable def prepare (plan : V2SignedPrivateEnvelope.Plan) (pin : Digest 32)
    (candidates : Fin plan.count.val → Lane R) (wire statements : ByteArray) :
    Option (Prepared R plan.count.val) := do
  guard (plan.rate = .full ∧ m = 2 * (plan.count.val * plan.hidden.val) ∧
    b = Nat.clog 2 plan.count.val)
  let xs ← readStatements plan.count.val statements
  let z ← read plan wire
  guard (∀ i, matchesLane plan z i (candidates i) = true)
  return ⟨publicInput plan z xs pin, fun i => bind z i.val (candidates i), proofOfList z.outerProof⟩

theorem prepare_source (plan : V2SignedPrivateEnvelope.Plan) (pin : Digest 32)
    (candidates : Fin plan.count.val → Lane R) (wire statements : ByteArray)
    (result : Prepared R plan.count.val)
    (ok : prepare plan pin candidates wire statements = some result) :
    plan.rate = .full ∧ m = 2 * (plan.count.val * plan.hidden.val) ∧ b = Nat.clog 2 plan.count.val ∧
    ∃ xs z, readStatements plan.count.val statements = some xs ∧ read plan wire = some z ∧
      (∀ i, matchesLane plan z i (candidates i) = true) ∧
      result.context = publicInput plan z xs pin ∧
      result.wallets = (fun i => bind z i.val (candidates i)) ∧ result.outer = proofOfList z.outerProof := by
  by_cases policy : plan.rate = .full ∧ m = 2 * (plan.count.val * plan.hidden.val) ∧
      b = Nat.clog 2 plan.count.val
  · cases hx : readStatements plan.count.val statements with
    | none => simp [prepare, policy, hx] at ok
    | some xs =>
      cases hz : read plan wire with
      | none => simp [prepare, policy, hx, hz] at ok
      | some z =>
        by_cases hc : ∀ i, matchesLane plan z i (candidates i) = true
        · simp [prepare, policy, hx, hz, hc] at ok
          subst result
          exact ⟨policy.1, policy.2.1, policy.2.2, xs, z, rfl, rfl, hc, rfl, rfl, rfl⟩
        · simp [prepare, policy, hx, hz, hc] at ok
  · simp [prepare, policy] at ok

theorem matches_source (plan : V2SignedPrivateEnvelope.Plan) (z : Block)
    (i : Fin plan.count.val) (v : Lane R) (ok : matchesLane plan z i v = true) :
    ∃ lp l, plan.lanes[i.val]? = some lp ∧ z.lanes[i.val]? = some l ∧
      v.hidden = plan.hidden.val ∧ v.surrogate.wire v.binary =
        proofOfList (V2SignedPrivateEnvelopeHeader.surrogate lp plan.hidden.val l) := by
  unfold matchesLane at ok
  split at ok
  · rename_i lp l hp hl
    exact ⟨lp, l, hp, hl, of_decide_eq_true ok⟩
  · contradiction

/-- Every selected digest byte and every external statement byte used by the
wallet extractor has a source in the received files. The context ends at the
length word of the very outer payload returned to the verifier. -/
theorem received_sources (plan : V2SignedPrivateEnvelope.Plan) (pin : Digest 32)
    (candidates : Fin plan.count.val → Lane R) (wire statements : ByteArray)
    (result : Prepared R plan.count.val)
    (ok : prepare plan pin candidates wire statements = some result) :
    (∀ i j, statements[1344*i.val+j.val]? = some (UInt8.ofFin (result.context.statements i j))) ∧
    (∃ tail, wire.data.toList.map UInt8.toFin =
      result.context.disclosed.data.toList.map UInt8.toFin ++ tail ∧
      V2WalletWire.readU32 tail =
        some (result.outer.size, result.outer.data.toList.map UInt8.toFin)) ∧
    (∃ z, read plan wire = some z ∧ ∀ (i : Fin plan.count.val) (j : Fin plan.hidden.val),
      ∃ l, z.lanes[i.val]? = some l ∧ ∀ k : Fin 32,
        l.claimedDigests[32*j.val+k.val]? =
          some ((result.wallets i).claims ⟨j.val, lt_of_lt_of_le j.isLt plan.hiddenBound⟩ k)) := by
  obtain ⟨_, _, _, xs, z, hx, hz, _, hp, hv, ho⟩ :=
    prepare_source plan pin candidates wire statements result ok
  refine ⟨fun i j => ?_, ?_, z, hz, fun i j => ?_⟩
  · rw [hp]
    exact (statement_source hx i j).2
  · obtain ⟨tail, hs, ht⟩ := context_source plan wire z hz xs pin
    refine ⟨tail, hp ▸ hs, ?_⟩
    simpa [ho, proofOfList, ByteArray.size, List.map_map, Function.comp_def] using ht
  · rw [hv]
    exact selected_claim plan wire z hz i j

def statementSlice (file : ByteArray) (i : ℕ) : ByteArray :=
  file.extract (1344*i) (1344*i + 1344)

set_option maxRecDepth 8192 in
theorem received_statement (plan : V2SignedPrivateEnvelope.Plan) (pin : Digest 32)
    (candidates : Fin plan.count.val → Lane R) (wire statements : ByteArray)
    (result : Prepared R plan.count.val)
    (ok : prepare plan pin candidates wire statements = some result) (i : Fin plan.count.val) :
    statementSlice statements i.val = V2IssuedPublic.statements (inputs result.context) i := by
  obtain ⟨_, _, _, xs, z, hx, _, _, hp, _, _⟩ :=
    prepare_source plan pin candidates wire statements result ok
  rw [hp]
  let dst := V2IssuedPublic.statements (inputs (publicInput plan z xs pin)) i
  have hd : dst.size = 1344 := by
    change ((List.ofFn (xs i)).map UInt8.ofFin).toArray.size = 1344
    simp only [List.size_toArray, List.length_map, List.length_ofFn]
  have hs := (statement_source hx i (0 : Fin 1344)).1
  have bound : 1344*i.val + 1344 ≤ statements.size := by have := i.isLt; omega
  change statementSlice statements i.val = dst
  conv_rhs => rw [← ByteArray.extract_zero_size (b := dst), hd]
  apply (ByteArray.extract_eq_extract_iff_getElem (i := 1344*i.val) (j := 0)
    (len := 1344) bound (by omega)).2
  intro k hk
  have eq := (statement_source hx i ⟨k,hk⟩).2
  rw [getElem?_pos statements _ (by dsimp; omega)] at eq
  have he := Option.some.inj eq
  rw [he]
  change UInt8.ofFin (xs i ⟨k,hk⟩) = ((List.ofFn (xs i)).map UInt8.ofFin).toArray[0+k]'(by
    simpa only [Nat.zero_add, List.size_toArray, List.length_map, List.length_ofFn] using hk)
  simp only [Nat.zero_add, List.getElem_toArray, List.getElem_map, List.getElem_ofFn]

open AggregationProtocol AggregateNativeScheme V2SignedOpeningPair

/-- A satisfying outer assignment recovers signed wallets accepted for the
actual consecutive 1,344-byte statements in the external statement file. -/
theorem recover_received {A : SwitchChain.Oracle GoldilocksExt4}
    (L : Branch A b m) (plan : V2SignedPrivateEnvelope.Plan) (pin : Digest 32)
    (candidates : Fin plan.count.val → Lane R) (wire statements : ByteArray)
    (result : Prepared R plan.count.val)
    (ok : prepare plan pin candidates wire statements = some result) (cap : ℕ) (params : ByteArray)
    (cert : ∀ i, Checked (result.wallets i) cap SignedPaymentRelease.system params
      (statementSlice statements i.val))
    (rs : Roots A H) (hr : (rebase (pair L R) rs).Literal) :
    ∃ wallets, decode (A := A) R result.wallets rs = some wallets ∧
      PairedWalletReplay.accepts
        (aProgram cap SignedPaymentRelease.system (SignedPaymentRelease.reductions params))
        (hProgram cap SignedPaymentRelease.system (SignedPaymentRelease.reductions params))
        (joint SignedPaymentRelease.system) (fun _ => ()) (fun i => statementSlice statements i.val) wallets := by
  have same : (fun i : Fin plan.count.val => statementSlice statements i.val) =
      V2IssuedPublic.statements (inputs result.context) :=
    funext (received_statement plan pin candidates wire statements result ok)
  rw [same]
  obtain ⟨wallets, decoded, _, accepted⟩ :=
    recover L R result.wallets result.context cap params (fun i => congrFun same i ▸ cert i) rs hr
  exact ⟨wallets, decoded, accepted⟩

end GordieHowe.Folding.SignedPaymentPrivateColumnWire
