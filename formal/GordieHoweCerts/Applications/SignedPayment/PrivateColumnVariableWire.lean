-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnWire
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnVariableKnowledge
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateEnvelopeDiscover

@[expose] public section

/-! The public variable-rate envelope is discovered from received bytes before
constructing the signed-payment context and selecting its query schedule.
The outer proof bytes are returned, but this module has no native outer-proof
decoder theorem: the existing `Checked` lane certificates and outer verifier
remain public application premises. The envelope does not contain a compiled
program pin, so equality of the supplied schedules with the program whose
pin the caller provided is also a caller-side binding. -/
namespace GordieHowe.Folding.SignedPaymentPrivateColumnVariableWire

open GordieHowe.QROM GordieHowe.IOP GordieHowe.SPBCS
open V2SignedPrivateEnvelope V2SignedPrivateEnvelopeDiscover
open SignedPaymentPrivateColumnWire SignedPaymentPrivateColumnKnowledge
open SignedPaymentPrivateColumnContext
open AggregateNativeScheme AggregationVariablePairProtocol
open scoped Classical

/-- The native `set_query_rate` leaves inverse rate zero alone. At positive
rates, every stage has at least sixteen columns and enough columns for its
public inverse-rate expansion. Exact `bit_ceil` and q are fixed by the pinned
program, which the envelope does not serialize. -/
def MinimumExpansion {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {b : ℕ} {O : SwitchChain.Oracle K}
    {C : ProjectedQuadratics.Batch K (GKRClaims.Coordinate O.code.k) b}
    (rate : Rate) (V : Schedule O C) : Prop :=
  rate = .full ∨ ∀ s : Fin V.depth,
    16 ≤ V.shapes.nodeN O.n s.castSucc ∧
    rate.inverse * V.shapes.nodeK s.castSucc ≤ V.shapes.nodeN O.n s.castSucc

/-- Exact positive-rate `set_query_rate` size of each public native grid:
`max(16, bit_ceil(inverse_rate * k))`. On naturals, `2^clog₂` is `bit_ceil`. -/
def ExactExpansion {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {b : ℕ} {O : SwitchChain.Oracle K}
    {C : ProjectedQuadratics.Batch K (GKRClaims.Coordinate O.code.k) b}
    (rate : Rate) (V : Schedule O C) : Prop :=
  rate = .full ∨ ∀ s : Fin V.depth,
    V.shapes.nodeN O.n s.castSucc =
      max 16 (2 ^ Nat.clog 2 (rate.inverse * V.shapes.nodeK s.castSucc))

theorem ExactExpansion.minimum {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {b : ℕ} {O : SwitchChain.Oracle K}
    {C : ProjectedQuadratics.Batch K (GKRClaims.Coordinate O.code.k) b}
    (rate : Rate) (V : Schedule O C)
    (h : ExactExpansion rate V) : MinimumExpansion rate V := by
  rcases h with hf | hs
  · exact Or.inl hf
  · right
    intro s
    have he := hs s
    constructor
    · rw [he]
      exact le_max_left _ _
    · rw [he]
      exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (le_max_right _ _)

/-- Public numeric test for the native query selector. At full rate the
reader draws `min 178 n` columns. At a positive inverse rate it draws the
first positive q meeting the exact radius cross-product certificate. -/
def NativeQueries {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {b : ℕ} {O : SwitchChain.Oracle K}
    {C : ProjectedQuadratics.Batch K (GKRClaims.Coordinate O.code.k) b}
    (rate : Rate) (V : Schedule O C) : Prop :=
  if rate = .full then
    ∀ s : Fin V.depth, V.q s = min 178 (V.shapes.nodeN O.n s.castSucc)
  else
    ∀ s : Fin V.depth,
      let n := V.shapes.nodeN O.n s.castSucc
      let k := V.shapes.nodeK s.castSucc
      let e := (n - k) / 2 - 1
      SwitchVariableQuery.NativeRateCertificate n k e (V.q s) ∧
        ∀ j : Fin (V.q s), 0 < j.val →
          ¬ SwitchVariableQuery.RateCertificate n e j.val

def NativeGeometry {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {b : ℕ} {O : SwitchChain.Oracle K}
    {C : ProjectedQuadratics.Batch K (GKRClaims.Coordinate O.code.k) b}
    (rate : Rate) (V : Schedule O C) : Prop :=
  ExactExpansion rate V ∧ NativeQueries rate V


structure Discovered where
  plan : Plan
  block : Block

def readDiscovered (policy : Policy) (wire : ByteArray) : Option Discovered := do
  let (plan, lanes, outer) ← discoverAll policy (wire.data.toList.map UInt8.toFin)
  return ⟨plan, ⟨lanes, outer⟩⟩

theorem readDiscovered_strict (policy : Policy) (wire : ByteArray) (z : Discovered)
    (h : readDiscovered policy wire = some z) :
    read z.plan wire = some z.block := by
  unfold readDiscovered at h
  cases hd : discoverAll policy (wire.data.toList.map UInt8.toFin) with
  | none => simp [hd] at h
  | some triple =>
      rcases triple with ⟨plan, lanes, outer⟩
      simp [hd] at h
      subst z
      have hs := discoverAll_strict policy _ plan lanes outer hd
      simp [SignedPaymentPrivateColumnWire.read, hs]

theorem readDiscovered_native (policy : Policy) (wire : ByteArray) (z : Discovered)
    (h : readDiscovered policy wire = some z) :
    ∃ pairs : List (LanePlan × V2SignedPrivateEnvelope.Lane),
      z.plan.lanes = pairs.map Prod.fst ∧
      z.block.lanes = pairs.map Prod.snd ∧
      ∀ pair ∈ pairs,
        V2WalletWirePublicBlock.HeaderChecks pair.1.controls
          pair.1.controls.packetBytes ∧
        controlWordsMatch pair.1.controls policy.hidden.val pair.2.complement = true := by
  unfold readDiscovered at h
  cases hd : discoverAll policy (wire.data.toList.map UInt8.toFin) with
  | none => simp [hd] at h
  | some triple =>
      rcases triple with ⟨plan, lanes, outer⟩
      simp [hd] at h
      subst z
      exact discoverAll_native policy _ plan lanes outer hd

theorem readDiscovered_policy (policy : Policy) (wire : ByteArray) (z : Discovered)
    (h : readDiscovered policy wire = some z) :
    z.plan.rate = policy.rate ∧ z.plan.count = policy.count ∧
      z.plan.hidden = policy.hidden ∧ z.plan.terminal = policy.terminal ∧
      blockHeader z.plan = policyHeader policy := by
  unfold readDiscovered at h
  cases hd : discoverAll policy (wire.data.toList.map UInt8.toFin) with
  | none => simp [hd] at h
  | some triple =>
      rcases triple with ⟨plan, lanes, outer⟩
      simp [hd] at h
      subst z
      unfold discoverAll at hd
      cases hh : readBytes 20 (wire.data.toList.map UInt8.toFin) with
      | none => simp [hh] at hd
      | some pair =>
          rcases pair with ⟨head, rest⟩
          by_cases htag : head = policyHeader policy
          · cases hl : discoverLanes policy.hidden.val policy.count.val rest with
            | none => simp [hh, htag, hl] at hd
            | some pair =>
                rcases pair with ⟨pairs, tail⟩
                by_cases hlen : pairs.length = policy.count.val
                · cases ho : V2WalletWire.readU32 tail with
                  | none => simp [hh, htag, hl, hlen, ho] at hd
                  | some pair =>
                      rcases pair with ⟨outerLen, payload⟩
                      by_cases hp : outerLen = payload.length
                      · simp [hh, htag, hl, hlen, ho, hp] at hd
                        rcases hd with ⟨rfl, rfl, rfl⟩
                        exact ⟨rfl, rfl, rfl, rfl, planOf_header policy pairs hlen⟩
                      · simp [hh, htag, hl, hlen, ho, hp] at hd
                · simp [hh, htag, hl, hlen] at hd
          · simp [hh, htag] at hd

variable {A : SwitchChain.Oracle GoldilocksExt4}
  {H : SwitchChain.Oracle GF2_256} {b m : ℕ}
  (L : Branch A b m) (R : Branch H b m)
  (VL : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
  (VR : Schedule H (AggregationVariablePairProtocol.Binary (pair L R)))

def TerminalFits (terminal : ℕ) : Prop :=
  16 * VL.shapes.finalK ≤ terminal ∧ 16 * VR.shapes.finalK ≤ terminal

structure Prepared (R : Branch H b m) where
  plan : Plan
  input : SignedPaymentPrivateColumnWire.Prepared R plan.count.val

/-- Only the rate, lane count and hidden count are supplied externally. The
lane plans and public supplement are read from the received envelope. -/
noncomputable def prepare (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) : Option (Prepared R) := do
  guard (policy.rate = expected ∧ m = 2 * (policy.count.val * policy.hidden.val) ∧
    b = Nat.clog 2 policy.count.val ∧ MinimumExpansion expected VL ∧
    MinimumExpansion expected VR ∧ TerminalFits L R VL VR policy.terminal.val)
  let z ← readDiscovered policy wire
  let xs ← readStatements z.plan.count.val statements
  guard (∀ i, matchesLane z.plan z.block i (candidates z.plan i) = true)
  return ⟨z.plan, ⟨publicInput z.plan z.block xs pin,
    (fun i => bind z.block i.val (candidates z.plan i)),
    V2WalletWireParseRows.proofOfList z.block.outerProof⟩⟩

theorem prepare_wrong_rate (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (h : policy.rate ≠ expected) :
    prepare L R VL VR policy expected pin candidates wire statements = none := by
  simp [prepare, h]

theorem prepare_no_expansion (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (h : ¬ MinimumExpansion expected VL) :
    prepare L R VL VR policy expected pin candidates wire statements = none := by
  simp [prepare, h]

/-- The strict public-program route additionally checks the exact native
power-of-two grid sizes and first satisfying radius-query count at every
stage. These numbers are derived from the known public aggregate program;
the caller must bind that program's encoded pin to `pin`. -/
noncomputable def prepareNative (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) : Option (Prepared R) := do
  guard (NativeGeometry expected VL ∧ NativeGeometry expected VR)
  prepare L R VL VR policy expected pin candidates wire statements

theorem prepareNative_sound (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (h : prepareNative L R VL VR policy expected pin candidates wire statements = some out) :
    NativeGeometry expected VL ∧ NativeGeometry expected VR ∧
      prepare L R VL VR policy expected pin candidates wire statements = some out := by
  by_cases hn : NativeGeometry expected VL ∧ NativeGeometry expected VR
  · simp [prepareNative, hn] at h
    exact ⟨hn.1, hn.2, h⟩
  · simp [prepareNative, hn] at h

theorem prepare_source (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (h : prepare L R VL VR policy expected pin candidates wire statements = some out) :
    policy.rate = expected ∧
    m = 2 * (policy.count.val * policy.hidden.val) ∧
    b = Nat.clog 2 policy.count.val ∧
    MinimumExpansion expected VL ∧ MinimumExpansion expected VR ∧
    TerminalFits L R VL VR policy.terminal.val ∧
    ∃ z xs, readDiscovered policy wire = some z ∧
      readStatements z.plan.count.val statements = some xs ∧
      (∀ i, matchesLane z.plan z.block i (candidates z.plan i) = true) ∧
      out = ⟨z.plan, ⟨publicInput z.plan z.block xs pin,
        (fun i => bind z.block i.val (candidates z.plan i)),
        V2WalletWireParseRows.proofOfList z.block.outerProof⟩⟩ := by
  by_cases hp : policy.rate = expected ∧
      m = 2 * (policy.count.val * policy.hidden.val) ∧
      b = Nat.clog 2 policy.count.val ∧
      MinimumExpansion expected VL ∧ MinimumExpansion expected VR ∧
      TerminalFits L R VL VR policy.terminal.val
  · cases hz : readDiscovered policy wire with
    | none => simp [prepare, hp, hz] at h
    | some z =>
        cases hx : readStatements z.plan.count.val statements with
        | none => simp [prepare, hp, hz, hx] at h
        | some xs =>
            by_cases hm : ∀ i, matchesLane z.plan z.block i (candidates z.plan i) = true
            · simp [prepare, hp, hz, hx, hm] at h
              subst out
              exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
                hp.2.2.2.2.2,
                z, xs, rfl, hx, hm, rfl⟩
            · simp [prepare, hp, hz, hx, hm] at h
  · simp [prepare, hp] at h

theorem prepared_policy (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (h : prepare L R VL VR policy expected pin candidates wire statements = some out) :
    out.plan.rate = expected ∧ out.plan.count = policy.count ∧
      out.plan.hidden = policy.hidden ∧ out.plan.terminal = policy.terminal ∧
      blockHeader out.plan = policyHeader policy ∧
      MinimumExpansion expected VL ∧ MinimumExpansion expected VR ∧
      TerminalFits L R VL VR policy.terminal.val := by
  obtain ⟨hr, _, _, ha, hb, ht, z, xs, hz, _, _, rfl⟩ :=
    prepare_source L R VL VR policy expected pin candidates wire statements out h
  obtain ⟨rate, count, hidden, terminal, header⟩ :=
    readDiscovered_policy policy wire z hz
  exact ⟨rate.trans hr, count, hidden, terminal, header, ha, hb, ht⟩

set_option maxRecDepth 8192 in
theorem statement_slice_of_read {n : ℕ} (raw : ByteArray)
    (xs : Statements n) (h : readStatements n raw = some xs)
    (i : Fin n) :
    statementSlice raw i.val =
      V2IssuedPublic.statements
        (inputs (⟨xs, ByteArray.empty, fun _ => 0⟩ : Public n)) i := by
  let dst := V2IssuedPublic.statements
    (inputs (⟨xs, ByteArray.empty, fun _ => 0⟩ : Public n)) i
  have hd : dst.size = 1344 := by
    change ((List.ofFn (xs i)).map UInt8.ofFin).toArray.size = 1344
    simp only [List.size_toArray, List.length_map, List.length_ofFn]
  have hs := (statement_source h i (0 : Fin 1344)).1
  have bound : 1344*i.val + 1344 ≤ raw.size := by have := i.isLt; omega
  change statementSlice raw i.val = dst
  conv_rhs => rw [← ByteArray.extract_zero_size (b := dst), hd]
  apply (ByteArray.extract_eq_extract_iff_getElem (i := 1344*i.val) (j := 0)
    (len := 1344) bound (by omega)).2
  intro k hk
  have eq := (statement_source h i ⟨k,hk⟩).2
  rw [getElem?_pos raw _ (by dsimp; omega)] at eq
  have he := Option.some.inj eq
  rw [he]
  change UInt8.ofFin (xs i ⟨k,hk⟩) =
    ((List.ofFn (xs i)).map UInt8.ofFin).toArray[0+k]'(by
      simpa only [Nat.zero_add, List.size_toArray, List.length_map, List.length_ofFn] using hk)
  simp only [Nat.zero_add, List.getElem_toArray, List.getElem_map, List.getElem_ofFn]

set_option maxRecDepth 8192 in
theorem received_statement (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (h : prepare L R VL VR policy expected pin candidates wire statements = some out)
    (i : Fin out.plan.count.val) :
    statementSlice statements i.val =
      V2IssuedPublic.statements (inputs out.input.context) i := by
  obtain ⟨_, _, _, _, _, _, z, xs, hz, hx, _, rfl⟩ :=
    prepare_source L R VL VR policy expected pin candidates wire statements out h
  exact statement_slice_of_read statements xs hx i

theorem received_prefix (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (h : prepare L R VL VR policy expected pin candidates wire statements = some out) :
    ∃ suffix, wire.data.toList.map UInt8.toFin =
      out.input.context.disclosed.data.toList.map UInt8.toFin ++ suffix ∧
      V2WalletWire.readU32 suffix =
        some (out.input.outer.size, out.input.outer.data.toList.map UInt8.toFin) := by
  obtain ⟨_, _, _, _, _, _, z, xs, hz, hx, _, rfl⟩ :=
    prepare_source L R VL VR policy expected pin candidates wire statements out h
  have hs := SignedPaymentPrivateColumnWire.context_source z.plan wire z.block
    (readDiscovered_strict policy wire z hz) xs pin
  obtain ⟨suffix, hbytes, htail⟩ := hs
  refine ⟨suffix, ?_, ?_⟩
  · simpa [publicInput, V2WalletWireParseRows.proofOfList_bytes] using hbytes
  · simpa [V2WalletWireParseRows.proofOfList, ByteArray.size, List.map_map,
      Function.comp_def] using htail

open AggregationProtocol V2SignedOpeningPair

/-- Extraction from the parsed variable-rate file gives wallets accepted
against its literal consecutive external 1,344-byte statement slices. -/
theorem recover_received
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R)))
    (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (ok : prepare L R VA VH policy expected pin candidates wire statements = some out)
    (cap : ℕ) (params : ByteArray)
    (cert : ∀ i, Checked (out.input.wallets i) cap SignedPaymentRelease.system params
      (statementSlice statements i.val))
    (rs : Roots A H) (hr : (rebase (pair L R) rs).Literal) :
    ∃ wallets,
      SignedPaymentPrivateColumnKnowledge.decode (A := A) R out.input.wallets rs = some wallets ∧
      PairedWalletReplay.accepts
        (aProgram cap SignedPaymentRelease.system (SignedPaymentRelease.reductions params))
        (hProgram cap SignedPaymentRelease.system (SignedPaymentRelease.reductions params))
        (joint SignedPaymentRelease.system) (fun _ => ())
        (fun i => statementSlice statements i.val) wallets := by
  have same : (fun i : Fin out.plan.count.val => statementSlice statements i.val) =
      V2IssuedPublic.statements (inputs out.input.context) :=
    funext (received_statement L R VA VH policy expected pin candidates wire statements out ok)
  rw [same]
  obtain ⟨wallets, decoded, _, accepted⟩ :=
    SignedPaymentPrivateColumnKnowledge.recover L R out.input.wallets out.input.context
      cap params (fun i => congrFun same i ▸ cert i) rs hr
  exact ⟨wallets, decoded, accepted⟩

theorem recover_received_native
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R)))
    (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (ok : prepareNative L R VA VH policy expected pin candidates wire statements = some out)
    (cap : ℕ) (params : ByteArray)
    (cert : ∀ i, Checked (out.input.wallets i) cap SignedPaymentRelease.system params
      (statementSlice statements i.val))
    (rs : Roots A H) (hr : (rebase (pair L R) rs).Literal) :
    ∃ wallets,
      SignedPaymentPrivateColumnKnowledge.decode (A := A) R out.input.wallets rs = some wallets ∧
      PairedWalletReplay.accepts
        (aProgram cap SignedPaymentRelease.system (SignedPaymentRelease.reductions params))
        (hProgram cap SignedPaymentRelease.system (SignedPaymentRelease.reductions params))
        (joint SignedPaymentRelease.system) (fun _ => ())
        (fun i => statementSlice statements i.val) wallets :=
  recover_received L R VA VH policy expected pin candidates wire statements out
    (prepareNative_sound L R VA VH policy expected pin candidates wire statements out ok).2.2
    cap params cert rs hr

noncomputable abbrev fileSetting
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R))) (out : Prepared R)
    (fits : m * 256 < 2^32) (grant : ℕ) :=
  AggregationVariablePairBudget.config (pair L R) VA VH fits
    (SignedPaymentPrivateColumnContext.header out.input.context
      SignedPaymentRelease.system fits) none grant

noncomputable abbrev fileBudget
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R))) :=
  AggregationVariablePairBudget.verifierBudget (pair L R) VA VH

noncomputable abbrev fileExtractor
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R))) (out : Prepared R) :=
  AggregationVariablePairCompiled.extractor (pair L R) VA VH
    (SignedPaymentPrivateColumnKnowledge.decode (A := A) R out.input.wallets)

theorem knowledge_rom
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R)))
    (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (ok : prepare L R VA VH policy expected pin candidates wire statements = some out)
    (cap : ℕ) (params : ByteArray)
    (cert : ∀ i, Checked (out.input.wallets i) cap SignedPaymentRelease.system params
      (statementSlice statements i.val))
    (fits : m * 256 < 2^32) (grant : ℕ) {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (fileSetting L R VA VH out fits grant).L)
      (Out 32 grant)
      (Claim Unit (fileSetting L R VA VH out fits grant).model.NIProof) q) :
    let F := fileSetting L R VA VH out fits grant
    let v := fileBudget L R VA VH
    Pr[h ← (Query 32 0 0 F.L → Out 32 grant) :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof
        (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) v).log h (q+v) ∉
        F.model.extracts
          (V2IssuedPublic.payment (inputs out.input.context) cap SignedPaymentRelease.system
            (SignedPaymentRelease.reductions params))
          (fileExtractor L R VA VH out) (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput
        (Merges.none AggregationVariablePairModel.T).nJ
        (AggregationVariablePairBudget.maxRound (pair L R) VA VH) := by
  have hcert : ∀ i, Checked (out.input.wallets i) cap SignedPaymentRelease.system
      params (V2IssuedPublic.statements (inputs out.input.context) i) := by
    intro i
    exact (received_statement L R VA VH policy expected pin candidates wire statements out ok i) ▸ cert i
  exact SignedPaymentPrivateColumnVariableKnowledge.knowledge_rom L R out.input.wallets
    out.input.context cap params VA VH fits grant hcert adv

theorem knowledge_rom_native
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R)))
    (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (ok : prepareNative L R VA VH policy expected pin candidates wire statements = some out)
    (cap : ℕ) (params : ByteArray)
    (cert : ∀ i, Checked (out.input.wallets i) cap SignedPaymentRelease.system params
      (statementSlice statements i.val))
    (fits : m * 256 < 2^32) (grant : ℕ) {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (fileSetting L R VA VH out fits grant).L)
      (Out 32 grant)
      (Claim Unit (fileSetting L R VA VH out fits grant).model.NIProof) q) :
    let F := fileSetting L R VA VH out fits grant
    let v := fileBudget L R VA VH
    Pr[h ← (Query 32 0 0 F.L → Out 32 grant) :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof
        (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) v).log h (q+v) ∉
        F.model.extracts
          (V2IssuedPublic.payment (inputs out.input.context) cap SignedPaymentRelease.system
            (SignedPaymentRelease.reductions params))
          (fileExtractor L R VA VH out) (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput
        (Merges.none AggregationVariablePairModel.T).nJ
        (AggregationVariablePairBudget.maxRound (pair L R) VA VH) :=
  knowledge_rom L R VA VH policy expected pin candidates wire statements out
    (prepareNative_sound L R VA VH policy expected pin candidates wire statements out ok).2.2
    cap params cert fits grant adv

theorem knowledge_qrom
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R)))
    (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (ok : prepare L R VA VH policy expected pin candidates wire statements = some out)
    (cap : ℕ) (params : ByteArray)
    (cert : ∀ i, Checked (out.input.wallets i) cap SignedPaymentRelease.system params
      (statementSlice statements i.val))
    (fits : m * 256 < 2^32) (grant : ℕ)
    {SideInfo : Type} {q : ℕ}
    (adv : (fileSetting L R VA VH out fits grant).QROMAdversary
      (Claim Unit (fileSetting L R VA VH out fits grant).model.NIProof × SideInfo) q) :
    let F := fileSetting L R VA VH out fits grant
    let v := fileBudget L R VA VH
    adv.OnlineExtracts (F.model.toQVerifier F.queries v)
      NARG.QROM.compressedSim
      (V2IssuedPublic.payment (inputs out.input.context) cap SignedPaymentRelease.system
        (SignedPaymentRelease.reductions params))
      (NARG.QROM.compressedExt (F.model.dbExtractBits
        (fileExtractor L R VA VH out))) 0
      (knowledgeError 32 grant v (q+v) F.model.senc.digestsPerInput
        (Merges.none AggregationVariablePairModel.T).nJ
        (maxError (AggregationVariablePairQROM.roundErrors (pair L R) VA VH))) := by
  have hcert : ∀ i, Checked (out.input.wallets i) cap SignedPaymentRelease.system
      params (V2IssuedPublic.statements (inputs out.input.context) i) := by
    intro i
    exact (received_statement L R VA VH policy expected pin candidates wire statements out ok i) ▸ cert i
  exact SignedPaymentPrivateColumnVariableKnowledge.knowledge_qrom L R out.input.wallets
    out.input.context cap params VA VH fits grant hcert adv

theorem knowledge_qrom_native
    (VA : Schedule A (AggregationVariablePairProtocol.Odd (pair L R)))
    (VH : Schedule H (AggregationVariablePairProtocol.Binary (pair L R)))
    (policy : Policy) (expected : Rate) (pin : Digest 32)
    (candidates : (plan : Plan) → Fin plan.count.val → Lane R)
    (wire statements : ByteArray) (out : Prepared R)
    (ok : prepareNative L R VA VH policy expected pin candidates wire statements = some out)
    (cap : ℕ) (params : ByteArray)
    (cert : ∀ i, Checked (out.input.wallets i) cap SignedPaymentRelease.system params
      (statementSlice statements i.val))
    (fits : m * 256 < 2^32) (grant : ℕ)
    {SideInfo : Type} {q : ℕ}
    (adv : (fileSetting L R VA VH out fits grant).QROMAdversary
      (Claim Unit (fileSetting L R VA VH out fits grant).model.NIProof × SideInfo) q) :
    let F := fileSetting L R VA VH out fits grant
    let v := fileBudget L R VA VH
    adv.OnlineExtracts (F.model.toQVerifier F.queries v)
      NARG.QROM.compressedSim
      (V2IssuedPublic.payment (inputs out.input.context) cap SignedPaymentRelease.system
        (SignedPaymentRelease.reductions params))
      (NARG.QROM.compressedExt (F.model.dbExtractBits
        (fileExtractor L R VA VH out))) 0
      (knowledgeError 32 grant v (q+v) F.model.senc.digestsPerInput
        (Merges.none AggregationVariablePairModel.T).nJ
        (maxError (AggregationVariablePairQROM.roundErrors (pair L R) VA VH))) :=
  knowledge_qrom L R VA VH policy expected pin candidates wire statements out
    (prepareNative_sound L R VA VH policy expected pin candidates wire statements out ok).2.2
    cap params cert fits grant adv

end GordieHowe.Folding.SignedPaymentPrivateColumnVariableWire
