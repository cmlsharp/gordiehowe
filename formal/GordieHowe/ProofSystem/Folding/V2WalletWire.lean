-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2ResponseReplay

@[expose] public section

/-!
# Streaming V2 commitment-proof component

This is the byte order of `ZkProof::read_com_proof`. The caller supplies the
offset established by the preceding commitment, sumcheck, and message reads.
Successful parsing leaves the bytes of the next domain untouched. The
subfield reader is supplied by the concrete field; its decoder must reject
noncanonical subfield encodings.
-/

namespace GordieHowe.Folding.V2WalletWire

open GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2ResponseReplay

abbrev Byte := GordieHowe.QROM.Byte

/-- The native column subfield decoder and its full-field membership test. -/
structure SubfieldReader (K : Type) (sb : ℕ) where
  decode : (Fin sb → Byte) → Option K
  contains : K → Bool
  decode_contains : ∀ b x, decode b = some x → contains x = true

/-- A four-byte unsigned little-endian length. -/
def readU32 (s : List Byte) : Option (ℕ × List Byte) := do
  let (b, rest) ← takeFin 4 s
  pure ((b 0).val + 256 * (b 1).val + 256 ^ 2 * (b 2).val +
    256 ^ 3 * (b 3).val, rest)

/-- Decode exactly `n` elements in the selected column representation. -/
def readElements {K : Type} {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (subfield : Bool) :
    (n : ℕ) → List Byte → Option (List K × List Byte)
  | 0, s => some ([], s)
  | n + 1, s => do
      let (x, rest) ← if subfield then do
          let (b, t) ← takeFin sb s
          let x ← SB.decode b
          pure (x, t)
        else do
          let (b, t) ← takeFin fb s
          let x ← FB.ofBytes b
          if SB.contains x then none else pure (x, t)
      let (xs, tail) ← readElements FB SB subfield n rest
      pure (x :: xs, tail)

/-- Native `ColumnRuns::read` in canonical mode. `fuel` bounds the number of
run headers; `n + 1` suffices for the writer's alternating runs, including
its initial zero run and zeros following a maximum-length run. -/
def readRuns {K : Type} {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (maxRun : ℕ) :
    (fuel remaining : ℕ) → (subfield first : Bool) → (prev : ℕ) →
    List Byte → Option (List K × List Byte)
  | _, 0, _, _, _, s => some ([], s)
  | 0, _ + 1, _, _, _, _ => none
  | fuel + 1, remaining + 1, subfield, first, prev, s => do
      let (runlen, rest) ← readU32 s
      if runlen > maxRun || runlen > remaining + 1 ||
          (runlen == 0 && !first && prev != maxRun) then none
      else
        let (xs, tail) ← readElements FB SB subfield runlen rest
        let (ys, endBytes) ← readRuns FB SB maxRun fuel
          (remaining + 1 - runlen) (!subfield) false runlen tail
        pure (xs ++ ys, endBytes)

/-- Lengths fixed by the evaluated Ligero parameters and native field. -/
structure Layout where
  before : ℕ
  block : ℕ
  polyS : ℕ
  nk : ℕ
  quad0 : ℕ
  quad2 : ℕ
  nreq : ℕ
  saltBytes : ℕ
  sentRows : ℕ
  mcPathlen : ℕ
  digestBytes : ℕ

structure Parsed (K : Type) (L : Layout) where
  responses : Responses K L.block L.polyS L.nk
  quad0 : Fin L.quad0 → K
  quad2 : Fin L.quad2 → K
  nonces : Fin (L.nreq * L.saltBytes) → Byte
  columns : List K
  siblingCount : ℕ
  siblings : Option (Fin (siblingCount * L.digestBytes) → Byte)
  remainder : List Byte

/-- Native Merkle nonce order: request-major, then byte within the salt. -/
def Parsed.nonceAt {K : Type} {L : Layout} (p : Parsed K L) :
    Fin L.nreq → Fin L.saltBytes → Byte :=
  Codec.chunks L.nreq L.saltBytes p.nonces

/-- Native sibling order: sibling-major, then byte within the digest.
`none` is the pending-omitted mode of the native reader. -/
def Parsed.siblingAt {K : Type} {L : Layout} (p : Parsed K L) :
    Option (Fin p.siblingCount → Fin L.digestBytes → Byte) :=
  p.siblings.map (Codec.chunks p.siblingCount L.digestBytes)

/-- Extract the two response arrays at the caller's established offset. -/
def readResponses {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (L : Layout) (proof : ByteArray) :
    Option (Responses K L.block L.polyS L.nk × List Byte) := do
  let (_, rest) ← takeFin L.before (proof.data.toList.map UInt8.toFin)
  (responseCodec FB L.block L.polyS L.nk).parse rest

/-- A successful response extraction identifies a canonical segment of the
original input, with exactly `before` preceding bytes. -/
theorem readResponses_canonical {K : Type} {fb : ℕ}
    (FB : Codec.FieldBytes K fb) (L : Layout) (proof : ByteArray)
    {r : Responses K L.block L.polyS L.nk} {tail : List Byte}
    (h : readResponses FB L proof = some (r, tail)) :
    ∃ pre : List Byte, pre.length = L.before ∧
      proof.data.toList.map UInt8.toFin =
        pre ++ (responseCodec FB L.block L.polyS L.nk).ser r ++ tail := by
  unfold readResponses at h
  obtain ⟨⟨pre, rest⟩, hpre, hrest⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨List.ofFn pre, by simp, ?_⟩
  rw [eq_of_takeFin hpre, (responseCodec FB L.block L.polyS L.nk).ser_parse hrest]
  simp [List.append_assoc]

/-- The three length guards in `read_com_proof`, before allocating digests. -/
def validSiblingCount (L : Layout) (count : ℕ) : Bool :=
  decide (L.nreq ≤ count ∧ count < 2 ^ 25 ∧ count ≤ L.nreq * L.mcPathlen)

theorem validSiblingCount_bounds (L : Layout) (count : ℕ)
    (h : validSiblingCount L count = true) :
    L.nreq ≤ count ∧ count < 2 ^ 25 ∧ count ≤ L.nreq * L.mcPathlen := by
  exact of_decide_eq_true h

/-- Parse one complete commitment-proof component, retaining the next domain.
`pendingOmitted` models the native pending-Merkle mode in which the path
count is read but digest bytes are deliberately left for another reader. -/
def parse {K : Type} {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (L : Layout) (pendingOmitted : Bool)
    (proof : ByteArray) : Option (Parsed K L) := do
  let (responses, rest) ← readResponses FB L proof
  let (quad0, rest) ← (rawFieldArray FB L.quad0).parse rest
  let (quad2, rest) ← (rawFieldArray FB L.quad2).parse rest
  let (nonces, rest) ← takeFin (L.nreq * L.saltBytes) rest
  let (columns, rest) ← readRuns FB SB (2 ^ 25 - 1)
    (L.nreq * L.sentRows + 1) (L.nreq * L.sentRows) false true 0 rest
  let (siblingCount, rest) ← readU32 rest
  if validSiblingCount L siblingCount then
    let (siblings, rest) ← if pendingOmitted then
        some (none, rest)
      else do
        let (digestBytes, rest) ← takeFin (siblingCount * L.digestBytes) rest
        pure (some digestBytes, rest)
    pure (Parsed.mk responses quad0 quad2 nonces columns siblingCount siblings rest)
  else
    none

/-- Return the consumed prefix as well as the parsed component. The equality
check makes the byte-origin contract explicit at the API boundary. -/
def parseWithPrefix {K : Type} {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (L : Layout) (pendingOmitted : Bool)
    (proof : ByteArray) : Option (List Byte × Parsed K L) := do
  let p ← parse FB SB L pendingOmitted proof
  let bytes := proof.data.toList.map UInt8.toFin
  let consumed := bytes.take (bytes.length - p.remainder.length)
  if consumed ++ p.remainder = bytes then some (consumed, p) else none

/-- The parser's returned prefix and remainder partition the original proof
bytes exactly. -/
theorem parseWithPrefix_partition {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (pendingOmitted : Bool) (proof : ByteArray)
    {consumed : List Byte} {p : Parsed K L}
    (h : parseWithPrefix FB SB L pendingOmitted proof = some (consumed, p)) :
    proof.data.toList.map UInt8.toFin = consumed ++ p.remainder := by
  unfold parseWithPrefix at h
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.1 h
  dsimp at hp
  split_ifs at hp with he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
  exact he.symm

/-- A final component must consume the entire input. -/
def parseFinal {K : Type} {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (L : Layout) (proof : ByteArray) :
    Option (Parsed K L) := do
  let (_, p) ← parseWithPrefix FB SB L false proof
  if p.remainder.isEmpty then some p else none

/-- Successful component parsing obtains H and E from the original canonical
response bytes, before reading any variable-length suffix. -/
theorem parse_response_origin {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (pendingOmitted : Bool) (proof : ByteArray)
    {p : Parsed K L} (h : parse FB SB L pendingOmitted proof = some p) :
    ∃ pre tail : List Byte, pre.length = L.before ∧
      proof.data.toList.map UInt8.toFin =
        pre ++ (responseCodec FB L.block L.polyS L.nk).ser p.responses ++ tail := by
  unfold parse at h
  cases hr : readResponses FB L proof with
  | none => simp [hr] at h
  | some rt =>
    cases rt with
    | mk r tail =>
      simp [hr] at h
      simp only [Option.bind_eq_some_iff] at h
      rcases h with ⟨a, _, a1, _, a2, _, a3, _, a4, _, h⟩
      have hresp : p.responses = r := by
        split_ifs at h with hv hp
        · exact (congrArg Parsed.responses (Option.some.inj h)).symm
        · simp only [Option.bind_eq_some_iff] at h
          rcases h with ⟨_, _, heq⟩
          exact (congrArg Parsed.responses (Option.some.inj heq)).symm
      obtain ⟨pre, hpre, hbytes⟩ := readResponses_canonical FB L proof hr
      exact ⟨pre, tail, hpre, by simpa [hresp] using hbytes⟩

/-- Successful parsing enforces the native allocation guards on the u32
sibling count, including the limit imposed by the request count and path
height. -/
theorem parse_sibling_bounds {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (pendingOmitted : Bool) (proof : ByteArray)
    {p : Parsed K L} (h : parse FB SB L pendingOmitted proof = some p) :
    L.nreq ≤ p.siblingCount ∧ p.siblingCount < 2 ^ 25 ∧
      p.siblingCount ≤ L.nreq * L.mcPathlen := by
  unfold parse at h
  cases hr : readResponses FB L proof with
  | none => simp [hr] at h
  | some rt =>
    cases rt with
    | mk r tail =>
      simp [hr] at h
      simp only [Option.bind_eq_some_iff] at h
      rcases h with ⟨a, _, a1, _, a2, _, a3, _, a4, _, h⟩
      split_ifs at h with hv hp
      · have hc := validSiblingCount_bounds L a4.1 hv
        have heq := Option.some.inj h
        simpa only [← heq] using hc
      · simp only [Option.bind_eq_some_iff] at h
        rcases h with ⟨_, _, heq⟩
        have hc := validSiblingCount_bounds L a4.1 hv
        simpa only [← Option.some.inj heq] using hc

/-! ### Replay against the same original wallet bytes -/

open GordieHowe.LigeroInterpolation

/-- The wallet response map reads its H and E arguments from the full,
variable-length component. The original proof bytes also go unchanged to the
index sampler. -/
def walletProgram {K : Type} [Field K] [DecidableEq K] {fb sb N q : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (nodes : Fin L.block → K) (encoded : Fin N → K)
    (sample : Claims K q → ByteArray → Fin q → ℕ) :
    VerifierReplay.Program K Unit (Claims K q)
      (State K L.block L.polyS L.nk N q) 2 where
  start pub := {
    responses := (parseFinal FB SB L pub.2.2).map Parsed.responses
    sampled := sample pub.2.1 pub.2.2
    claims := pub.2.1
    eExt := 0
    hExt := 0 }
  inputWidth := fun _ => L.block
  outputWidth := fun _ => N
  map := fun _ => extension nodes encoded
  args s st := if s = 0 then
    (st.responses.map eResponse).getD 0
    else (st.responses.map hResponse).getD 0
  resume s st output := if s = 0 then { st with eExt := output }
    else { st with hExt := output }
  finish := localFinish

theorem walletProgram_eExt {K : Type} [Field K] [DecidableEq K]
    {fb sb N q : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (L : Layout)
    (nodes : Fin L.block → K) (encoded : Fin N → K)
    (sample : Claims K q → ByteArray → Fin q → ℕ)
    (claims : Claims K q) (proof : ByteArray) :
    ((walletProgram FB SB L nodes encoded sample).run ((), claims, proof)
      (Fin.last 2)).eExt =
      extension nodes encoded
        ((((parseFinal FB SB L proof).map Parsed.responses).map eResponse).getD 0) := by
  rfl

theorem walletProgram_hExt {K : Type} [Field K] [DecidableEq K]
    {fb sb N q : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (L : Layout)
    (nodes : Fin L.block → K) (encoded : Fin N → K)
    (sample : Claims K q → ByteArray → Fin q → ℕ)
    (claims : Claims K q) (proof : ByteArray) :
    ((walletProgram FB SB L nodes encoded sample).run ((), claims, proof)
      (Fin.last 2)).hExt =
      extension nodes encoded
        ((((parseFinal FB SB L proof).map Parsed.responses).map hResponse).getD 0) := by
  rfl

/-- Parsing and the Fiat–Shamir sampler see the same original byte array. -/
theorem walletProgram_sampled {K : Type} [Field K] [DecidableEq K]
    {fb sb N q : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (L : Layout)
    (nodes : Fin L.block → K) (encoded : Fin N → K)
    (sample : Claims K q → ByteArray → Fin q → ℕ)
    (claims : Claims K q) (proof : ByteArray) :
    ((walletProgram FB SB L nodes encoded sample).start ((), claims, proof)).sampled =
      sample claims proof := by
  rfl

theorem parseFinal_no_surplus {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (proof : ByteArray) {p : Parsed K L}
    (h : parseFinal FB SB L proof = some p) : p.remainder = [] := by
  unfold parseFinal at h
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.1 h
  cases q with
  | mk consumed q =>
    change (if q.remainder.isEmpty then some q else none) = some p at hp
    split_ifs at hp with he
    · exact (Option.some.inj hp) ▸ List.isEmpty_iff.mp he

end GordieHowe.Folding.V2WalletWire
