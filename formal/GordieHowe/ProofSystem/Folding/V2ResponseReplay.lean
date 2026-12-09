-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.VerifierReplay
public import GordieHowe.ProofSystem.Ligero.Interpolation
public import GordieHowe.SPBCS.Format.Codec

@[expose] public section

/-!
# The two V2 response extensions as an ordered verifier program

`ZkProof::write_com_proof` writes raw canonical field elements: first `y_ldt`,
then `y_dot`. In evaluation mode their lengths are `block + poly_s` and
`1 + 2 * nk + block`; E is the last `block` entries of `y_dot`, while H is
the first `block` entries of `y_ldt`. This file parses that fixed slice of
the original proof bytes, performs the two degree-`< block` extensions in
native order, and checks gathered values at `block + idx[j]`. It is a local
response-map program, not an account of the full native verifier.

The prefix and suffix lengths and the index sampler are supplied explicitly.
They require a separate correspondence theorem with `ZkProof::read`, the
Fiat–Shamir transcript, and the remaining native checks. No native acceptance
claim is made here.
-/

namespace GordieHowe.Folding.V2ResponseReplay

open GordieHowe.SPBCS GordieHowe.SPBCS.Enc GordieHowe.LigeroInterpolation

variable {K : Type} [Field K] [DecidableEq K]

/-- The untagged native field-array encoding, using the canonical field bytes. -/
def rawFieldArray {fb : ℕ} (FB : Codec.FieldBytes K fb) (m : ℕ) : Codec (Fin m → K) :=
  (Codec.framed [] (m * fb)).mapPartial
    (fun x => (Codec.chunks m fb).symm fun i => FB.toBytes (x i))
    (fun v => Codec.optPi fun i => FB.ofBytes (Codec.chunks m fb v i))
    (fun x => by simpa [FB.ofBytes_toBytes] using Codec.optPi_some x)
    (by
      intro v x h
      apply (Codec.chunks m fb).injective
      rw [Equiv.apply_symm_apply]
      funext i
      exact FB.toBytes_ofBytes (Codec.eq_of_optPi h i))

/-- The native-order response fields H and Z, where E is a suffix of Z. -/
abbrev Responses (K : Type) (block polyS nk : ℕ) :=
  (Fin (block + polyS) → K) × (Fin (1 + 2 * nk + block) → K)

def responseCodec {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (block polyS nk : ℕ) : Codec (Responses K block polyS nk) :=
  Codec.prod (rawFieldArray FB (block + polyS))
    (rawFieldArray FB (1 + 2 * nk + block))

/-- Fixed offsets around the two native response arrays. The surrounding
bytes are retained as opaque bytes, but their exact lengths are checked. -/
structure Slice (block polyS nk : ℕ) where
  before : ℕ
  after : ℕ

/-- Decode only the two canonical response arrays at their fixed native
offsets. There must be exactly `after` bytes following them. -/
def parse {fb block polyS nk : ℕ} (FB : Codec.FieldBytes K fb)
    (layout : Slice block polyS nk) (proof : ByteArray) :
    Option (Responses K block polyS nk) := do
  let (_, rest) ← takeFin layout.before (proof.data.toList.map UInt8.toFin)
  let (responses, tail) ← (responseCodec FB block polyS nk).parse rest
  if tail.length = layout.after then some responses else none

/-- A canonical response slice with fixed surrounding bytes. The raw H and Z
fields match the order in `ZkProof::write_com_proof`. -/
def makeBytes {fb block polyS nk : ℕ} (FB : Codec.FieldBytes K fb)
    (layout : Slice block polyS nk)
    (pre : Fin layout.before → GordieHowe.QROM.Byte)
    (r : Responses K block polyS nk)
    (suff : Fin layout.after → GordieHowe.QROM.Byte) : ByteArray :=
  ByteArray.mk (((List.ofFn pre ++ (responseCodec FB block polyS nk).ser r ++
    List.ofFn suff).map UInt8.ofFin).toArray)

omit [Field K] [DecidableEq K] in
theorem parse_makeBytes {fb block polyS nk : ℕ} (FB : Codec.FieldBytes K fb)
    (layout : Slice block polyS nk)
    (pre : Fin layout.before → GordieHowe.QROM.Byte)
    (r : Responses K block polyS nk)
    (suff : Fin layout.after → GordieHowe.QROM.Byte) :
    parse FB layout (makeBytes FB layout pre r suff) = some r := by
  simp [parse, makeBytes, List.map_map, Function.comp_def, takeFin_append,
    (responseCodec FB block polyS nk).parse_ser]

omit [Field K] [DecidableEq K] in
/-- Every successful parse has the exact native slice offsets and a canonical
encoding of both response arrays. -/
theorem parse_canonical {fb block polyS nk : ℕ} (FB : Codec.FieldBytes K fb)
    (layout : Slice block polyS nk) {proof : ByteArray}
    {r : Responses K block polyS nk} (h : parse FB layout proof = some r) :
    ∃ pre suff : List GordieHowe.QROM.Byte,
      pre.length = layout.before ∧ suff.length = layout.after ∧
      proof.data.toList.map UInt8.toFin =
        pre ++ (responseCodec FB block polyS nk).ser r ++ suff := by
  unfold parse at h
  obtain ⟨⟨preFn, rest⟩, hpre, hrest⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨r', suff⟩, hresp, htail⟩ := Option.bind_eq_some_iff.1 hrest
  change (if suff.length = layout.after then some r' else none) = some r at htail
  split_ifs at htail with hs
  obtain rfl := Option.some.inj htail
  refine ⟨List.ofFn preFn, suff, by simp, hs, ?_⟩
  rw [eq_of_takeFin hpre, (responseCodec FB block polyS nk).ser_parse hresp]
  simp [List.append_assoc]

/-- The E segment begins after sigma and two scalars per sumcheck round. -/
def eResponse {block polyS nk : ℕ} (r : Responses K block polyS nk) : Fin block → K :=
  fun i => r.2 ⟨1 + 2 * nk + i.1, by omega⟩

/-- The H segment is the first `block` values of `y_ldt`. -/
def hResponse {block polyS nk : ℕ} (r : Responses K block polyS nk) : Fin block → K :=
  fun i => r.1 ⟨i.1, by omega⟩

/-- Degree-`< block` interpolation followed by evaluation on every encoded
position, the mathematical map used at each native `response_extensions` call. -/
def extension {block N : ℕ} (nodes : Fin block → K) (encoded : Fin N → K) :
    (Fin block → K) →ₗ[K] (Fin N → K) where
  toFun v j := interpolateEval nodes v (encoded j)
  map_add' u v := by
    funext j
    simp [interpolateEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp [interpolateEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- A checked native gather: the physical leaf position is `block + idx`.
Out-of-range indices return `none`. -/
def gather {block N : ℕ} (v : Fin N → K) (idx : ℕ) : Option K :=
  if h : block + idx < N then some (v ⟨block + idx, h⟩) else none

structure Claims (K : Type) (q : ℕ) where
  e : Fin q → K
  h : Fin q → K

/-- Replay state for the two calls. `sampled` is computed from the *same*
statement and original proof bytes at start; its implementation must be
identified with `LigeroTranscript::gen_idx` to reach native verification. -/
structure State (K : Type) (block polyS nk N q : ℕ) where
  responses : Option (Responses K block polyS nk)
  sampled : Fin q → ℕ
  claims : Claims K q
  eExt : Fin N → K
  hExt : Fin N → K

/-- The two explicit gather comparisons. This is a local response relation,
not the native verifier's overall acceptance predicate. -/
def localFinish {block polyS nk N q : ℕ} (st : State K block polyS nk N q) : Bool :=
  decide (st.responses.isSome ∧
    Function.Injective st.sampled ∧
    ∀ j : Fin q,
      gather (block := block) st.eExt (st.sampled j) = some (st.claims.e j) ∧
      gather (block := block) st.hExt (st.sampled j) = some (st.claims.h j))

omit [Field K] in
/-- A passing local check has parsed response bytes and every sampled physical
position lies inside the encoded row. -/
theorem localFinish_bounds {block polyS nk N q : ℕ}
    (st : State K block polyS nk N q) (h : localFinish st = true) :
    st.responses.isSome ∧ Function.Injective st.sampled ∧
      ∀ j : Fin q, block + st.sampled j < N := by
  have h' : st.responses.isSome ∧
      Function.Injective st.sampled ∧
      (∀ j : Fin q,
        gather (block := block) st.eExt (st.sampled j) = some (st.claims.e j) ∧
        gather (block := block) st.hExt (st.sampled j) = some (st.claims.h j)) := by
    exact of_decide_eq_true h
  constructor
  · exact h'.1
  constructor
  · exact h'.2.1
  · intro j
    by_contra hn
    have hg := (h'.2.2 j).1
    simp [gather, hn] at hg

/-- One actual ordered two-call `VerifierReplay.Program`. The mathematical
interpolator is common to E and H. `sample` is the yet-to-be-connected native
Fiat–Shamir index draw; the byte parser and gather checks are concrete. -/
def program {fb block polyS nk N q : ℕ} (FB : Codec.FieldBytes K fb)
    (layout : Slice block polyS nk) (nodes : Fin block → K)
    (encoded : Fin N → K)
    (sample : Claims K q → ByteArray → Fin q → ℕ) :
    VerifierReplay.Program K Unit (Claims K q) (State K block polyS nk N q) 2 where
  start pub := {
    responses := parse FB layout pub.2.2
    sampled := sample pub.2.1 pub.2.2
    claims := pub.2.1
    eExt := 0
    hExt := 0 }
  inputWidth := fun _ => block
  outputWidth := fun _ => N
  map := fun _ => extension nodes encoded
  args s st := if s = 0 then
    (st.responses.map eResponse).getD 0
    else (st.responses.map hResponse).getD 0
  resume s st output := if s = 0 then { st with eExt := output }
    else { st with hExt := output }
  finish := localFinish

/-- Literal two-call execution uses E's parsed suffix at the first map. -/
theorem run_eExt {fb block polyS nk N q : ℕ} (FB : Codec.FieldBytes K fb)
    (layout : Slice block polyS nk) (nodes : Fin block → K)
    (encoded : Fin N → K)
    (sample : Claims K q → ByteArray → Fin q → ℕ)
    (claims : Claims K q) (proof : ByteArray) :
    ((program FB layout nodes encoded sample).run ((), claims, proof) (Fin.last 2)).eExt =
      extension nodes encoded (((parse FB layout proof).map eResponse).getD 0) := by
  rfl

/-- Literal execution uses H's first `block` parsed values at the second map. -/
theorem run_hExt {fb block polyS nk N q : ℕ} (FB : Codec.FieldBytes K fb)
    (layout : Slice block polyS nk) (nodes : Fin block → K)
    (encoded : Fin N → K)
    (sample : Claims K q → ByteArray → Fin q → ℕ)
    (claims : Claims K q) (proof : ByteArray) :
    ((program FB layout nodes encoded sample).run ((), claims, proof) (Fin.last 2)).hExt =
      extension nodes encoded (((parse FB layout proof).map hResponse).getD 0) := by
  rfl

/-- The existing ordered replay compiler applied to this concrete two-site
response program. Its source claim is precisely `localFinish`, not full
`ZkProof` or wallet acceptance. -/
def responseContract {fb block polyS nk N q B b : ℕ}
    (FB : Codec.FieldBytes K fb) (layout : Slice block polyS nk)
    (nodes : Fin block → K) (encoded : Fin N → K)
    (sample : Claims K q → ByteArray → Fin q → ℕ)
    (lanes : VerifierReplay.Layout B b) (hB : 0 < B)
    (statement : Fin B → Claims K q) :
    IssuedWalletProof.EncodingContract K Unit (Claims K q) B b 2
      ((program FB layout nodes encoded sample).block hB (fun _ => ()) statement) :=
  (program FB layout nodes encoded sample).contract lanes hB (fun _ => ()) statement

end GordieHowe.Folding.V2ResponseReplay
