-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2ResponseReplay
public import GordieHowe.SPBCS.Sampler.ChallengeReader

@[expose] public section

/-!
# Sampling the V2 response-extension positions from the issued bytes

The previous challenge point has closed and its write-back is in the prefix.
The verifier writes the parsed E array, hashes that prefix, opens the XOF at
the resulting key and proof salt, and uses the bounded Fisher–Yates reader.
The parameters use the evaluation layout, where `dblock = block`. The caller
supplies reconstruction of the prefix through the previous point, including
its exhaustion check. The hash calls use GH's typed random oracle.
-/

namespace GordieHowe.Folding.V2ResponseSampler

open GordieHowe.QROM GordieHowe.SPBCS V2ResponseReplay

variable {K : Type} [Field K] [DecidableEq K]
variable {k kN kS extra L fb block polyS nk N q : ℕ}

/-- Bytes absorbed before E, including the previous point's write-back. -/
structure Prefix (kS : ℕ) where
  absorbed : List Byte
  salt : FiatShamirSalt kS

/-- `evaluation_challenges` writes E as a tagged array, even for length one. -/
def pointInput (FB : Codec.FieldBytes K fb) (p : Prefix kS) (E : Fin block → K) : List Byte :=
  p.absorbed ++ (Codec.fieldArray FB block).ser E

/-- The final challenge point has the default stream budget and no extra
grant. Every attempt at a positive-range natural consumes at least one byte.
Finite input rejects a draw that exceeds the byte budget. -/
noncomputable def draw (FB : Codec.FieldBytes K fb)
    (ro : Query k kN kS L → Out k extra) (p : Prefix kS) (E : Fin block → K)
    (hq : q ≤ N - block) : Option (Fin q ↪ Fin (N - block)) := do
  let input := pointInput FB p E
  if input.length > L then none else
    let key := (ro (.transcript (Bytes.ofList (L := L) input))).digest
    let stream := (ro (.xof key p.salt)).stream
    ((CReader.choose (N - block) q hq).R (k + extra + 1)).sampleOf stream

/-- Parsing responses and drawing indices share the same issued byte string.
An invalid earlier transcript, bad response encoding, or exhausted point fails. -/
noncomputable def prepare (FB : Codec.FieldBytes K fb) (layout : Slice block polyS nk)
    (ro : Query k kN kS L → Out k extra) (prior : Claims K q → ByteArray → Option (Prefix kS))
    (hq : q ≤ N - block) (c : Claims K q) (bytes : ByteArray) :
    Option (Responses K block polyS nk × (Fin q ↪ Fin (N - block))) := do
  let r ← parse FB layout bytes
  let p ← prior c bytes
  let ix ← draw FB ro p (eResponse r) hq
  return (r, ix)

/-- A failed preparation leaves the response state invalid, even at q = 0. -/
noncomputable def program (FB : Codec.FieldBytes K fb) (layout : Slice block polyS nk)
    (nodes : Fin block → K) (encoded : Fin N → K)
    (ro : Query k kN kS L → Out k extra) (prior : Claims K q → ByteArray → Option (Prefix kS))
    (hq : q ≤ N - block) :
    VerifierReplay.Program K Unit (Claims K q) (State K block polyS nk N q) 2 :=
  { V2ResponseReplay.program FB layout nodes encoded (fun _ _ _ => 0) with
    start := fun pub =>
      match prepare FB layout ro prior hq pub.2.1 pub.2.2 with
      | none => ⟨none, fun _ => 0, pub.2.1, 0, 0⟩
      | some (r, ix) => ⟨some r, fun j => (ix j).val, pub.2.1, 0, 0⟩ }

/-- This local verifier accepts exactly the two correct extensions at the
FS-selected positions. The same parsed E both enters the transcript and is
interpolated. The embedding ensures all the physical leaf positions differ. -/
theorem accepts_iff (FB : Codec.FieldBytes K fb) (layout : Slice block polyS nk)
    (nodes : Fin block → K) (encoded : Fin N → K)
    (ro : Query k kN kS L → Out k extra) (prior : Claims K q → ByteArray → Option (Prefix kS))
    (hb : block ≤ N) (hq : q ≤ N - block) (c : Claims K q) (bytes : ByteArray) :
    let P := program FB layout nodes encoded ro prior hq
    P.finish (P.run ((), c, bytes) (Fin.last 2)) = true ↔
      ∃ r ix, prepare FB layout ro prior hq c bytes = some (r, ix) ∧
        ∀ j, let col : Fin N := ⟨block + (ix j).val, by have := (ix j).isLt; omega⟩
             extension nodes encoded (eResponse r) col = c.e j ∧
             extension nodes encoded (hResponse r) col = c.h j := by
  let st := (program FB layout nodes encoded ro prior hq).start ((), c, bytes)
  change localFinish { st with
    eExt := extension nodes encoded ((st.responses.map eResponse).getD 0)
    hExt := extension nodes encoded ((st.responses.map hResponse).getD 0) } = true ↔ _
  cases hp : prepare FB layout ro prior hq c bytes with
  | none =>
    simp [st, program, localFinish, hp]
  | some data =>
    obtain ⟨r, ix⟩ := data
    have hinj : Function.Injective (fun j => (ix j).val) :=
      fun _ _ h => ix.injective (Fin.ext h)
    have hcol (j : Fin q) : block + (ix j).val < N := by
      have := (ix j).isLt
      omega
    simp [st, program, localFinish, gather, hp, hinj, hcol]

end GordieHowe.Folding.V2ResponseSampler
