-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireOuter
public import GordieHowe.ProofSystem.Folding.V2EvaluationTranscript

@[expose] public section

/-!
# A single issued-wallet record for response replay and index sampling

The same successful outer/component read supplies the H and E extensions,
the gamma/sigma/round writes, and the E write before the column draw. H is
written earlier on the main transcript. The caller's pre-gamma branch state
must be established by the system transcript replay.
-/

namespace GordieHowe.Folding.V2WalletWireTranscript

open GordieHowe.QROM GordieHowe.SPBCS
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2ResponseSampler
open GordieHowe.Folding.V2EvaluationTranscript
open GordieHowe.Folding.V2WalletWire
open GordieHowe.Folding.V2WalletWireOuter

variable {K : Type} [Field K] [DecidableEq K]
variable {k kN kS extra T fb sb N q : ℕ}

/-- Parse one complete field domain once, then continue its opening branch
at gamma. `cursor = some spent` resumes the inherited open challenge point;
`none` starts a fresh one. -/
noncomputable def prepareAt (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (S : OuterShape) (L : Layout)
    (rd : CReader K) (g l : ℕ)
    (ro : Query k kN kS T → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool)
    (gamma : Prefix kS) (cursor : Option ℕ)
    (hq : q ≤ N - L.block) (bytes : ByteArray) :
    Option (Responses K L.block L.polyS L.nk × (Fin q ↪ Fin (N - L.block))) := do
  let (_, parsed) ← parseOuter FB SB S L false bytes
  if !parsed.remainder.isEmpty then none else
    let ch ← throughRoundsAt FB rd g l ro restricted gamma cursor parsed.responses
    let ix ← draw FB (trim ro) ch.beforeE (eResponse parsed.responses) hq
    pure (parsed.responses, ix)

/-- The closed-branch specialization used when the system replay has already
closed the preceding point. The callback must reconstruct the branch from
the same original proof and statement. -/
noncomputable def prepare (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (S : OuterShape) (L : Layout)
    (rd : CReader K) (g l : ℕ)
    (ro : Query k kN kS T → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool)
    (priorToGamma : Claims K q → ByteArray → Option (Prefix kS))
    (hq : q ≤ N - L.block) (c : Claims K q) (bytes : ByteArray) :
    Option (Responses K L.block L.polyS L.nk × (Fin q ↪ Fin (N - L.block))) := do
  let gamma ← priorToGamma c bytes
  prepareAt FB SB S L rd g l ro restricted gamma none hq bytes

/-- Replay with an explicitly reconstructed system branch state. This is the
entry point when the main transcript, fork, and pre-gamma reductions have
already been replayed from the parsed system packet. -/
noncomputable def programAt (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (S : OuterShape) (L : Layout)
    (nodes : Fin L.block → K) (encoded : Fin N → K)
    (rd : CReader K) (g l : ℕ)
    (ro : Query k kN kS T → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool) (gamma : Prefix kS) (cursor : Option ℕ)
    (hq : q ≤ N - L.block) :
    VerifierReplay.Program K Unit (Claims K q)
      (State K L.block L.polyS L.nk N q) 2 :=
  { walletProgram FB SB (componentLayout fb S L) nodes encoded
      (fun _ _ _ => 0) with
    start := fun pub =>
      match prepareAt FB SB S L rd g l ro restricted gamma cursor hq pub.2.2 with
      | none => ⟨none, fun _ => 0, pub.2.1, 0, 0⟩
      | some (r, ix) => ⟨some r, fun j => (ix j).val, pub.2.1, 0, 0⟩ }

/-- The wallet verifier's two extension calls use the parsed record and the
actual draw. No fixed-suffix parser or caller-provided sample occurs here. -/
noncomputable def program (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (S : OuterShape) (L : Layout)
    (nodes : Fin L.block → K) (encoded : Fin N → K)
    (rd : CReader K) (g l : ℕ)
    (ro : Query k kN kS T → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool)
    (priorToGamma : Claims K q → ByteArray → Option (Prefix kS))
    (hq : q ≤ N - L.block) :
    VerifierReplay.Program K Unit (Claims K q)
      (State K L.block L.polyS L.nk N q) 2 :=
  { walletProgram FB SB (componentLayout fb S L) nodes encoded
      (fun _ _ _ => 0) with
    start := fun pub =>
      match prepare FB SB S L rd g l ro restricted priorToGamma hq pub.2.1 pub.2.2 with
      | none => ⟨none, fun _ => 0, pub.2.1, 0, 0⟩
      | some (r, ix) => ⟨some r, fun j => (ix j).val, pub.2.1, 0, 0⟩ }

/-- Local acceptance is exactly the two extension comparisons at the
Fiat–Shamir positions drawn from the parsed record. -/
theorem accepts_iff (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (S : OuterShape) (L : Layout)
    (nodes : Fin L.block → K) (encoded : Fin N → K)
    (rd : CReader K) (g l : ℕ)
    (ro : Query k kN kS T → Out k (extra + 4 * (g+l) * fb))
    (restricted : Bool)
    (priorToGamma : Claims K q → ByteArray → Option (Prefix kS))
    (hb : L.block ≤ N) (hq : q ≤ N - L.block)
    (c : Claims K q) (bytes : ByteArray) :
    let P := program FB SB S L nodes encoded rd g l ro restricted priorToGamma hq
    P.finish (P.run ((), c, bytes) (Fin.last 2)) = true ↔
      ∃ r ix, prepare FB SB S L rd g l ro restricted priorToGamma hq c bytes = some (r, ix) ∧
        ∀ j, let col : Fin N := ⟨L.block + (ix j).val, by have := (ix j).isLt; omega⟩
             extension nodes encoded (eResponse r) col = c.e j ∧
             extension nodes encoded (hResponse r) col = c.h j := by
  let st := (program FB SB S L nodes encoded rd g l ro restricted priorToGamma hq).start
    ((), c, bytes)
  change localFinish { st with
    eExt := extension nodes encoded ((st.responses.map eResponse).getD 0)
    hExt := extension nodes encoded ((st.responses.map hResponse).getD 0) } = true ↔ _
  cases hp : prepare FB SB S L rd g l ro restricted priorToGamma hq c bytes with
  | none => simp [st, program, localFinish, hp]
  | some data =>
    obtain ⟨r, ix⟩ := data
    have hinj : Function.Injective (fun j => (ix j).val) :=
      fun _ _ h => ix.injective (Fin.ext h)
    have hcol (j : Fin q) : L.block + (ix j).val < N := by
      have := (ix j).isLt
      omega
    simp [st, program, localFinish, gather, hp, hinj, hcol]

end GordieHowe.Folding.V2WalletWireTranscript
