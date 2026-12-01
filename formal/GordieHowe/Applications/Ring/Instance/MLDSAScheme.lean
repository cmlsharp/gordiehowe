-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.BaseSigners
public import GordieHowe.Applications.Ring.Instance.SPBCSTranscript

@[expose] public section

/-!
# The generic ML-DSA ring signature

The ring signature `ofBase (mldsaBaseSigner p prims maxAttempts bmsg) PS adm` (the
base signer of `GordieHowe/Applications/Ring/BaseSigners.lean`: the hedged FIPS 204 signer on the
base message `bmsg R m`, public value `Unit`) whose proof system `PS` is a compiled IOP over its
own statements that verify ML-DSA base signatures (`Ring.StmtVerifiesRing.proofSystem`,
`GordieHowe/Applications/Ring/Instance/SPBCSTranscript.lean`). The objects are generic over the
IOP `C`, its transcript `TD`, its honest prover `Hc` and the map `V : StmtVerifiesRing …`, which
the compiled ML-DSA-44 ring programs instantiate (`GordieHowe.MLDSA44.Ring`); their headlines are
instances of the generic ring theorems over an argument.

- `mldsaOn p prims maxAttempts TD kS bmsg`: the base signer on the compiled oracle of `TD`;
  `mldsaScheme p prims maxAttempts Hc hb hf V`: the scheme.
- `exists_bindsRing_mldsaBaseSigner`: some base message binds the ring (the witness is a unary
  encoding of the index of the pair `(R, m)`).
- `mldsaOn_nonempty_pub`, `mldsaOn_unique_pub`: the public value is the unique `()`.
- `mldsaOnArg`, `mldsaSchemeArg`: the base signer and the scheme over a non-interactive argument
  (`NARG.QROM.Argument.ringProofSystem`), as the sealed V2 and V2Q arguments are read.
-/

namespace GordieHowe.Ring

open IOP GordieHowe.SPBCS GordieHowe.QROM Quantum Signature RealizedProgram
  RealizedProgram.ProofSystem GordieHowe.RingSignature _root_.MLDSA
open GordieHowe.MLDSA (mldsaSchemeT)
open scoped NNReal ENNReal

variable (p : Params) (prims : Primitives p) [NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint] (maxAttempts : ℕ)
  {len : ℕ} {RMsg : Type} [Fintype RMsg] [DecidableEq RMsg]

/-! ### Satisfiability of the ring-binding hypothesis -/

/-- **Some base message binds the ring**: for some length `len` and base message `bmsg` of `len`
bytes, the ML-DSA base signer at `bmsg` binds the ring. The witness is `len = card (KeyRing PK N ×
RMsg)` and the unary encoding of the index of `(R, m)` (byte `j` is `1` exactly when `j` is below
the index). -/
theorem exists_bindsRing_mldsaBaseSigner {Xo Yo : Type} (N : ℕ) :
    ∃ (len : ℕ) (bmsg : KeyRing (PublicKey p prims) N → RMsg → _root_.MLDSA.Bytes len),
      (mldsaBaseSigner p prims maxAttempts bmsg :
        BaseSigner Xo Yo N (mldsaSchemeT p prims len) RMsg).BindsRing := by
  classical
  let e := Fintype.equivFin (KeyRing (PublicKey p prims) N × RMsg)
  let n := Fintype.card (KeyRing (PublicKey p prims) N × RMsg)
  refine ⟨n, fun R m => Vector.ofFn fun j : Fin n => if j.1 < (e (R, m)).1 then 1 else 0, ?_⟩
  intro R R' m m' h
  dsimp only [mldsaBaseSigner] at h
  have hk : (e (R, m)).1 = (e (R', m')).1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := Vector.ext_iff.mp h (e (R, m)).1 (hlt.trans (e (R', m')).2)
      simp [Vector.getElem_ofFn] at this
      exact absurd (Fin.le_def.1 this) (not_le.2 hlt)
    · have := Vector.ext_iff.mp h (e (R', m')).1 (hlt.trans (e (R, m)).2)
      simp [Vector.getElem_ofFn] at this
      exact absurd (Fin.le_def.1 this) (not_le.2 hlt)
  have := e.injective (Fin.ext hk)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-! ### The scheme over an IOP whose statements verify ML-DSA base signatures -/

/-- **The ML-DSA base signer on the compiled oracle of a transcript `TD`** at `kS`-byte salts:
`mldsaBaseSigner p prims maxAttempts bmsg` with the oracle `Bits (queryBits k (2k) kS 2^40) →
XOut k (fsExtraBytes + maxGrant)` of `TD`. -/
abbrev mldsaOn {X₀ W : Type} {rel₀ : Set (X₀ × W)} {C : RealizedProgram.ProofSystem.IOP X₀ W rel₀}
    (TD : SPBCS.ProofSystemTranscript C) (kS : ℕ) {N : ℕ}
    (bmsg : KeyRing (PublicKey p prims) N → RMsg → _root_.MLDSA.Bytes len) :
    BaseSigner (Bits (queryBits TD.k (2 * TD.k) kS (2 ^ 40)))
      (XOut TD.k (Configurations.fsExtraBytes + TD.maxGrant)) N (mldsaSchemeT p prims len) RMsg :=
  mldsaBaseSigner p prims maxAttempts bmsg

/-- **The generic ML-DSA ring signature** at the base message `bmsg`: `ofBase
(mldsaBaseSigner p prims maxAttempts bmsg) PS adm` with `PS` the compiled IOP `C` read at the base
signer's ring statements (`StmtVerifiesRing.proofSystem` of `V`, the honest prover `Hc`, proofs in
the format `pB`), on the supported rings `adm`. -/
noncomputable abbrev mldsaScheme {X₀ W : Type} {rel₀ : Set (X₀ × W)}
    {C : RealizedProgram.ProofSystem.IOP X₀ W rel₀} {SD : C.SimData} {Inp : Type}
    {relI : Set (X₀ × Inp)} (Hc : C.Honest SD Inp relI) {TD : SPBCS.ProofSystemTranscript C}
    {kS : ℕ} (hb : TD.MergeBounds kS) {pB : ℕ} (hf : TD.ProofFormat kS hb pB) {N : ℕ}
    {bmsg : KeyRing (PublicKey p prims) N → RMsg → _root_.MLDSA.Bytes len}
    {adm : KeyRing (mldsaOn p prims maxAttempts TD kS bmsg).PK N → Prop}
    (V : StmtVerifiesRing rel₀ relI (mldsaOn p prims maxAttempts TD kS bmsg) adm)
    [DecidablePred adm] :
    RingScheme (Bits (queryBits TD.k (2 * TD.k) kS (2 ^ 40)))
      (XOut TD.k (Configurations.fsExtraBytes + TD.maxGrant)) N
      (ofBaseT (mldsaSchemeT p prims len) RMsg (transcriptPST TD kS hb pB Hc.Coins)) :=
  ofBase (mldsaOn p prims maxAttempts TD kS bmsg) (V.proofSystem Hc hb hf) adm

/-! ### The scheme over a non-interactive argument -/

/-- **The ML-DSA base signer on the oracle `Bits m → XOut k e` of an argument**:
`mldsaBaseSigner p prims maxAttempts bmsg`. -/
abbrev mldsaOnArg (m k e : ℕ) {N : ℕ}
    (bmsg : KeyRing (PublicKey p prims) N → RMsg → _root_.MLDSA.Bytes len) :
    BaseSigner (Bits m) (XOut k e) N (mldsaSchemeT p prims len) RMsg :=
  mldsaBaseSigner p prims maxAttempts bmsg

/-- **The ML-DSA ring signature over a non-interactive argument** at the base message `bmsg`:
`ofBase (mldsaOnArg …) PS adm` with `PS` the argument `A` read at the base signer's ring
statements (`Argument.ringProofSystem` at `V`, acceptance decided by `dec`), on the supported rings
`adm`.

Running time: key generation is `mldsaBaseSigner`'s. Signing (`RingSignature.ofBase`) finds the
signer's key in the ring and decides `adm`, then runs `signAt`: the hedged FIPS 204 signer on the
base message `bmsg R m` with at most `maxAttempts` attempts, the public value, and one run of the
argument's prover `A.prover` on the statement `V.stmt x` (`Argument.ringProver`, none when
`V.input` gives no honest input). Verification evaluates `V.check` and, for the claim of the proof
(`Argument.ringClaim`), the decision `dec` of the argument verifier's acceptance. It has compiled
code exactly when `A`, `dec` and `V` do. This running time is argued here, not proved in Lean. -/
abbrev mldsaSchemeArg {m k e : ℕ} {Qy X₀ Inp Proof Pf Coins W : Type}
    (A : NARG.QROM.Argument m k e Qy X₀ Inp Proof Pf Coins)
    (dec : ∀ h, DecidablePred (A.verifier.Accepted h)) {N : ℕ}
    {bmsg : KeyRing (PublicKey p prims) N → RMsg → _root_.MLDSA.Bytes len}
    {adm : KeyRing (mldsaOnArg p prims maxAttempts m k e bmsg).PK N → Prop}
    {rel : Set (X₀ × W)} {relH : Set (X₀ × Inp)}
    (V : StmtVerifiesRing rel relH (mldsaOnArg p prims maxAttempts m k e bmsg) adm)
    [DecidablePred adm] :=
  ofBase (mldsaOnArg p prims maxAttempts m k e bmsg) (A.ringProofSystem dec V.stmt V.check V.input)
    adm

variable {X₀ W : Type} {rel₀ : Set (X₀ × W)} {C : RealizedProgram.ProofSystem.IOP X₀ W rel₀}
  {SD : C.SimData} {Inp : Type} {relI : Set (X₀ × Inp)} (Hc : C.Honest SD Inp relI)
  {TD : SPBCS.ProofSystemTranscript C} {kS : ℕ} (hb : TD.MergeBounds kS) {pB : ℕ}
  (hf : TD.ProofFormat kS hb pB) {N : ℕ}
  {bmsg : KeyRing (PublicKey p prims) N → RMsg → _root_.MLDSA.Bytes len}
  {adm : KeyRing (mldsaOn p prims maxAttempts TD kS bmsg).PK N → Prop} [DecidablePred adm]
  (V : StmtVerifiesRing rel₀ relI
    (mldsaOn p prims maxAttempts TD kS bmsg) adm)

variable [Inhabited W] [DecidableEq X₀]

omit [Inhabited W] [DecidableEq X₀] in
/-- The ML-DSA base signer's public values `()` are inhabited. -/
instance mldsaOn_nonempty_pub : Nonempty (mldsaOn p prims maxAttempts TD kS bmsg).Pub :=
  inferInstanceAs (Nonempty Unit)

omit [Inhabited W] [DecidableEq X₀] in
/-- The ML-DSA base signer's public value is the unique `()` (`BaseSigner.pubOfCoins_unique`). -/
instance mldsaOn_unique_pub : Unique (mldsaOn p prims maxAttempts TD kS bmsg).Pub :=
  inferInstanceAs (Unique Unit)

end GordieHowe.Ring
