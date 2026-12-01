-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Ring.Carrier.Frontend.Statement
public import GordieHowe.Applications.MLDSA44.Ring.Carrier.Frontend.Relation
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.Frontend.Embed
public import GordieHowe.Applications.MLDSA44.Ring.Table
public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Algebra

@[expose] public section

/-!
# GordieHowe frontend: the readings of the ML-DSA-44 ring carriers

The facts of an ML-DSA-44 ring carrier (`lib/gordiehowe/examples/rings/mldsa_ring.h`,
`mldsa_ring_carrier.h`) its frontend's composition reads, beyond the two embeddings of the proofs
of possession's parts (`CarrierHEmbed`, `CarrierAEmbed`), the signature relation
(`MldsaCarrierRelation`), the statement values (`Native.MldsaRingStmt`) and the public table's
selection (`GordieHowe.RealizedProgram.TableSelect`):

* **The program facts** (`MldsaCarrierFront`, decided per carrier): the table's shape (the record:
  `member.a_hat ‖ member.t1 ‖` the `24` limbs of the zero-extended `μ` bits; the row map
  `carrierMap`); `member.mu.boolean`; the crossing `mac.equal` (`cross(H, x, A, y)` with `x` the
  shared expression `mac.equal.shape.left`, H's `μ ‖ w1 ‖` the decoded challenge's support and
  sign alternately, and `y` the shared expression `mac.equal.shape.right`, A's
  `member.mu ‖ hint.w1 ‖ challenge.c`); domain `H`'s `μ` and `w1` bit views; the challenges (the
  carrier's challenge `signature.r` is the signature relation's `r`, its challenge `j + base` the
  native program's `j`, `base` the first native challenge's image); the values the extractor
  reads.
* **The native readers of domain `H` at the carrier's environment** (`evalE_pullH`, `muBits_pull`,
  `w1HBits_pull`, `supH_pull`, `sgnH_pull`): the native frontend's readers in the environment read
  as the native program's are the carrier's readers at the renamed values: H's `μ` and `w1`, the
  decoded support and sign.
* **The emulated readers of domain `A` at the carrier's environment** (`evalE_pullA`, `zOf_pullA`,
  `wOf_pullA`, `cBits_pullA`, `cPolyA_pullA`, `w1ABits_pullA`, `hVals_pullA`): the emulated
  frontend's readers in the environment read as the emulated program's are the carrier's, at the
  carrier frontend's values (`MldsaCarrierFront.valsA`).
* **Domain `A`'s gadgets** (`eaSat`): the emulated frontend's `EASat` in that environment, where
  the carrier's source program holds.
-/

namespace GordieHowe.MLDSA44.Ring.Carrier

set_option hygiene false in
local notation "σH" => CarrierHEmbed.σ program

set_option hygiene false in
local notation "hV" => CarrierHEmbed.V program

set_option hygiene false in
local notation "σA" => CarrierAEmbed.σ program

set_option hygiene false in
local notation "aV" => CarrierAEmbed.V program

set_option hygiene false in
local notation "predMapA" => CarrierAEmbed.pred program

set_option hygiene false in
local notation "NN" => CarrierHEmbed.natNames (program := program)

set_option hygiene false in
local notation "EN" => CarrierAEmbed.emuNames (program := program)

open GordieHowe.Bits GordieHowe.Ring RealizedProgram
open GordieHowe.MLDSA44.Ring.Native (MldsaRingStmt)

/-- **The program facts of an ML-DSA-44 ring carrier's frontend** (decided per carrier, at the
carrier's names): where the emulated values land among the carrier's (`valsA`); the table's shape
(the record `member.select`'s shared expression, the column blocks `ring.keys`, `ring.mu`, the row
map `carrierMap`, `64` rows and `6` index bits, the challenge `member.table.gamma`); the record's
expressions (the `512` `μ` bits of `member.mu` and `15` zeros; `member.a_hat ‖ member.t1 ‖` the
`24` limbs `fromDigits 22 2`); `member.mu.boolean`; the crossing `mac.equal` of its two shared
expressions, their parts (the renamed native `μ`, `w1`, decoded support and sign; the member's
`μ`, `hint.w1`, the challenge bits) and index maps; the renamed native `μ` and `w1` bit views;
the challenges (`member.table.gamma`, `signature.r` and the native program's, renamed) and the
values the extractor reads (the renamed native `c̃'`, `z`, `h`). -/
class MldsaCarrierFront (program : RealizedProgram) [RN : MldsaRingCNames program]
    [CarrierHEmbed program] [CarrierAEmbed program]
    [MldsaCarrierRelation program] [MldsaRingStmt program] [TableSelect program] : Prop where
  /-- **The emulated values the carrier reads**: `z`, `h`, `challenge.c`, `w′` and `hint.w1`. -/
  valsA : (CarrierAEmbed.σ program).val (EN).z = RN.z ∧
    (CarrierAEmbed.σ program).val (EN).h = RN.h ∧
    (CarrierAEmbed.σ program).val (EN).challengeC = RN.challengeC ∧
    (CarrierAEmbed.σ program).val (EN).signatureW = RN.signatureW ∧
    (CarrierAEmbed.σ program).val (EN).hintW1 = RN.hintW1
  /-- The table's shape. -/
  shape : (TableSelect.shape program).dom = RN.domainA ∧
    (TableSelect.shape program).chal = RN.memberTableGamma ∧
    (TableSelect.shape program).mOne = 18446744069414584320 ∧
    (TableSelect.shape program).zero = RN.constZero ∧
    (TableSelect.shape program).record = .ref RN.memberRecord ∧
    (TableSelect.shape program).parts = [((RN.ringKeys : ℕ), 5120), ((RN.ringMu : ℕ), 24)] ∧
    (TableSelect.shape program).map = carrierMap ∧ (TableSelect.shape program).rows = 64 ∧
    (TableSelect.shape program).bits = 6
  /-- Domain `A` is field `0`, domain `H` field `1`. -/
  domains : program.domainField RN.domainA = 0 ∧ program.domainField RN.domainH = 1
  /-- The program has the shared expressions the frontend reads. -/
  exprsLt : (RN.memberMuPadded : ℕ) < program.exprs.length ∧
    (RN.memberRecord : ℕ) < program.exprs.length ∧ (RN.macEqualRight : ℕ) < program.exprs.length ∧
    (RN.macEqualSign : ℕ) < program.exprs.length ∧ (RN.macEqualLeft : ℕ) < program.exprs.length
  /-- The record's `μ` part: the `μ` bits and `15` zeros. -/
  exprMuPadded : program.expr RN.memberMuPadded =
    .reindex [(0, 1, 513), (512, 0, 15)] (.concat (.leaf RN.memberMu) (.leaf RN.constZero))
  /-- The record. -/
  exprRecord : program.expr RN.memberRecord = .reindex [(0, 1, 5144)]
    (.concat (.reindex [(0, 1, 5120)] (.concat (.reindex [(0, 1, 4096)] (.leaf RN.memberAHat))
      (.reindex [(0, 1, 1024)] (.leaf RN.memberT1))))
      (.reindex [(0, 1, 24)] (.apply (.batched 24 (.fromDigits 22 2)) (.ref RN.memberMuPadded))))
  /-- `member.mu` has `512` coordinates. -/
  muSize : (program.value RN.memberMu).size = 512
  /-- `member.mu.boolean` checks the `μ` bits, a source predicate. -/
  muBool : (program.predicate RN.memberMuBoolean).body.boolCheck? =
      some ⟨RN.domainA, RN.memberMu⟩ ∧
    (RN.memberMuBoolean : ℕ) < program.predicates.length ∧
    program.inSource (program.predicate RN.memberMuBoolean) = true
  /-- `mac.equal` crosses its left shared expression of domain `H` and its right of domain `A`, a
  source predicate. -/
  cross : (RN.macEqual : ℕ) < program.predicates.length ∧
    program.inSource (program.predicate RN.macEqual) = true ∧
    ∃ c, (program.predicate RN.macEqual).body =
        .cross ⟨RN.domainH, (.ref RN.macEqualLeft), RN.domainA, (.ref RN.macEqualRight),
          { width := 1 }, c⟩
  /-- The crossing's `x`: H's `μ`, `w1`, then the decoded support and sign alternately. -/
  exprH : ∃ m : IndexMap, program.expr RN.macEqualLeft = .reindex m
      (concatR (.leaf ((CarrierHEmbed.σ program).val (NN).muOut))
        [.leaf ((CarrierHEmbed.σ program).val (NN).w1),
          .ref ((CarrierHEmbed.σ program).ref (NN).decodedSupport), .ref RN.macEqualSign]) ∧
    (∀ t < 6656, m.entry t = t) ∧ (∀ k < 256, m.entry (6656 + 2 * k) = 6656 + k) ∧
    (∀ k < 256, m.entry (6656 + (2 * k + 1)) = 6912 + k)
  /-- The crossing's sign part is the decoded sign. -/
  exprSign : program.expr RN.macEqualSign = .ref ((CarrierHEmbed.σ program).ref (NN).decodedSign)
  /-- The crossing's `y`: A's `μ`, `w1` and challenge bits, in order. -/
  exprA : ∃ m : IndexMap, program.expr RN.macEqualRight = .reindex m (concatR (.leaf RN.memberMu)
      [.leaf RN.hintW1, .leaf RN.challengeC]) ∧ ∀ t < 7168, m.entry t = t
  /-- The crossing's lengths. -/
  lens : program.exprLen (.ref RN.macEqualLeft) = 7168 ∧
    (program.value ((CarrierHEmbed.σ program).val (NN).muOut)).size = 512 ∧
    (program.value ((CarrierHEmbed.σ program).val (NN).w1)).size = 6144 ∧
    program.exprLen (.ref ((CarrierHEmbed.σ program).ref (NN).decodedSupport)) = 256 ∧
    program.exprLen (.ref RN.macEqualSign) = 256 ∧ (program.value RN.hintW1).size = 6144
  /-- Domain `H`'s `μ` and `w1` are bit views. -/
  bitViews : program.isBitView ((CarrierHEmbed.σ program).val (NN).muOut) = true ∧
    program.isBitView ((CarrierHEmbed.σ program).val (NN).w1) = true
  /-- The native challenge `j` is the carrier's challenge `j + base`, `base` the first of the
  native challenges' images. -/
  chalSucc : ∀ j, (CarrierHEmbed.σ program).chal j = j + RN.nativeChallenges.base
  /-- The table's challenge is a source challenge. -/
  chal0 : program.IsSourceChal RN.memberTableGamma
  /-- The signature relation's challenge is a source challenge. -/
  chal1 : program.IsSourceChal RN.signatureRChal
  /-- The table's and the relation's challenges are distinct and below the native challenges. -/
  chalsLt : (RN.memberTableGamma : ℕ) ≠ RN.signatureRChal ∧
    (RN.memberTableGamma : ℕ) < RN.nativeChallenges.base ∧
    (RN.signatureRChal : ℕ) < RN.nativeChallenges.base
  /-- The carrier's source challenges: the table's, the relation's, and the native ones renamed. -/
  chalCases : ∀ j, program.IsSourceChal j →
    j = RN.memberTableGamma ∨ j = RN.signatureRChal ∨ ∃ j', j = j' + RN.nativeChallenges.base
  /-- The carrier's source challenge `j + base` is the native source challenge `j`. -/
  chalIff : ∀ j, program.IsSourceChal (j + RN.nativeChallenges.base) ↔
    (CarrierHEmbed.nat program).IsSourceChal j
  /-- The native source challenges and their carrier challenges: one coordinate drawn from the
  same field. -/
  chalShape : ∀ j, (CarrierHEmbed.nat program).IsSourceChal j →
    (program.challenge (j + RN.nativeChallenges.base)).size = 1 ∧
    (program.challenge (j + RN.nativeChallenges.base)).sampler = .full ∧
    ((CarrierHEmbed.nat program).challenge j).size = 1 ∧
    ((CarrierHEmbed.nat program).challenge j).sampler = .full ∧
    program.chalField (j + RN.nativeChallenges.base) = (CarrierHEmbed.nat program).chalField j
  /-- The values the extractor reads (`c̃'`, `z`, `h`) read nothing from the run. -/
  projReads : ∀ v ∈ [(CarrierHEmbed.σ program).val (NN).cTildeOut, RN.z, RN.h],
    program.nodeReads program.fuel v = []
  /-- The values the relation's event reads (`w′`, the quotient, the high halves, `member.t1`,
  `member.a_hat`, `z`, the challenge bits) read nothing from the run. -/
  relReads : ∀ v ∈ [(RN.signatureW : ℕ), RN.signatureRelationQ, RN.signatureQ, RN.memberT1,
    RN.memberAHat, RN.z, RN.challengeC], program.nodeReads program.fuel v = []

set_option linter.unusedSectionVars false


/-! ## The native readers of domain `H` -/

section PullH

variable {program : RealizedProgram} [RN : MldsaRingCNames program] [CarrierHEmbed program]
  [CarrierAEmbed program]
  [MldsaCarrierRelation program] [MldsaRingStmt program] [TableSelect program]
  [MldsaCarrierFront program]
  {F0 FH : RealizedProgram.FieldInterp}

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

set_option hygiene false in
local notation "nat" => CarrierHEmbed.nat program

/-- **A native value of domain `H`'s core, read in the environment read as the native
program's**, is the carrier's renamed value. -/
theorem evalE_pullH (e : program.Env interp) {f v : ℕ} (hv : v ∈ hV) (i : ℕ) :
    (nat).evalE ((nat).reader (pullH e)) f (.leaf v) i =
      program.evalE (program.reader e) f (.leaf ((σH).val v)) i :=
  (congrFun (RealizedProgram.evalE_rename (CarrierHEmbed.embedding (program := program)) e
    (f := f) (e := .leaf v) rfl (by simp [Expr.directNodes, hv]) (by simp [Expr.refs])) i).symm

/-- **A native shared expression of domain `H`'s core, read in the environment read as the native
program's**, is the carrier's renamed one. -/
theorem evalE_ref_pullH (e : program.Env interp) {f k : ℕ} (hk : k ∈ CarrierHEmbed.R program) (i : ℕ) :
    (nat).evalE ((nat).reader (pullH e)) f (.ref k) i =
      program.evalE (program.reader e) f (.ref ((σH).ref k)) i :=
  (congrFun (RealizedProgram.evalE_rename (CarrierHEmbed.embedding (program := program)) e
    (f := f) (e := .ref k) rfl (by simp [Expr.directNodes]) (by simp [Expr.refs, hk])) i).symm

/-- The native `μ` bits are the carrier's renamed ones. -/
theorem muBits_pull (e : program.Env interp) (t : Fin (8 * 64)) :
    MLDSA44.muBits ((nat).reader (pullH e)) t =
      program.evalE (program.reader e) 1 (.leaf ((σH).val (NN).muOut)) t := by
  unfold MLDSA44.muBits
  rw [evalE_pullH e (CarrierHEmbed.readV (NN).muOut (by simp))]

/-- The native H's `w1` bits are the carrier's renamed ones. -/
theorem w1HBits_pull (e : program.Env interp) (t : Fin (8 * 768)) :
    MLDSA44.w1HBits ((nat).reader (pullH e)) t =
      program.evalE (program.reader e) 1 (.leaf ((σH).val (NN).w1)) t := by
  unfold MLDSA44.w1HBits
  rw [evalE_pullH e (CarrierHEmbed.readV (NN).w1 (by simp))]

/-- The native H's decoded support is the carrier's renamed shared expression. -/
theorem supH_pull (e : program.Env interp) (k : Fin 256) :
    MLDSA44.supH ((nat).reader (pullH e)) k =
      (interp 1).toNat (program.evalE (program.reader e) 1 (.ref ((σH).ref (NN).decodedSupport)) k)
          := by
  unfold MLDSA44.supH
  rw [evalE_ref_pullH e (CarrierHEmbed.readR (NN).decodedSupport (by simp))]

/-- The native H's decoded sign is the carrier's shared expression
`mac.equal.shape.left.shared.first.second.second.second`, the renamed sign. -/
theorem sgnH_pull (e : program.Env interp) (k : Fin 256) :
    MLDSA44.sgnH ((nat).reader (pullH e)) k =
      (interp 1).toNat (program.evalE (program.reader e) 1 (.ref RN.macEqualSign) k) := by
  unfold MLDSA44.sgnH
  rw [evalE_ref_pullH e (CarrierHEmbed.readR (NN).decodedSign (by simp)),
    RealizedProgram.evalE_ref MldsaRandomPoint.refsOrdered _ _ (k := RN.macEqualSign)
      MldsaCarrierFront.exprsLt.2.2.2.1,
    MldsaCarrierFront.exprSign]

end PullH

/-! ## The emulated readers of domain `A` -/

section PullA

variable {program : RealizedProgram} [CarrierAEmbed program] {F0 FH : RealizedProgram.FieldInterp}

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

set_option hygiene false in
local notation "emu" => CarrierAEmbed.emu program

/-- **An emulated value of domain `A`'s gadgets, read in the environment read as the emulated
program's**, is the carrier's renamed value. -/
theorem evalE_pullA (e : program.Env interp) {f v : ℕ} (hv : v ∈ aV) (i : ℕ) :
    (emu).evalE ((emu).reader (pullA e)) f (.leaf v) i =
      program.evalE (program.reader e) f (.leaf ((σA).val v)) i :=
  (congrFun (RealizedProgram.evalE_rename (CarrierAEmbed.embedding (program := program)) e
    (f := f) (e := .leaf v) rfl (by simp [Expr.directNodes, hv]) (by simp [Expr.refs])) i).symm

variable [RN : MldsaRingCNames program] [CarrierHEmbed program] [MldsaCarrierRelation program]
  [MldsaRingStmt program] [TableSelect program] [MldsaCarrierFront program]

/-- The emulated `z` is the carrier's. -/
theorem zVals_pullA (e : program.Env interp) (j : Fin _root_.MLDSA.mldsa44.l)
    (k : Fin _root_.MLDSA.ringDegree) :
    Emulated.zVals ((emu).reader (pullA e)) j k = zVals (program.reader e) j k := by
  unfold Emulated.zVals zVals
  rw [evalE_pullA e (CarrierAEmbed.readV (EN).z (by simp)), MldsaCarrierFront.valsA.1]

/-- The emulated extracted `z` is the carrier's. -/
theorem zOf_pullA (e : program.Env interp) :
    Emulated.zOf ((emu).reader (pullA e)) = zOf (program.reader e) := by
  unfold Emulated.zOf zOf
  simp only [zVals_pullA]

/-- The emulated extracted `w′` is the carrier's. -/
theorem wOf_pullA (e : program.Env interp) :
    Emulated.wOf ((emu).reader (pullA e)) = wOf (program.reader e) := by
  unfold Emulated.wOf wOf Emulated.wVals wVals
  simp only [evalE_pullA e (CarrierAEmbed.readV (EN).signatureW (by simp)),
      MldsaCarrierFront.valsA.2.2.2.1]

/-- The emulated challenge bits are the carrier's. -/
theorem cBits_pullA (e : program.Env interp) (k : Fin _root_.MLDSA.ringDegree) (s : Fin 2) :
    Emulated.cABits ((emu).reader (pullA e)) k s = cBits (program.reader e) k s := by
  unfold Emulated.cABits cBits
  rw [evalE_pullA e (CarrierAEmbed.readV (EN).challengeC (by simp)), MldsaCarrierFront.valsA.2.2.1]

/-- The emulated challenge polynomial is the carrier's. -/
theorem cPolyA_pullA (e : program.Env interp) :
    Emulated.cPolyA ((emu).reader (pullA e)) = cPoly (program.reader e) := by
  unfold Emulated.cPolyA cPoly
  simp only [cBits_pullA]

/-- The emulated `hint.w1` bits are the carrier's (`hint.w1`). -/
theorem w1ABits_pullA (e : program.Env interp) (t : Fin (8 * 768)) :
    Emulated.w1ABits ((emu).reader (pullA e)) t =
      program.evalE (program.reader e) 0 (.leaf RN.hintW1) t := by
  unfold Emulated.w1ABits
  rw [evalE_pullA e (CarrierAEmbed.readV (EN).hintW1 (by simp)), MldsaCarrierFront.valsA.2.2.2.2]

/-- The emulated hint is the carrier's (`h`). -/
theorem hVals_pullA (e : program.Env interp) (i : Fin MLDSA44.Native.Rows.nRows)
    (k : Fin MLDSA44.Native.Rows.deg) :
    Emulated.hVals ((emu).reader (pullA e)) i k =
      program.evalE (program.reader e) 0 (.leaf RN.h)
        ((i : ℕ) * 256 + k) := by
  unfold Emulated.hVals
  rw [evalE_pullA e (CarrierAEmbed.readV (EN).h (by simp)), MldsaCarrierFront.valsA.2.1]

/-- **Domain `A`'s gadgets hold in the environment read as the emulated program's**
(`Emulated.EASat`), where the carrier's source program holds (`aSat`). -/
theorem eaSat {e : program.Env interp} (hs : program.SourceSatAt e) :
    Emulated.EASat (pullA e) :=
  ⟨fun p hp => aSat hs p hp⟩

end PullA

end GordieHowe.MLDSA44.Ring.Carrier
