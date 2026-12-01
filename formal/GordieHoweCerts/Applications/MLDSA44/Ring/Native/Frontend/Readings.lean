-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Ring.Native.Frontend.Statement
public import GordieHowe.Applications.MLDSA44.Ring.Native.Frontend.Relation
public import GordieHowe.Applications.MLDSA44.Ring.Native.Frontend.Embed
public import GordieHowe.Applications.MLDSA44.Ring.Table
public import GordieHoweCerts.Applications.MLDSA44.Native.Frontend.Algebra

@[expose] public section

/-!
# GordieHowe frontend: the readings of the native ML-DSA-44 ring programs

The facts of a native ML-DSA-44 ring program (`lib/gordiehowe/examples/rings/mldsa_ring.h`,
`mldsa_ring_native.h`) its frontend's composition reads, beyond the embedding of the native
proof of possession's parts (`MldsaRingEmbed`), the signature relation (`MldsaRingRelation`), the
statement values (`MldsaRingStmt`) and the public table's selection
(`GordieHowe.RealizedProgram.TableSelect`):

* **The program facts** (`MldsaRingFront`, decided per program): the committed `μ` (`member.mu`),
  the hint (`h`), the UseHint output (`hint.w1`), domain `H`'s `μ` and `w1` bit views; the table's
  shape; the record (`member.a_hat ‖ member.t1 ‖` the `24` limbs of the zero-extended `μ` bits);
  `member.mu.boolean`; the crossing `mac.equal` (`cross(H, x, A, y)` with `x` the shared
  expression `mac.equal.shape.left`, H's `μ ‖ w1 ‖` the decoded challenge's support and sign
  alternately, and `y` the shared expression `mac.equal.shape.right`, A's
  `member.mu ‖ hint.w1 ‖ challenge.c`); the renaming's values; the typed values of domain `H`'s
  core; the challenges (the ring's challenge `j + base` is the native program's `j`, `base` the
  first native challenge's image).
* **The native readers at the ring's environment** (`evalE_pull`, `zOf_pull`, `wOf_pull`,
  `cPolyA_pull`, `supH_pull`, `sgnH_pull`, …): the native frontend's readers in the environment
  read as the native program's are the ring program's readers at the renamed values.
* **Domain `H`'s core and domain `A`'s gadgets** (`hSatCore`, `aSatNat`): the native frontend's
  `HSatCore` and `ASat` in that environment, where the ring's source program holds.
* **The record** (`rec_aHat`, `rec_t1`, `rec_mu`, `record_row`): the selection
  (`TableSelect.record_eq_of_not_bad`) makes the record row `idx` of the statement; at a
  statement holding a ring's rows (`RowsOf`) the committed `â` and `t̂` are the key's
  (`aHatVals_eq`, `t1HatVals_eq`) and the committed `μ` bits are those of the key's `μ`
  (`muA_eq`, through the limbs: the record's limb is `Σ_b 2^b μ_{22 l + b}`, a natural below
  `2^22 < q`).
* **The crossing** (`RingCrossAt`, `ringCross`): `mac.equal` gives A's `μ`, `w1` and challenge bits
  read as naturals equal to H's, where H's decoded support and sign are bits; `crossAt_pull`: the
  native frontend's crossing (`MLDSA44.CrossAt`) in the environment read as the native
  program's.
-/

namespace GordieHowe.MLDSA44.Ring.Native

open GordieHowe.Bits GordieHowe.Ring RealizedProgram

set_option hygiene false in
local notation "NN" => MldsaRingEmbed.natNames (program := program)

/-- **The program facts of a native ML-DSA-44 ring program's frontend** (decided per program, at
the ring's names): the table's shape (the record `member.select`'s shared expression, the column
blocks `ring.keys`, `ring.mu`, the identity row map, `64` rows and `6` index bits, the challenge
`member.table.gamma`); the record's expressions (the `512` `μ` bits of `member.mu` and `15`
zeros; `â ‖ t̂ ‖` the `24` limbs `fromDigits 22 2`); `member.mu.boolean`; the crossing
`mac.equal` of its two shared expressions, their parts and index maps; the renaming's values,
the typed values of domain `H`'s core, the challenges and the values the extractor reads. -/
class MldsaRingFront (program : RealizedProgram) [RN : MldsaRingNNames program]
    [MldsaRingEmbed program] [MldsaRingRelation program] [MldsaRingStmt program]
    [TableSelect program] : Prop where
  /-- The table's shape. -/
  shape : (TableSelect.shape program).dom = RN.domainA ∧
    (TableSelect.shape program).chal = RN.memberTableGamma ∧
    (TableSelect.shape program).mOne = 8380416 ∧ (TableSelect.shape program).zero = RN.constZero ∧
    (TableSelect.shape program).record = .ref RN.memberRecord ∧
    (TableSelect.shape program).parts = [((RN.ringKeys : ℕ), 5120), ((RN.ringMu : ℕ), 24)] ∧
    (TableSelect.shape program).map = nativeMap ∧ (TableSelect.shape program).rows = 64 ∧
    (TableSelect.shape program).bits = 6
  /-- Domain `A` is field `0`, domain `H` field `1`. -/
  domains : program.domainField RN.domainA = 0 ∧ program.domainField RN.domainH = 1
  /-- The program has the crossing's shared expressions, `mac.equal`'s left after its right. -/
  ltCross : (RN.macEqualRight : ℕ) < RN.macEqualLeft ∧
    (RN.macEqualLeft : ℕ) < program.exprs.length
  /-- The program has the record's shared expressions. -/
  recordLt : (RN.memberMuPadded : ℕ) < program.exprs.length ∧
    (RN.memberRecord : ℕ) < program.exprs.length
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
  exprH : ∃ m : IndexMap, program.expr RN.macEqualLeft = .reindex m (concatR (.leaf RN.mu)
      [.leaf RN.w1, .ref ((MldsaRingEmbed.σ program).ref (NN).decodedSupport),
        .ref ((MldsaRingEmbed.σ program).ref (NN).decodedSignAlias)]) ∧
    (∀ t < 6656, m.entry t = t) ∧ (∀ k < 256, m.entry (6656 + 2 * k) = 6656 + k) ∧
    (∀ k < 256, m.entry (6656 + (2 * k + 1)) = 6912 + k)
  /-- The crossing's `y`: A's `μ`, `w1` and challenge bits, in order. -/
  exprA : ∃ m : IndexMap, program.expr RN.macEqualRight = .reindex m (concatR (.leaf RN.memberMu)
      [.leaf RN.hintW1, .leaf RN.challengeC]) ∧ ∀ t < 7168, m.entry t = t
  /-- The crossing's lengths. -/
  lens : program.exprLen (.ref RN.macEqualLeft) = 7168 ∧ (program.value RN.mu).size = 512 ∧
    (program.value RN.w1).size = 6144 ∧
    program.exprLen (.ref ((MldsaRingEmbed.σ program).ref (NN).decodedSupport)) = 256 ∧
    program.exprLen (.ref ((MldsaRingEmbed.σ program).ref (NN).decodedSignAlias)) = 256 ∧
    (program.value RN.hintW1).size = 6144
  /-- Domain `H`'s `μ` and `w1` are bit views. -/
  bitViews : program.isBitView RN.mu = true ∧ program.isBitView RN.w1 = true
  /-- The renaming's values: the native `z`, `h`, `challenge.c`, `signature.w`, `hint.w1`,
  H's `w1` and `μ`. -/
  vals : (MldsaRingEmbed.σ program).val (NN).z = RN.z ∧
    (MldsaRingEmbed.σ program).val (NN).h = RN.h ∧
    (MldsaRingEmbed.σ program).val (NN).challengeC = RN.challengeC ∧
    (MldsaRingEmbed.σ program).val (NN).signatureW = RN.signatureW ∧
    (MldsaRingEmbed.σ program).val (NN).hintW1 = RN.hintW1 ∧
    (MldsaRingEmbed.σ program).val (NN).w1 = RN.w1 ∧
    (MldsaRingEmbed.σ program).val (NN).muOut = RN.mu
  /-- The renamed typed values of domain `H`'s core are node-typed source values. -/
  typedCore : ∀ v ∈ (NN).hTypedCoreValues,
    (MldsaRingEmbed.σ program).val v < program.values.length ∧
      program.IsSourceValue ((MldsaRingEmbed.σ program).val v) ∧
      (program.value ((MldsaRingEmbed.σ program).val v)).typeSource = .node
  /-- The native challenge `j` is the ring's challenge `j + base`, `base` the first of the native
  challenges' images (the table's `γ` and the signature relation's `r` come first). -/
  chalSucc : ∀ j, (MldsaRingEmbed.σ program).chal j = j + RN.nativeChallenges.base
  /-- The table's challenge is a source challenge. -/
  chal0 : program.IsSourceChal RN.memberTableGamma
  /-- The table's challenge is below the native challenges. -/
  gammaLt : (RN.memberTableGamma : ℕ) < RN.nativeChallenges.base
  /-- The signature relation's challenge is a source challenge, distinct from the table's and
  below the native challenges. -/
  chalR : program.IsSourceChal RN.signatureRChal ∧
    (RN.signatureRChal : ℕ) ≠ RN.memberTableGamma ∧
    (RN.signatureRChal : ℕ) < RN.nativeChallenges.base
  /-- The values the relation's rows read read nothing from the run. -/
  relReads : ∀ v ∈ [(RN.signatureW : ℕ), RN.signatureQ, RN.memberT1, RN.memberAHat, RN.z,
      RN.challengeC], program.nodeReads program.fuel v = []
  /-- The ring's source challenges: the table's, the relation's, and the native ones renamed. -/
  chalCases : ∀ j, program.IsSourceChal j →
    j = RN.memberTableGamma ∨ j = RN.signatureRChal ∨ ∃ j', j = j' + RN.nativeChallenges.base
  /-- The ring's source challenge `j + base` is the native source challenge `j`. -/
  chalIff : ∀ j, program.IsSourceChal (j + RN.nativeChallenges.base) ↔
    (MldsaRingEmbed.nat program).IsSourceChal j
  /-- The native source challenges and their ring challenges: one coordinate drawn from the same
  field. -/
  chalShape : ∀ j, (MldsaRingEmbed.nat program).IsSourceChal j →
    (program.challenge (j + RN.nativeChallenges.base)).size = 1 ∧
    (program.challenge (j + RN.nativeChallenges.base)).sampler = .full ∧
    ((MldsaRingEmbed.nat program).challenge j).size = 1 ∧
    ((MldsaRingEmbed.nat program).challenge j).sampler = .full ∧
    program.chalField (j + RN.nativeChallenges.base) = (MldsaRingEmbed.nat program).chalField j
  /-- The values the extractor reads (`c̃'`, `z`, `h`) read nothing from the run. -/
  projReads : ∀ v ∈ [(MldsaRingEmbed.σ program).val (NN).cTildeOut,
    (MldsaRingEmbed.σ program).val (NN).z, (MldsaRingEmbed.σ program).val (NN).h],
    program.nodeReads program.fuel v = []

/-- **The rows' natural row map is the identity**: a map of identity leaves applied to a row is
the row, below the map's width. -/
theorem rowApply_id {K : Type*} [Field K] (dec : ℕ → K) :
    ∀ (m : List RowLeaf), (∀ l ∈ m, l.ntt = false) → ∀ (row : ℕ → K) {c : ℕ},
      c < mapWidth m → rowApply dec m row c = row c
  | [], _, _, c, hc => by simp [mapWidth] at hc
  | l :: ls, hm, row, c, hc => by
    rw [rowApply]
    by_cases h : c < l.n
    · rw [if_pos h, RowLeaf.apply, if_neg (by rw [hm l (by simp)]; decide)]
    · rw [if_neg h, rowApply_id dec ls (fun l' hl' => hm l' (by simp [hl'])) _
        (by rw [mapWidth_cons] at hc; omega)]
      congr 1
      omega

/-- The native row map has `5144` cells, all of identity leaves. -/
theorem nativeMap_facts : mapWidth nativeMap = 5144 ∧ ∀ l ∈ nativeMap, l.ntt = false := by
  decide +kernel

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [RN : MldsaRingNNames program] [MldsaRingEmbed program]
  [MldsaRingRelation program]
  [MldsaRingStmt program] [TableSelect program] [MldsaRingFront program]
  {F0 FH : RealizedProgram.FieldInterp}

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

set_option hygiene false in
local notation "nat" => MldsaRingEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaRingEmbed.σ program

set_option hygiene false in
local notation "ringV" => MldsaRingEmbed.V program

set_option hygiene false in
local notation "ringR" => MldsaRingEmbed.R program

set_option hygiene false in
local notation "predMap" => MldsaRingEmbed.pred program

/-! ## The native readers at the ring's environment -/

section Pull

/-- **A native value of the parts, read in the environment read as the native program's**, is
the ring's renamed value. -/
theorem evalE_pull (e : program.Env interp) {f v : ℕ} (hv : v ∈ ringV) (i : ℕ) :
    (nat).evalE ((nat).reader (pull e)) f (.leaf v) i =
      program.evalE (program.reader e) f (.leaf ((σ).val v)) i :=
  (congrFun (RealizedProgram.evalE_rename (MldsaRingEmbed.embedding (program := program)) e
    (f := f) (e := .leaf v) rfl (by simp [Expr.directNodes, hv]) (by simp [Expr.refs])) i).symm

/-- **A native shared expression of the parts, read in the environment read as the native
program's**, is the ring's renamed one. -/
theorem evalE_ref_pull (e : program.Env interp) {f k : ℕ} (hk : k ∈ ringR) (i : ℕ) :
    (nat).evalE ((nat).reader (pull e)) f (.ref k) i =
      program.evalE (program.reader e) f (.ref ((σ).ref k)) i :=
  (congrFun (RealizedProgram.evalE_rename (MldsaRingEmbed.embedding (program := program)) e
    (f := f) (e := .ref k) rfl (by simp [Expr.directNodes]) (by simp [Expr.refs, hk])) i).symm

/-- The native `z` is the ring's. -/
theorem zVals_pull (e : program.Env interp) (j : Fin _root_.MLDSA.mldsa44.l)
    (k : Fin _root_.MLDSA.ringDegree) :
    MLDSA44.zVals ((nat).reader (pull e)) j k = zVals (program.reader e) j k := by
  unfold MLDSA44.zVals zVals
  rw [evalE_pull e (MldsaRingEmbed.readV (NN).z (by simp [MldsaNNamesFacts.ringReadValues_eq])),
    MldsaRingFront.vals.1]

/-- The native extracted `z` is the ring's. -/
theorem zOf_pull (e : program.Env interp) :
    MLDSA44.zOf ((nat).reader (pull e)) = zOf (program.reader e) := by
  unfold MLDSA44.zOf zOf
  simp only [zVals_pull]

/-- The native `w'` is the ring's. -/
theorem wOf_pull (e : program.Env interp) :
    MLDSA44.wOf ((nat).reader (pull e)) = wOf (program.reader e) := by
  unfold MLDSA44.wOf wOf MLDSA44.wVals wVals
  simp only [evalE_pull e
    (MldsaRingEmbed.readV (NN).signatureW (by simp [MldsaNNamesFacts.ringReadValues_eq])),
    MldsaRingFront.vals.2.2.2.1]

/-- The native challenge bits are the ring's. -/
theorem cABits_pull (e : program.Env interp) (k : Fin _root_.MLDSA.ringDegree) (s : Fin 2) :
    MLDSA44.cABits ((nat).reader (pull e)) k s = cBits (program.reader e) k s := by
  unfold MLDSA44.cABits cBits
  rw [evalE_pull e
    (MldsaRingEmbed.readV (NN).challengeC (by simp [MldsaNNamesFacts.ringReadValues_eq])),
    MldsaRingFront.vals.2.2.1]

/-- The native challenge polynomial is the ring's. -/
theorem cPolyA_pull (e : program.Env interp) :
    MLDSA44.cPolyA ((nat).reader (pull e)) = cPoly (program.reader e) := by
  unfold MLDSA44.cPolyA cPoly
  simp only [cABits_pull]

/-- The native `hint.w1` bits are the ring's. -/
theorem w1ABits_pull (e : program.Env interp) (t : Fin (8 * 768)) :
    MLDSA44.w1ABits ((nat).reader (pull e)) t =
      program.evalE (program.reader e) 0 (.leaf RN.hintW1) t := by
  unfold MLDSA44.w1ABits
  rw [evalE_pull e (MldsaRingEmbed.readV (NN).hintW1
      (by simp [MldsaNNamesFacts.ringReadValues_eq])),
    MldsaRingFront.vals.2.2.2.2.1]

/-- The native H's `w1` bits are the ring's. -/
theorem w1HBits_pull (e : program.Env interp) (t : Fin (8 * 768)) :
    MLDSA44.w1HBits ((nat).reader (pull e)) t =
      program.evalE (program.reader e) 1 (.leaf RN.w1) t := by
  unfold MLDSA44.w1HBits
  rw [evalE_pull e (MldsaRingEmbed.readV (NN).w1 (by simp [MldsaNNamesFacts.ringReadValues_eq])),
    MldsaRingFront.vals.2.2.2.2.2.1]

/-- The native `μ` bits are the ring's domain `H` `μ`. -/
theorem muBits_pull (e : program.Env interp) (t : Fin (8 * 64)) :
    MLDSA44.muBits ((nat).reader (pull e)) t =
      program.evalE (program.reader e) 1 (.leaf RN.mu) t := by
  unfold MLDSA44.muBits
  rw [evalE_pull e (MldsaRingEmbed.readV (NN).muOut (by simp [MldsaNNamesFacts.ringReadValues_eq])),
    MldsaRingFront.vals.2.2.2.2.2.2]

/-- The native H's decoded support is the ring's renamed shared expression. -/
theorem supH_pull (e : program.Env interp) (k : Fin 256) :
    MLDSA44.supH ((nat).reader (pull e)) k =
      (interp 1).toNat (program.evalE (program.reader e) 1 (.ref ((σ).ref (NN).decodedSupport)) k)
          := by
  unfold MLDSA44.supH
  rw [evalE_ref_pull e (MldsaRingEmbed.readR (NN).decodedSupport (by simp))]

variable [MLDSA44.MldsaHCross nat] in
/-- The native H's decoded sign is the ring's renamed shared expression `σ.ref` of the native
alias of the sign (`MldsaNNames.decodedSignAlias`, whose body is the sign's reference). -/
theorem sgnH_pull (e : program.Env interp) (k : Fin 256) :
    MLDSA44.sgnH ((nat).reader (pull e)) k =
      (interp 1).toNat (program.evalE (program.reader e) 1 (.ref ((σ).ref (NN).decodedSignAlias)) k)
          := by
  unfold MLDSA44.sgnH
  rw [← evalE_ref_pull e (k := (NN).decodedSignAlias)
      (MldsaRingEmbed.readR (NN).decodedSignAlias (by simp)),
    RealizedProgram.evalE_ref MLDSA44.MldsaHCross.refsOrdered _ _
      MLDSA44.MldsaHCross.decodedSignAlias_lt, MLDSA44.MldsaHCross.decodedSignAlias_eq]

/-- **Domain `H`'s core holds in the environment read as the native program's**, where the ring
source program holds: the predicates of the core's run (`hPreds_pull`) and the typed values. -/
theorem hSatCore {e : program.Env interp} (hs : program.SourceSatAt e) :
    MLDSA44.HSatCore (pull e) where
  preds := hPreds_pull hs
  types v hv i hi := by
    obtain ⟨hl, hsrc, hts⟩ := MldsaRingFront.typedCore (program := program) v hv
    have hvV : (v : ℕ) ∈ ringV := MldsaRingEmbed.readV v (MldsaNNamesFacts.ringRead_of_core hv)
    refine RealizedProgram.inType_pullEnv MldsaRingEmbed.embedding e hvV
      (hs.types _ hl hsrc hts i ?_)
    rw [((MldsaRingEmbed.embedding (program := program)).vals v hvV).2.2.2.1]
    exact hi

/-- **Domain `A`'s gadgets hold in the environment read as the native program's**, where the ring
source program holds (`aSat`). -/
theorem aSatNat {e : program.Env interp} (hs : program.SourceSatAt e) :
    MLDSA44.Native.ASat (pull e) :=
  ⟨aSat hs⟩

end Pull

end GordieHowe.MLDSA44.Ring.Native
