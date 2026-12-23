-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Program
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Params
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Structure
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Cert
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Derivs
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Honest.Nodes
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.H
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.A
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.HLink
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.FieldTable
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Data
public import GordieHowe.Language.ProgramCheck
public import GordieHowe.Language.Realizations.Circuit.LoadNative
import all GordieHoweCerts.Generated.Test.LinkExact.V2Params.Program

@[expose] public section

/-!
# The edits of the tampered small exact link (`GordieHoweTest.LinkTampered`)

One-field edits of the exported small exact linked system, each locating its field by structure.
-/

namespace GordieHoweTest.LinkTampered

open GordieHowe RealizedProgram GordieHowe.GKR.Rel GordieHowe.GKR.Certificate GordieHowe.GKR.Fold
open GordieHowe.Generated.Test.LinkExact.V2Params

/-- The program. -/
abbrev ir : RealizedProgram := Program.program

/-- The link's site: its predicate, cross-field `equal` and realization. -/
def site : ℕ × CrossPred × LinkRealization := ir.linkSites.headD default

/-- The linked values `X_A`: the link's `y` operand's leaves. -/
def xa : List ℕ := site.2.1.y.plainLeaves?.getD []

/-- The circuit holding a `.linked` block (A's). -/
def linkedCircuit : ℕ :=
  ((List.range ir.circuits.length).find? fun c =>
    (ir.circuit c).inputs.any fun | .linked .. => true | _ => false).getD 0

/-- The blocks with the first committed block made a linked block. -/
def committedToLinked : List InputBlock → List InputBlock
  | [] => []
  | .committed v a n :: r => .linked v a n :: r
  | b :: r => b :: committedToLinked r

/-- The data with program `p`. -/
noncomputable def withProgram (p : RealizedProgram) : ProgramData := { data with program := p }

/-- The data with circuit `c`'s certificate edited by `f`. -/
noncomputable def withCert (c : ℕ) (f : CircuitData → CircuitData) : ProgramData :=
  { data with circuits := data.circuits.map fun cd => cond (cd.c == c) (f cd) cd }

/-- A `.linked` block over a committed value: A's first committed block. -/
noncomputable def linkedOverCommitted : ProgramData :=
  withProgram { ir with circuits := ir.circuits.modify linkedCircuit fun C =>
    { C with inputs := committedToLinked C.inputs } }

/-- The first link tree record of the entries with its shared-bits block moved by one. -/
def shiftShared : List EntryCert → List EntryCert
  | [] => []
  | e :: r =>
    match e.fam with
    | some (.linkTree lt) => { e with fam := some (.linkTree { lt with shared := lt.shared + 1 }) } :: r
    | _ => e :: shiftShared r

/-- The link tree record's `X_H` block shifted by one. -/
noncomputable def sharedShifted : ProgramData :=
  withCert site.2.2.circuit fun cd => { cd with entries := shiftShared cd.entries }

/-- A trie's chunk `k` edited by `f`. -/
def ntreeModify : NTree → ℕ → (ℕ → ℕ) → NTree
  | .nil, _, _ => .nil
  | .leaf c, _, f => .leaf (f c)
  | .node l r, k, f =>
    cond (k % 2 == 0) (.node (ntreeModify l (k / 2) f) r) (.node l (ntreeModify r (k / 2) f))

/-- Entry `i` of a `w`-bit packed table set to `v`. -/
def setCell (w : ℕ) (T : GordieHowe.GKR.Certificate.Table) (i v : ℕ) : GordieHowe.GKR.Certificate.Table :=
  match T with
  | .ident => .ident
  | .packed e t => .packed e (ntreeModify t (i >>> e) fun ch =>
      let s := (i % 2 ^ e) * w
      ch - field w ch (i % 2 ^ e) * 2 ^ s + v * 2 ^ s)

/-- The bound of the constant indices searched. -/
def constBound : ℕ := 2 ^ 16

/-- The link circuit's first quotient coefficient `Q^(2^0) − 1`, in its code arithmetic. -/
def quotCoef (cd : CircuitData) : ℕ :=
  (linkQuotCoefs GKR.HLink.ar cd site.2.2 (ir.charOf (ir.domainField site.2.1.dy))).headD 0

/-- The link circuit's constant of the first quotient coefficient changed (by `1` in its code). -/
noncomputable def quotCoefChanged : ProgramData :=
  withCert site.2.2.circuit fun cd =>
    match (List.range constBound).find? (fun i => cd.consts.code i == quotCoef cd) with
    | some i => { cd with consts := { cd.consts with
        table := setCell cd.consts.width cd.consts.table i (quotCoef cd ^^^ 1) } }
    | none => cd

/-- The first GKR-placed predicate reading `X_A`. -/
def affineReader : ℕ :=
  ((List.range ir.predicates.length).find? fun q =>
    match (ir.predicate q).body with
    | .equal _ l r (.gkr _) => (ir.exprNodes l ++ ir.exprNodes r).any xa.contains
    | _ => false).getD 0

/-- `X_A` read by an affine row: that predicate placed `.affine`. -/
noncomputable def readByAffine : ProgramData :=
  withProgram { ir with predicates := ir.predicates.modify affineReader fun q =>
    match q.body with
    | .equal d l r _ => { q with body := .equal d l r .affine }
    | _ => q }

/-- The first predicate that is a field `equal`, no link. -/
def plainPred : ℕ :=
  ((List.range ir.predicates.length).find? fun q =>
    match (ir.predicate q).body with
    | .equal .. => true
    | _ => false).getD 0

/-- A `link` step cited for a predicate that is no link: its derivation the one step. -/
noncomputable def linkStepElsewhere : ProgramData :=
  { data with hints := { data.hints with derivs := { data.hints.derivs with
      derivs := ((data.hints.derivs.derivs.filter fun (e : ℕ × List Step) => e.1 != plainPred) ++
        [(plainPred, [Step.link])]).mergeSort fun a b => a.1 ≤ b.1 } } }

end GordieHoweTest.LinkTampered
