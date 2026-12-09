-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationWireSwitchOpening
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatColumnTransport
public import GordieHowe.ProofSystem.Folding.AggregationVariablePairProtocol
public import GordieHowe.ProofSystem.Folding.SwitchTerminalOmission

@[expose] public section

/-!
# A/H stage ports for native recursive-switch openings

The field and stage fix the 32-byte scalar codec, the typed parent table,
the four actual sumcheck challenges, and the fixed or variable query set.
The wire path is decoded by `AggregationWireSwitchOpening.parseNative` and
checked by the existing compressed Merkle checker. The relation between a
received Merkle root digest and the typed table remains an explicit premise:
the algebraic IOP transcript carries field cells, while spBCS carries a
separate root write.
-/

namespace GordieHowe.Folding.AggregationWireSwitchStage

open GordieHowe GordieHowe.IOP GordieHowe.SPBCS GordieHowe.QROM
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatSemantics
open scoped Classical

variable {K : Type} [Field K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

def queryPositions (f : Full state d sh q) (s : Fin d) : List ℕ :=
  (((queryVal state d sh q f.challenges s).val.sort (· ≤ ·)).map Fin.val)

theorem queryPositions_length (f : Full state d sh q) (s : Fin d) :
    (queryPositions state d sh q f s).length = q s := by
  simp [queryPositions, Finset.length_sort, queryVal_card]

theorem queryPositions_valid (f : Full state d sh q) (s : Fin d)
    (hpow : ∃ h, sh.nodeN state.O.n s.castSucc = 2 ^ h)
    (hq : 0 < q s) :
    AggregationWireSwitchOpening.Valid
      (sh.nodeN state.O.n s.castSucc)
      (queryPositions state d sh q f s) := by
  let Q := (queryVal state d sh q f.challenges s).val
  refine ⟨hpow, ?_, ?_, ?_⟩
  · intro he
    have hl := queryPositions_length state d sh q f s
    rw [he] at hl
    simp at hl
    omega
  · change List.Pairwise (· < ·) ((Q.sort (· ≤ ·)).map Fin.val)
    exact List.Pairwise.map Fin.val (fun _ _ h => h)
      Q.sortedLT_sort.pairwise
  · intro j hj
    change j ∈ (Q.sort (· ≤ ·)).map Fin.val at hj
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hj
    exact v.isLt

/-- Read the selected position back as a typed column index. -/
def queryIndex (f : Full state d sh q) (s : Fin d)
    (p : Fin (queryPositions state d sh q f s).length) :
    Fin (sh.nodeN state.O.n s.castSucc) := by
  let js := queryPositions state d sh q f s
  have hm : js.get p ∈ js := List.get_mem js p
  have hlt : js.get p < sh.nodeN state.O.n s.castSucc := by
    obtain ⟨v, -, hv⟩ := List.mem_map.mp hm
    exact hv ▸ v.isLt
  exact ⟨js.get p, hlt⟩

/-- The four challenges are read from the actual alternating sumcheck
rounds, including at the terminal stage. -/
def point (f : Full state d sh q) (s : Fin d) : Fin 4 → K :=
  SwitchVariableFlatRead.point state d sh q (f (.here PUnit.unit)) s

/-- The native `switch_mle` result for one decoded sixteen-row column.
`PolyTest.Fold.mle` is the existing GH multilinear column checker. -/
def observed (f : Full state d sh q) (s : Fin d)
    (v : (Fin ((queryPositions state d sh q f s).length * 16) → K) ×
      (Fin (Multiproof.sibNodes
        (sh.nodeN state.O.n s.castSucc)
        (queryPositions state d sh q f s)).length → Digest 32))
    (p : Fin (queryPositions state d sh q f s).length) : K :=
  PolyTest.Fold.mle (AggregationWireSwitchOpening.column v.1 p)
    (point state d sh q f s)

/-- The observed terminal value is exactly the C++ four-round high-to-low
`switch_mle` evaluation, not just an abstract multilinear evaluation. -/
theorem observed_eq_nativeFold (f : Full state d sh q) (s : Fin d)
    (v : (Fin ((queryPositions state d sh q f s).length * 16) → K) ×
      (Fin (Multiproof.sibNodes
        (sh.nodeN state.O.n s.castSucc)
        (queryPositions state d sh q f s)).length → Digest 32))
    (p : Fin (queryPositions state d sh q f s).length) :
    observed state d sh q f s v p =
      SwitchTerminalOmission.nativeFold 4
        (AggregationWireSwitchOpening.column v.1 p)
        (point state d sh q f s) := by
  exact (SwitchTerminalOmission.nativeFold_eq_mle 4 _ _).symm

/-- A decoded column equal to the typed committed parent column gives
exactly the terminal query value checked by `ConstrainedSwitch.received`. -/
theorem observed_eq_received (f : Full state d sh q) (s : Fin d)
    (v : (Fin ((queryPositions state d sh q f s).length * 16) → K) ×
      (Fin (Multiproof.sibNodes
        (sh.nodeN state.O.n s.castSucc)
        (queryPositions state d sh q f s)).length → Digest 32))
    (hcols : ∀ p, AggregationWireSwitchOpening.column v.1 p =
      SwitchVariableFlatRead.parentColumns state d sh q (f (.here PUnit.unit)) s
        (queryIndex state d sh q f s p))
    (p : Fin (queryPositions state d sh q f s).length) :
    observed state d sh q f s v p =
      ConstrainedSwitch.received (parentTable state d sh q f s)
        (point state d sh q f s) (queryIndex state d sh q f s p) := by
  exact congrArg (fun word => PolyTest.Fold.mle word (point state d sh q f s)) (hcols p)

/-- The SHA root of the complete typed parent table at this stage. This is
the value a matching spBCS tree write must carry. -/
def typedRoot (FB : Codec.FieldBytes K 32) (f : Full state d sh q) (s : Fin d) :
    Digest 32 :=
  MerkleTree.root
    (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 512) (extra := 0))
    (sh.nodeN state.O.n s.castSucc)
    (fun j =>
      { salt := Fin.elim0
        column := Bytes.ofList
          ((V2ResponseReplay.rawFieldArray FB 16).ser
            (if hj : j < sh.nodeN state.O.n s.castSucc then
              SwitchVariableFlatRead.parentColumns state d sh q
                (f (.here PUnit.unit)) s ⟨j, hj⟩
             else fun _ => 0)) })

/-- The exact field-stage reader: `q s` sorted sampled positions determine
both the number of canonical 32-byte column cells and the path length. -/
def read (FB : Codec.FieldBytes K 32) (f : Full state d sh q) (s : Fin d)
    (raw : List Byte) :=
  AggregationWireSwitchOpening.parseNative FB
    (sh.nodeN state.O.n s.castSucc)
    (queryPositions state d sh q f s) raw

/-- Terminal-stage handoff from the native byte reader to the typed field
table and the existing multiproof check. The two substantive remaining
bindings are explicit: the root written by spBCS equals `typedRoot`, and
each selected decoded column equals the committed typed stage column. -/
theorem terminal_read (FB : Codec.FieldBytes K 32)
    (f : Full state d sh q) (s : Fin d) (_last : s.val + 1 = d)
    (rootWrite : Digest 32) {raw tail : List Byte}
    {v : (Fin ((queryPositions state d sh q f s).length * 16) → K) ×
      (Fin (Multiproof.sibNodes (sh.nodeN state.O.n s.castSucc)
        (queryPositions state d sh q f s)).length → Digest 32)}
    (ok : read state d sh q FB f s raw = some (v, tail))
    (hrootWrite : rootWrite = typedRoot state d sh q FB f s)
    (hrootCheck : (Multiproof.treeProg (kS := 0) (e := 0)
        (sh.nodeN state.O.n s.castSucc)
        (queryPositions state d sh q f s)
        (AggregationWireSwitchOpening.leaves FB v.1)
        (AggregationWireSwitchOpening.path v.2)).run
          (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 512) (extra := 0)) =
            some rootWrite)
    (hcols : ∀ p, AggregationWireSwitchOpening.column v.1 p =
      SwitchVariableFlatRead.parentColumns state d sh q (f (.here PUnit.unit)) s
        (queryIndex state d sh q f s p)) :
    raw = (AggregationWireSwitchOpening.reader FB
      (sh.nodeN state.O.n s.castSucc)
      (queryPositions state d sh q f s)).ser v ++ tail ∧
    (Multiproof.format : MerkleFormat 32 0 0 512 0).Check
      V2WalletHash.oracle (sh.nodeN state.O.n s.castSucc)
      (typedRoot state d sh q FB f s) (queryPositions state d sh q f s)
      (AggregationWireSwitchOpening.leaves FB v.1)
      (AggregationWireSwitchOpening.path v.2) ∧
    ∀ p, observed state d sh q f s v p =
      ConstrainedSwitch.received (parentTable state d sh q f s)
        (point state d sh q f s) (queryIndex state d sh q f s p) := by
  have hv := AggregationWireSwitchOpening.parseNative_valid FB ok
  have hrootCheck' : (Multiproof.treeProg (kS := 0) (e := 0)
        (sh.nodeN state.O.n s.castSucc)
        (queryPositions state d sh q f s)
        (AggregationWireSwitchOpening.leaves FB v.1)
        (AggregationWireSwitchOpening.path v.2)).run
          (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 512) (extra := 0)) =
            some (typedRoot state d sh q FB f s) := by
    rw [← hrootWrite]
    exact hrootCheck
  have hcheck := (AggregationWireSwitchOpening.check_iff_root FB hv.1
    (typedRoot state d sh q FB f s) v.1 v.2).mpr hrootCheck'
  exact ⟨(AggregationWireSwitchOpening.reader FB _ _).ser_parse hv.2,
    hcheck, fun p => observed_eq_received state d sh q f s v hcols p⟩

/-! ### The two actual 32-byte aggregate branches -/

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : WalletPairGame.Pair A H b m)
  (L : AggregationVariablePairProtocol.Schedule A (AggregationVariablePairProtocol.Odd P))
  (R : AggregationVariablePairProtocol.Schedule H (AggregationVariablePairProtocol.Binary P))

open AggregationVariablePairProtocol
open GordieHowe.Folding.ProjectedQuadratics

/-- The exact state whose physical variable-query switch the aggregate odd
branch checks, including the GKR claims and its header-root restoration. -/
noncomputable def oddState (tr : Transcript P L R) : State GoldilocksExt4 :=
  AggregationVariableFieldProtocol.claims A L.presentation.source L.nodes
    L.presentation.inputs L.pad
    (ProjectedRootClaims.combined (Odd P) (draw P L R tr).2.1
      (WalletBitClaims.odd (draw P L R tr).1 (counts P L R tr) P.aLoc))
    L.shapes L.q tr.right.left

noncomputable def oddFull (tr : Transcript P L R) :
    SwitchVariableFlatSemantics.Full (oddState P L R tr) L.depth L.shapes L.q :=
  AggregationVariableFieldProtocol.full A L.presentation.source L.nodes
    L.presentation.inputs L.pad
    (ProjectedRootClaims.combined (Odd P) (draw P L R tr).2.1
      (WalletBitClaims.odd (draw P L R tr).1 (counts P L R tr) P.aLoc))
    L.shapes L.q (roots P L R tr).1 tr.right.left

/-- The binary branch has the same typed root placement and its own
GF(2^256) field transcript and q schedule. -/
noncomputable def binaryState (tr : Transcript P L R) : State GF2_256 :=
  AggregationVariableFieldProtocol.claims H R.presentation.source R.nodes
    R.presentation.inputs R.pad
    (ProjectedRootClaims.combined (Binary P) (draw P L R tr).2.2
      (WalletBitClaims.binary (draw P L R tr).1 (counts P L R tr) P.hLoc))
    R.shapes R.q tr.right.right

noncomputable def binaryFull (tr : Transcript P L R) :
    SwitchVariableFlatSemantics.Full (binaryState P L R tr) R.depth R.shapes R.q :=
  AggregationVariableFieldProtocol.full H R.presentation.source R.nodes
    R.presentation.inputs R.pad
    (ProjectedRootClaims.combined (Binary P) (draw P L R tr).2.2
      (WalletBitClaims.binary (draw P L R tr).1 (counts P L R tr) P.hLoc))
    R.shapes R.q (roots P L R tr).2 tr.right.right

/-- Concrete odd-branch opening parser with canonical 32-byte
Goldilocks-extension scalars and the actual public q schedule. -/
noncomputable def oddRead (tr : Transcript P L R) (s : Fin L.depth) (raw : List Byte) :=
  read (oddState P L R tr) L.depth L.shapes L.q
    Codec.FieldBytes.goldilocksExt4 (oddFull P L R tr) s raw

/-- Concrete binary-branch opening parser with canonical 32-byte GF(2^256)
scalars and the actual public q schedule. -/
noncomputable def binaryRead (tr : Transcript P L R) (s : Fin R.depth) (raw : List Byte) :=
  read (binaryState P L R tr) R.depth R.shapes R.q
    Codec.FieldBytes.gf2_256 (binaryFull P L R tr) s raw

/-- Fixed 178-query mode is the same concrete stage parser with the public
query count specialized to `min 178 N`; its challenge readers are identified
by `SwitchVariableFlatReaders.readers_fixed`. -/
def fixedOddRead (st : State GoldilocksExt4) (depth : ℕ)
    (shape : ShapeChain GoldilocksExt4 st.O.code.k depth)
    (f : Full st depth shape (fixedQueries st depth shape))
    (s : Fin depth) (raw : List Byte) :=
  read st depth shape (fixedQueries st depth shape)
    Codec.FieldBytes.goldilocksExt4 f s raw

def fixedBinaryRead (st : State GF2_256) (depth : ℕ)
    (shape : ShapeChain GF2_256 st.O.code.k depth)
    (f : Full st depth shape (fixedQueries st depth shape))
    (s : Fin depth) (raw : List Byte) :=
  read st depth shape (fixedQueries st depth shape)
    Codec.FieldBytes.gf2_256 f s raw

/-- At the fixed profile, the native 178-query challenge reader used by the
odd stage is exactly the original fixed switch reader. -/
theorem fixed_odd_challenge_readers (st : State GoldilocksExt4) (depth : ℕ)
    (shape : ShapeChain GoldilocksExt4 st.O.code.k depth) :
    SwitchVariableFlatReaders.readers st depth shape (fixedQueries st depth shape)
      CReader.goldilocksExt4 (SwitchVariableFlatReaders.fixed_le st depth shape) =
      SwitchFlatReaders.readers st depth shape CReader.goldilocksExt4 :=
  SwitchVariableFlatReaders.readers_fixed st depth shape CReader.goldilocksExt4

theorem fixed_binary_challenge_readers (st : State GF2_256) (depth : ℕ)
    (shape : ShapeChain GF2_256 st.O.code.k depth) :
    SwitchVariableFlatReaders.readers st depth shape (fixedQueries st depth shape)
      CReader.gf2_256 (SwitchVariableFlatReaders.fixed_le st depth shape) =
      SwitchFlatReaders.readers st depth shape CReader.gf2_256 :=
  SwitchVariableFlatReaders.readers_fixed st depth shape CReader.gf2_256

/-- The pair branch uses exactly its public rate-query cardinality in the
native opening reader, including at the final stage. -/
theorem odd_positions_length (tr : Transcript P L R) (s : Fin L.depth) :
    (queryPositions (oddState P L R tr) L.depth L.shapes L.q
      (oddFull P L R tr) s).length = L.q s :=
  queryPositions_length _ _ _ _ _ _

theorem binary_positions_length (tr : Transcript P L R) (s : Fin R.depth) :
    (queryPositions (binaryState P L R tr) R.depth R.shapes R.q
      (binaryFull P L R tr) s).length = R.q s :=
  queryPositions_length _ _ _ _ _ _

/-- The first typed odd parent table is precisely the root-table message
already carried by the shared two-field header. -/
theorem odd_initial_columns (tr : Transcript P L R) :
    SwitchVariableFlatCausal.rootColumns (oddState P L R tr) L.depth L.shapes L.q
      (oddFull P L R tr) = (roots P L R tr).1 := by
  exact AggregationVariableFieldProtocol.full_root A L.presentation.source L.nodes
    L.presentation.inputs L.pad
    (ProjectedRootClaims.combined (Odd P) (draw P L R tr).2.1
      (WalletBitClaims.odd (draw P L R tr).1 (counts P L R tr) P.aLoc))
    L.shapes L.q (roots P L R tr).1 tr.right.left

theorem binary_initial_columns (tr : Transcript P L R) :
    SwitchVariableFlatCausal.rootColumns (binaryState P L R tr) R.depth R.shapes R.q
      (binaryFull P L R tr) = (roots P L R tr).2 := by
  exact AggregationVariableFieldProtocol.full_root H R.presentation.source R.nodes
    R.presentation.inputs R.pad
    (ProjectedRootClaims.combined (Binary P) (draw P L R tr).2.2
      (WalletBitClaims.binary (draw P L R tr).1 (counts P L R tr) P.hLoc))
    R.shapes R.q (roots P L R tr).2 tr.right.right

/-- The terminal odd opening in the actual paired transcript. This is the
32-byte Goldilocks-extension specialization of `terminal_read`; the decoded
field columns, exact root write, and SHA path check are explicit inputs. -/
theorem odd_terminal (tr : Transcript P L R) (s : Fin L.depth)
    (hlast : s.val + 1 = L.depth) (rootWrite : Digest 32)
    {raw tail : List Byte} {v}
    (ok : oddRead P L R tr s raw = some (v, tail))
    (hrootWrite : rootWrite = typedRoot (oddState P L R tr) L.depth L.shapes L.q
      Codec.FieldBytes.goldilocksExt4 (oddFull P L R tr) s)
    (hrootCheck : (Multiproof.treeProg (kS := 0) (e := 0)
        (L.shapes.nodeN (oddState P L R tr).O.n s.castSucc)
        (queryPositions (oddState P L R tr) L.depth L.shapes L.q
          (oddFull P L R tr) s)
        (AggregationWireSwitchOpening.leaves Codec.FieldBytes.goldilocksExt4 v.1)
        (AggregationWireSwitchOpening.path v.2)).run
          (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 512) (extra := 0)) =
            some rootWrite)
    (hcols : ∀ p, AggregationWireSwitchOpening.column v.1 p =
      SwitchVariableFlatRead.parentColumns (oddState P L R tr) L.depth L.shapes L.q
        ((oddFull P L R tr) (.here PUnit.unit)) s
        (queryIndex (oddState P L R tr) L.depth L.shapes L.q
          (oddFull P L R tr) s p)) :
    (Multiproof.format : MerkleFormat 32 0 0 512 0).Check
      V2WalletHash.oracle
      (L.shapes.nodeN (oddState P L R tr).O.n s.castSucc)
      (typedRoot (oddState P L R tr) L.depth L.shapes L.q
        Codec.FieldBytes.goldilocksExt4 (oddFull P L R tr) s)
      (queryPositions (oddState P L R tr) L.depth L.shapes L.q (oddFull P L R tr) s)
      (AggregationWireSwitchOpening.leaves Codec.FieldBytes.goldilocksExt4 v.1)
      (AggregationWireSwitchOpening.path v.2) ∧
    ∀ p, observed (oddState P L R tr) L.depth L.shapes L.q
      (oddFull P L R tr) s v p =
      ConstrainedSwitch.received
        (parentTable (oddState P L R tr) L.depth L.shapes L.q (oddFull P L R tr) s)
        (point (oddState P L R tr) L.depth L.shapes L.q (oddFull P L R tr) s)
        (queryIndex (oddState P L R tr) L.depth L.shapes L.q
          (oddFull P L R tr) s p) := by
  have h := terminal_read (oddState P L R tr) L.depth L.shapes L.q
    Codec.FieldBytes.goldilocksExt4 (oddFull P L R tr) s hlast rootWrite
    (show read (oddState P L R tr) L.depth L.shapes L.q
      Codec.FieldBytes.goldilocksExt4 (oddFull P L R tr) s raw = some (v, tail) from ok)
    hrootWrite hrootCheck hcols
  exact ⟨h.2.1, h.2.2⟩

/-- The terminal binary opening in the same paired transcript, with the
native 32-byte GF(2^256) codec and its independently selected q schedule. -/
theorem binary_terminal (tr : Transcript P L R) (s : Fin R.depth)
    (hlast : s.val + 1 = R.depth) (rootWrite : Digest 32)
    {raw tail : List Byte} {v}
    (ok : binaryRead P L R tr s raw = some (v, tail))
    (hrootWrite : rootWrite = typedRoot (binaryState P L R tr) R.depth R.shapes R.q
      Codec.FieldBytes.gf2_256 (binaryFull P L R tr) s)
    (hrootCheck : (Multiproof.treeProg (kS := 0) (e := 0)
        (R.shapes.nodeN (binaryState P L R tr).O.n s.castSucc)
        (queryPositions (binaryState P L R tr) R.depth R.shapes R.q
          (binaryFull P L R tr) s)
        (AggregationWireSwitchOpening.leaves Codec.FieldBytes.gf2_256 v.1)
        (AggregationWireSwitchOpening.path v.2)).run
          (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 512) (extra := 0)) =
            some rootWrite)
    (hcols : ∀ p, AggregationWireSwitchOpening.column v.1 p =
      SwitchVariableFlatRead.parentColumns (binaryState P L R tr) R.depth R.shapes R.q
        ((binaryFull P L R tr) (.here PUnit.unit)) s
        (queryIndex (binaryState P L R tr) R.depth R.shapes R.q
          (binaryFull P L R tr) s p)) :
    (Multiproof.format : MerkleFormat 32 0 0 512 0).Check
      V2WalletHash.oracle
      (R.shapes.nodeN (binaryState P L R tr).O.n s.castSucc)
      (typedRoot (binaryState P L R tr) R.depth R.shapes R.q
        Codec.FieldBytes.gf2_256 (binaryFull P L R tr) s)
      (queryPositions (binaryState P L R tr) R.depth R.shapes R.q (binaryFull P L R tr) s)
      (AggregationWireSwitchOpening.leaves Codec.FieldBytes.gf2_256 v.1)
      (AggregationWireSwitchOpening.path v.2) ∧
    ∀ p, observed (binaryState P L R tr) R.depth R.shapes R.q
      (binaryFull P L R tr) s v p =
      ConstrainedSwitch.received
        (parentTable (binaryState P L R tr) R.depth R.shapes R.q (binaryFull P L R tr) s)
        (point (binaryState P L R tr) R.depth R.shapes R.q (binaryFull P L R tr) s)
        (queryIndex (binaryState P L R tr) R.depth R.shapes R.q
          (binaryFull P L R tr) s p) := by
  have h := terminal_read (binaryState P L R tr) R.depth R.shapes R.q
    Codec.FieldBytes.gf2_256 (binaryFull P L R tr) s hlast rootWrite
    (show read (binaryState P L R tr) R.depth R.shapes R.q
      Codec.FieldBytes.gf2_256 (binaryFull P L R tr) s raw = some (v, tail) from ok)
    hrootWrite hrootCheck hcols
  exact ⟨h.2.1, h.2.2⟩

end GordieHowe.Folding.AggregationWireSwitchStage
