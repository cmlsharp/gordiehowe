-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Basic
public import GordieHowe.SPBCS.Sampler.GrindReader
public import GordieHowe.Model.IOP.GrindSearch

@[expose] public section

/-!
# The compiled model with grinding

The spBCS model of the protocol with grinding, built from the model `M` of the protocol without
grinding (ethSTARK v1.2 §6.3, Theorem 6; ArkLib `ProtocolSpec.withGrinding`, PR #1807). At a
`nonce` round the write is the base write and the nonce; at a `check` round the challenge is the
proof-of-work word read off the stream's first bytes and the base challenge read off the rest
(`lib/random/transcript.h:157-184`, `:400-408`).

- `GrindSplit`: the read of a challenge with a word (the word's bytes, the rest's sampler);
  `GrindSplit.sampler`.
- `GrindRound.SplitData`, `GrindRound.sampler`: the read data and the sampler of a challenge at
  a role.
- `ComponentModel.withGrinding`: a component's model with grinding.
- `SPBCS.Grinding`: a grinding of `M`, what the base model cannot supply (the splits and the
  encoding of the widened writes); `SPBCS.offGrinding`.
- `SPBCS.withGrinding`, the compiled model, named `Grinding.model`; `offGrinding_model`: at no
  grinding it is `M`, by definition.
- `ComponentModel.withGrinding_nonce_msg`: the message read back takes its nonce from the write.
- `IOPQueries.withGrinding`: the query phase with grinding of a query phase.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.ProtocolSpec

variable {k kN kS L e : ℕ}

/-! ### The read of a challenge with a word -/

/-- **The read of a challenge with a proof-of-work word**: the stream's first `len` bytes are the
word (`word`), the challenge is read off the rest of the stream (`rest`). The C++ tests the first
`grind_test_bytes(w)` bytes of the point's stream, then draws the challenges after them
(`lib/random/transcript.h:157-184`, `:400-408`). -/
structure GrindSplit (k e : ℕ) (W X : Type) [Fintype X] [DecidableEq X] where
  /-- The number of bytes of the word. -/
  len : ℕ
  len_le : len ≤ k + e
  /-- The word read from its bytes. -/
  word : (Fin len → Byte) ≃ W
  /-- The sampler of the challenge on the rest of the stream. -/
  rest : Sampler (k + e - len) 0 X

namespace GrindSplit

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
  (g : GrindSplit k e W X)

/-- **The challenge read off a stream**: the word of the first bytes and the challenge of the
rest, when the rest is read. -/
def read (s : Fin (k + e) → Byte) : Option (W × X) :=
  (g.rest.sample (streamSplit g.len_le s).2).map fun x => (g.word (streamSplit g.len_le s).1, x)

omit [Fintype W] [DecidableEq W] in
theorem read_eq_some_iff (s : Fin (k + e) → Byte) (w : W) (x : X) :
    g.read s = some (w, x) ↔
      (streamSplit g.len_le s).1 = g.word.symm w ∧
        g.rest.sample (streamSplit g.len_le s).2 = some x := by
  simp only [read, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, hw, rfl⟩
    exact ⟨by rw [← hw, Equiv.symm_apply_apply], hy⟩
  · rintro ⟨hw, hy⟩
    exact ⟨x, hy, by rw [hw, Equiv.apply_symm_apply], rfl⟩

omit [Fintype W] in
/-- Every challenge is read off as many streams as the rest reads its part off. -/
theorem card_read (w : W) (x : X) :
    (Finset.univ.filter fun s => g.read s = some (w, x)).card =
      (Finset.univ.filter fun s : Fin (k + e - g.len) → Byte => g.rest.sample s = some x).card := by
  simp_rw [g.read_eq_some_iff]
  rw [card_filter_streamSplit g.len_le (· = g.word.symm w) (g.rest.sample · = some x),
    Finset.filter_eq' Finset.univ (g.word.symm w), ite_eq_left (Finset.mem_univ _),
    Finset.card_singleton, one_mul]

/-- **The sampler of a challenge with a word** (`read`), with default the word of the zero bytes
and the rest's default. -/
def sampler : Sampler k e (W × X) where
  sample := g.read
  default := (g.word fun _ => 0, g.rest.default)
  card_eq c c' := by
    rw [g.card_read c.1 c.2, g.card_read c'.1 c'.2]
    exact g.rest.card_eq c.2 c'.2

/-- The sampler reads its word first (`Sampler.WordSplit`). -/
def wordSplit : g.sampler.WordSplit :=
  ⟨g.len, g.len_le, g.word, g.rest.sample, fun _ => rfl⟩

end GrindSplit

/-! ### The read of a challenge at a role -/

/-- **The read data of a challenge at role `g`**: nothing at `off`; a word read first at a
`check` (`GrindSplit`). Challenge rounds never carry a nonce (`GrindRoles.WF`), so the data at a
`nonce` role is empty and the sampler there is never needed (`PEmpty.elim`). -/
def _root_.GordieHowe.IOP.GrindRound.SplitData (k e : ℕ) :
    GrindRound → (X : Type) → [Fintype X] → [DecidableEq X] → Type
  | .off, _, _, _ => PUnit
  | .nonce _, _, _, _ => PEmpty
  | .check c, X, _, _ => GrindSplit k e c.Word X

/-- **The sampler of a challenge at role `g`**: the base sampler `S` at `off`, the read with the
word first at a `check` (`GrindSplit.sampler`). -/
def _root_.GordieHowe.IOP.GrindRound.sampler : (g : GrindRound) → {X : Type} → [Fintype X] →
    [DecidableEq X] → g.SplitData k e X → Sampler k e X → Sampler k e (g.widen X)
  | .off, _, _, _, _, S => S
  | .nonce _, _, _, _, d, _ => d.elim
  | .check _, _, _, _, d, _ => GrindSplit.sampler d

/-- **The sampler at a role reads its word first** (`GrindRound.WordSplit`): the split of the
read at a `check` (`GrindSplit.wordSplit`). -/
def _root_.GordieHowe.IOP.GrindRound.wordSplit_sampler : (g : GrindRound) → {X : Type} →
    [Fintype X] → [DecidableEq X] → (d : g.SplitData k e X) → (S : Sampler k e X) →
    g.WordSplit (g.sampler d S)
  | .off, _, _, _, _, _ => ()
  | .nonce _, _, _, _, d, _ => d.elim
  | .check _, _, _, _, d, _ => GrindSplit.wordSplit d

/-! ### The read of a challenge with grinding from its reader -/

namespace CReader

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The word-first read of a challenge at a check, from its reader** (`GrindSplit`): the check's
byte word on the stream's first `w.len` bytes, then the reader `r` at attempt bound `N` on the
rest, cut off after `N − w.len` bytes. It is the read of the reader with grinding
(`CReader.widen`, `grindSplit_sampler`). -/
def grindSplit {c : GrindingCheck} (w : c.ByteWord) (r : CReader X) (N : ℕ) (hN : N ≤ k + e)
    (hw : w.len ≤ N) : GrindSplit k e c.Word X where
  len := w.len
  len_le := hw.trans hN
  word := w.equiv
  rest := Sampler.ofReader (k := k + e - w.len) (e := 0) ((r.R N).limit (N - w.len))
    ((r.uniform' N).limit _) r.default

/-- **The word-first read is the sampler of the reader with grinding**: at a check, the read of
the word and then of `r` (`grindSplit`) is the sampler of `CReader.widen` cut off after `N` bytes
(`Reader.sampleOf_limit_bytesReader_prod`). -/
theorem grindSplit_sampler {c : GrindingCheck} (w : c.ByteWord) (r : CReader X) (N : ℕ)
    (hN : N ≤ k + e) (hw : w.len ≤ N) :
    (r.grindSplit w N hN hw).sampler =
      Sampler.ofReader (k := k) (e := e) (((widen (.check c) w r).R N).limit N)
        (((widen (.check c) w r).uniform' N).limit N) (widen (.check c) w r).default := by
  unfold GrindSplit.sampler Sampler.ofReader
  congr 1
  funext s
  change ((((r.R N).limit (N - w.len)).sampleOf _).map _) =
    ((((bytesReader w.equiv).prod (r.R N)).limit N).sampleOf s)
  rw [Reader.sampleOf_limit_bytesReader_prod w.equiv (r.R N) hw hN s]
  simp only [Reader.sampleOf, Option.map_map]
  rfl

/-- **The read data of a challenge at role `g`, from its reader** (`GrindRound.SplitData`):
nothing at `off`, the word-first read at a check (`grindSplit`). A challenge round never carries
a nonce (`hg`; `GrindRoles.WF.not_nonce_challenge`). -/
def splitData : (g : GrindRound) → (w : g.WordReader) → CReader X → (N : ℕ) → N ≤ k + e →
    g.wordLen w ≤ N → (∀ nb, g ≠ .nonce nb) → g.SplitData k e X
  | .off, _, _, _, _, _, _ => PUnit.unit
  | .nonce nb, _, _, _, _, _, hg => absurd rfl (hg nb)
  | .check _, w, r, N, hN, hw, _ => r.grindSplit w N hN hw

/-- **The sampler at role `g` from the reader's read data is the sampler of the reader with
grinding** (`grindSplit_sampler`; `r` itself at `off`). -/
theorem sampler_splitData : (g : GrindRound) → (w : g.WordReader) → (r : CReader X) → (N : ℕ) →
    (hN : N ≤ k + e) → (hw : g.wordLen w ≤ N) → (hg : ∀ nb, g ≠ .nonce nb) →
    g.sampler (splitData g w r N hN hw hg)
        (Sampler.ofReader (k := k) (e := e) ((r.R N).limit N) ((r.uniform' N).limit N) r.default) =
      Sampler.ofReader (k := k) (e := e) (((widen g w r).R N).limit N)
        (((widen g w r).uniform' N).limit N) (widen g w r).default
  | .off, _, _, _, _, _, _ => rfl
  | .nonce nb, _, _, _, _, _, hg => absurd rfl (hg nb)
  | .check _, w, r, N, hN, hw, _ => grindSplit_sampler w r N hN hw

end CReader

namespace SpecReaders

variable {m : ℕ} {P : ProtocolSpec m} [hF : ∀ i, Fintype (P.Challenge i)]
  [hD : ∀ i, DecidableEq (P.Challenge i)] (R : SpecReaders P) {r : Fin m → GrindRound}
  (wr : ∀ i : P.ChallengeIdx, (r i.1).WordReader) (N : (P.withGrinding r).ChallengeIdx → ℕ)
  (hN : ∀ i, N i ≤ k + e) (hw : ∀ i : (P.withGrinding r).ChallengeIdx,
    (r i.1).wordLen (wr ⟨i.1, i.2⟩) ≤ N i) (hr : GrindRoles.WF P r)

/-- **The read data of every challenge from the readers** (`CReader.splitData`), round `i`
reading at most `N i` bytes with its word within them. -/
def grindSplits : (i : P.ChallengeIdx) → (r i.1).SplitData k e (P.Challenge i) := fun i =>
  @CReader.splitData k e _ (hF i) (hD i) (r i.1) (wr i) (R i) (N ⟨i.1, i.2⟩) (hN _) (hw _)
    (hr.not_nonce_challenge i)

/-- **The samplers at the roles from the readers' read data are the samplers of the readers with
grinding** (`CReader.sampler_splitData`): round `i` of the protocol with grinding reads as round
`i` of `R.withGrinding r wr`, at the same budget. -/
theorem sampler_grindSplits (i : (P.withGrinding r).ChallengeIdx) :
    @GrindRound.sampler k e (r i.1) (P.Challenge ⟨i.1, i.2⟩) (hF ⟨i.1, i.2⟩) (hD ⟨i.1, i.2⟩)
        (R.grindSplits wr N hN hw hr ⟨i.1, i.2⟩)
        (R.sampler k e (fun i' => N ⟨i'.1, i'.2⟩) ⟨i.1, i.2⟩) =
      @sampler _ (P.withGrinding r) (fun i => @GrindRound.widenFintype (r i.1) _ (hF ⟨i.1, i.2⟩))
        (fun i => @GrindRound.widenDecEq (r i.1) _ (hD ⟨i.1, i.2⟩)) (R.withGrinding r wr) k e N i :=
  @CReader.sampler_splitData k e _ (hF ⟨i.1, i.2⟩) (hD ⟨i.1, i.2⟩) (r i.1) (wr ⟨i.1, i.2⟩)
    (R ⟨i.1, i.2⟩) (N i) (hN i) (hw i) (hr.not_nonce_challenge ⟨i.1, i.2⟩)

end SpecReaders

/-! ### A component with grinding -/

namespace ComponentModel

variable {m : ℕ} {P : ProtocolSpec m} [hF : ∀ i, Fintype (P.Challenge i)]
  [hD : ∀ i, DecidableEq (P.Challenge i)] (C : ComponentModel P k kN L e) (r : Fin m → GrindRound)

/-- **The read data of the component's challenges at the roles `r`** (`GrindRound.SplitData`). -/
abbrev GrindSplits (_C : ComponentModel P k kN L e) (r : Fin m → GrindRound) : Type :=
  (i : P.ChallengeIdx) → (r i.1).SplitData k e (P.Challenge i)

/-- **The component with grinding at the roles `r`**: each write widened by its role (the base
write and the nonce at a `nonce` round), its roots and message those of the base write, each
challenge read by its role (`GrindRound.sampler`). -/
def withGrinding (S : C.GrindSplits r) : ComponentModel (P.withGrinding r) k kN L e where
  MessageWrite i := (r i.1).widen (C.MessageWrite ⟨i.1, i.2⟩)
  instDecEqMessageWrite i :=
    @GrindRound.widenDecEq (r i.1) (C.MessageWrite ⟨i.1, i.2⟩) (C.instDecEqMessageWrite ⟨i.1, i.2⟩)
  nTrees i := C.nTrees ⟨i.1, i.2⟩
  nLeaves i := C.nLeaves ⟨i.1, i.2⟩
  rootOf i w := C.rootOf ⟨i.1, i.2⟩ ((r i.1).drop w)
  msg i w vw := (r i.1).map (fun w₀ => C.msg ⟨i.1, i.2⟩ w₀ vw) w
  sampler i := @GrindRound.sampler k e (r i.1) (P.Challenge ⟨i.1, i.2⟩) (hF ⟨i.1, i.2⟩)
    (hD ⟨i.1, i.2⟩) (S ⟨i.1, i.2⟩) (C.sampler ⟨i.1, i.2⟩)

/-- **The message read back from a write takes its nonce from the write**
(`GrindRound.sameNonce_map`). -/
theorem withGrinding_nonce_msg (S : C.GrindSplits r) (i : (P.withGrinding r).MessageIdx)
    (w : (C.withGrinding r S).MessageWrite i)
    (vw vw' : (τ : Fin ((C.withGrinding r S).nTrees i)) →
      MerkleView k kN L ((C.withGrinding r S).nLeaves i τ)) :
    (r i.1).SameNonce (X := P.Type i.1) ((C.withGrinding r S).msg i w vw)
      ((C.withGrinding r S).msg i w vw') :=
  GrindRound.sameNonce_map (X := C.MessageWrite ⟨i.1, i.2⟩) _ _ _ w

variable {C r} in
/-- **A write without grinding**: the same round, the base write (`GrindRound.drop`). -/
def dropW {S : C.GrindSplits r} (w : (C.withGrinding r S).W) : C.W :=
  ⟨⟨w.1.1, w.1.2⟩, (r w.1.1).drop (X := C.MessageWrite ⟨w.1.1, w.1.2⟩) w.2⟩

/-- **The read data at no grinding.** -/
def offSplits : C.GrindSplits fun _ => .off :=
  fun _ => PUnit.unit

/-- **At no grinding the component is `C`**, by definition. -/
theorem withGrinding_off : C.withGrinding (fun _ => .off) C.offSplits = C :=
  rfl

end ComponentModel

/-! ### The model with grinding -/

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] {X : Type}

/-- **A grinding of the model `M` with the roles `ρ`** (ethSTARK v1.2 §6.3; ArkLib PR #1807,
`ProtocolSpec.withGrinding`): the data the base model cannot supply, the word-first read of each `check` round's
challenge stream (`split`), and the transcript encoding of the widened writes, the base writes
followed by the nonce bytes, as the C++ absorbs them (`lib/random/transcript.h:159-176`) (`senc`).
Both are data: the base model's samplers do not say how a stream splits into the word and the
rest, and its encoding `M.senc` is a black box, so the encoding of the nonce bytes after a base
write cannot be derived from it. The compiled model is `S.model`, the model with grinding
`M.withGrinding ρ S`; the compiled argument's prover, simulator and errors are named off `S`. -/
structure Grinding (M : SPBCS Mg P X k kN kS L e) (ρ : GrindRoles n) where
  /-- The read of each component's challenges. -/
  split : (j : ι) → (M.comp j).GrindSplits (ρ j)
  /-- The encoding of the chain inputs with the widened writes. -/
  senc : MergeEncoding k L Mg n (SaltedStatement kS X)
    (fun j => ((M.comp j).withGrinding (ρ j) (split j)).W)
    (fun j => ((M.comp j).withGrinding (ρ j) (split j)).roots)
    (fun j => chainWF (withGrindingP P ρ j))

variable (M : SPBCS Mg P X k kN kS L e) (ρ : GrindRoles n)

/-- **The model with grinding at the roles `ρ`** (ethSTARK v1.2 §6.3; ArkLib
`ProtocolSpec.withGrinding`, PR #1807): each component with grinding
(`ComponentModel.withGrinding`), the base opening, and the encoding of the widened writes. This is
the defining transform; statements name it through `Grinding.model`. -/
def withGrinding (S : M.Grinding ρ) : SPBCS Mg (withGrindingP P ρ) X k kN kS L e where
  comp j := (M.comp j).withGrinding (ρ j) (S.split j)
  opening := M.opening
  senc := S.senc

/-- The writes with grinding are finite where the writes are (`GrindRound.widenFintype`). -/
instance withGrinding.fintypeMessageWrite [h : ∀ j i, Fintype ((M.comp j).MessageWrite i)]
    (S : M.Grinding ρ) : ∀ j i, Fintype (((M.withGrinding ρ S).comp j).MessageWrite i) :=
  fun j i => @GrindRound.widenFintype (ρ j i.1) ((M.comp j).MessageWrite ⟨i.1, i.2⟩)
    (h j ⟨i.1, i.2⟩)

variable {M ρ} in
/-- **The compiled model of a grinding**: the model with grinding `M.withGrinding ρ S`, of which
this is an abbreviation. -/
abbrev Grinding.model (S : M.Grinding ρ) : SPBCS Mg (withGrindingP P ρ) X k kN kS L e :=
  M.withGrinding ρ S

/-- **The grinding at no grinding**: no reads, the base encoding. -/
def offGrinding : M.Grinding fun _ _ => .off :=
  ⟨fun j => (M.comp j).offSplits, M.senc⟩

/-- **At no grinding the compiled model is `M`**, by definition. -/
theorem offGrinding_model : M.offGrinding.model = M :=
  rfl

/-! ### The query phase with grinding -/

section Queries

variable {M ρ} {S : M.Grinding ρ}

/-- **A position without grinding**: the same leaf, round, tree and leaf. -/
def Pos.dropGrinding (q : (M.withGrinding ρ S).Pos) : M.Pos :=
  ⟨q.leaf, ⟨⟨q.pos.msg.1, q.pos.msg.2⟩, q.pos.tree, q.pos.leaf⟩⟩

variable (ρ S) in
/-- **A position with grinding**: the same leaf, round, tree and leaf. -/
def Pos.withGrinding (q : M.Pos) : (M.withGrinding ρ S).Pos :=
  ⟨q.leaf, ⟨⟨q.pos.msg.1, q.pos.msg.2⟩, q.pos.tree, q.pos.leaf⟩⟩

@[simp] theorem Pos.dropGrinding_withGrinding (q : M.Pos) :
    (q.withGrinding ρ S).dropGrinding = q :=
  rfl

theorem Pos.withGrinding_injective : Function.Injective (Pos.withGrinding (M := M) ρ S) :=
  Function.LeftInverse.injective Pos.dropGrinding_withGrinding

variable (S) in
/-- **The chains without grinding**: every write without grinding (`ComponentModel.dropW`). -/
def dropChains (chs : (p : t.Leaf) → (M.withGrinding ρ S).Items p) : (p : t.Leaf) → M.Items p :=
  fun p => (chs p).map (Item.map (ComponentModel.dropW (S := S.split p.label)))

variable (S) in
/-- **The Merkle views without grinding**: the views of the same trees. -/
def dropViews (vw : (M.withGrinding ρ S).Views) : M.Views :=
  fun p i τ => vw p ⟨i.1, i.2⟩ τ

/-- **The chains without grinding have a write at every prover round** where the chains do. -/
theorem writesAll_dropChains {chs : (p : t.Leaf) → (M.withGrinding ρ S).Items p}
    (h : (M.withGrinding ρ S).WritesAll chs) : M.WritesAll (M.dropChains S chs) := by
  intro p i
  obtain ⟨w, hw⟩ := h p ⟨i.1, i.2⟩
  refine ⟨(ρ p.label i.1).drop w, ?_⟩
  have hw' : (chs p)[i.1.1]? = some (.write ⟨⟨i.1, i.2⟩, w⟩) := hw
  change ((chs p).map _)[i.1.1]? = _
  erw [List.getElem?_map, hw']
  rfl

/-- **The messages without grinding are read from the writes without grinding**: a message read
back from a write with grinding keeps the base message (`GrindRound.drop_map`). -/
theorem messagesFrom_dropChains {chs : (p : t.Leaf) → (M.withGrinding ρ S).Items p}
    {vw : (M.withGrinding ρ S).Views} {tr : FullTr (withGrindingP P ρ) t}
    (h : (M.withGrinding ρ S).MessagesFrom chs vw tr) :
    M.MessagesFrom (M.dropChains S chs) (M.dropViews S vw) tr.dropGrinding := by
  intro p i w hw
  change ((chs p).map _)[i.1.1]? = _ at hw
  erw [List.getElem?_map, Option.map_eq_some_iff] at hw
  obtain ⟨it, hit, hmap⟩ := hw
  obtain ⟨w₁, rfl, hw₁⟩ := (Item.map_eq_write_iff _ _ _).1 hmap
  obtain ⟨⟨i₁, hi₁⟩, w'⟩ := w₁
  obtain ⟨i₀, hi₀⟩ := i
  cases hw₁
  have hi := h p ⟨i₁, hi₁⟩ w' hit
  show (ρ p.label i₁).drop (tr p i₁) = (M.comp p.label).msg ⟨i₁, hi₀⟩ ((ρ p.label i₁).drop w')
    (M.dropViews S vw p ⟨i₁, hi₀⟩)
  rw [show tr p i₁ = _ from hi]
  exact GrindRound.drop_map _ _ _

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- The challenges without grinding are the challenges of the transcript without grinding. -/
theorem challengesAre_dropGrinding {tr : FullTr (withGrindingP P ρ) t}
    {ch : Chs (withGrindingP P ρ) t} (h : ChallengesAre tr ch) :
    ChallengesAre tr.dropGrinding ch.dropGrinding := by
  show tr.dropGrinding.challenges = _
  rw [FullTr.challenges_dropGrinding, show tr.challenges = ch from h]

/-- **The leaves at positions with grinding are the leaves at the positions** in the views
without grinding. -/
theorem openedAs_dropViews {vw : (M.withGrinding ρ S).Views} {ps : List M.Pos}
    {ans : List (MerkleLeaf kN L)} :
    (M.withGrinding ρ S).OpenedAs vw (ps.map (Pos.withGrinding ρ S)) ans ↔
      M.OpenedAs (M.dropViews S vw) ps ans := by
  unfold OpenedAs
  rw [List.forall₂_map_left_iff]
  rfl

variable {V : X → FullTr P t → Bool} {x : X}

variable (ρ S) in
/-- **The query phase with grinding** of the query phase `Qs` of `V` (ethSTARK v1.2 §6.3): the
positions of `Qs` at the chains and challenges without grinding, and the decision that every gate
of the challenges passes and `Qs` accepts. It decides the verifier with grinding `withGrindingV`
(`FullTr.grindPasses_iff`: only challenges pass gates). -/
def IOPQueries.withGrinding (Qs : M.IOPQueries V x) :
    (M.withGrinding ρ S).IOPQueries (withGrindingV V ρ) x where
  pos chs ch := (Qs.pos (M.dropChains S chs) ch.dropGrinding).map (Pos.withGrinding ρ S)
  verdict chs ch ans := decide ch.GrindPasses && Qs.verdict (M.dropChains S chs) ch.dropGrinding ans
  pos_nodup chs ch := (Qs.pos_nodup _ _).map Pos.withGrinding_injective
  verdict_of_accept chs ch vw tr ans hW hM hC hO hV := by
    simp only [withGrindingV, Bool.and_eq_true, decide_eq_true_eq] at hV ⊢
    refine ⟨?_, Qs.verdict_of_accept _ _ (M.dropViews S vw) tr.dropGrinding ans
      (writesAll_dropChains hW) (messagesFrom_dropChains hM) (challengesAre_dropGrinding hC)
      (openedAs_dropViews.1 hO) hV.2⟩
    rw [← show tr.challenges = ch from hC]
    exact (FullTr.grindPasses_iff tr).1 hV.1
  accept_of_verdict chs ch vw tr ans hM hC hO hv := by
    simp only [withGrindingV, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    refine ⟨(FullTr.grindPasses_iff tr).2 ?_, Qs.accept_of_verdict _ _
      (M.dropViews S vw) tr.dropGrinding ans (messagesFrom_dropChains hM)
      (challengesAre_dropGrinding hC) (openedAs_dropViews.1 hO) hv.2⟩
    rw [show tr.challenges = ch from hC]
    exact hv.1

variable (S) in
/-- **The query phases of a grinding**: at every statement `x`, the query phase with grinding of
`Qs x` (`IOPQueries.withGrinding`). -/
abbrev Grinding.queries (Qs : ∀ x, M.IOPQueries V x) (x : X) :
    S.model.IOPQueries (withGrindingV V ρ) x :=
  (Qs x).withGrinding ρ S

end Queries

end GordieHowe.SPBCS
