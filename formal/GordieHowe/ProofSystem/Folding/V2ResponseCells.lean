-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2ResponseReplay
public import GordieHowe.Foundations.Algebra.QuadraticSystem
public import GordieHowe.Foundations.Algebra.AffineFormCoeff
public import GordieHowe.SPBCS.Format.FieldCodecs

@[expose] public section

/-!
# Committed cells for the two V2 response extensions

The cell indices below are finite and fixed by the public V2 layout. They
contain the *same* raw response byte bits, both E/H input rows, and both
extension output rows. `bindingForm` makes an input field cell the linear
packing of its raw response bits at its native H or Z offset. `projectForm`
uses one common lane selector for E and H, and the same Lagrange matrix used
by `V2ResponseReplay.program`. These are actual degree-at-most-two GH
`QuadraticSystem` equations on one assignment, with no predicate standing
for verifier acceptance.

The full proof prefix/suffix and the non-linear native verifier steps require
additional cells and a circuit/export correspondence. The byte packing weights
must be instantiated with the target field's canonical basis; their relation
to `FieldBytes.toBytes` is a separate, narrow representation theorem.
-/

namespace GordieHowe.Folding.V2ResponseCells

open V2ResponseReplay Folding.Projection GordieHowe.GKR
open MvPolynomial
open scoped Classical

variable {K : Type} [Field K] {B b block polyS nk N fb : ℕ}

abbrev ResponseIndex (block polyS nk : ℕ) :=
  Fin (block + polyS) ⊕ Fin (1 + 2 * nk + block)

abbrev BitIndex (B block polyS nk fb : ℕ) :=
  Fin B × ResponseIndex block polyS nk × Fin fb × Fin 8

abbrev InputIndex (b block : ℕ) := Fin 2 × Projection.Lane b × Fin block
abbrev OutputIndex (b N : ℕ) := Fin 2 × Projection.Lane b × Fin N

/-- One committed assignment contains the native response bits and every
lane's two interpolation endpoints. -/
abbrev Cell (B b block polyS nk N fb : ℕ) :=
  BitIndex B block polyS nk fb ⊕
    (InputIndex b block ⊕ OutputIndex b N)

def bitCell (j : Fin B) (q : ResponseIndex block polyS nk)
    (byte : Fin fb) (bit : Fin 8) : Cell B b block polyS nk N fb :=
  .inl (j, q, byte, bit)

def inputCell (s : Fin 2) (lane : Projection.Lane b) (i : Fin block) :
    Cell B b block polyS nk N fb := .inr (.inl (s, lane, i))

def outputCell (s : Fin 2) (lane : Projection.Lane b) (j : Fin N) :
    Cell B b block polyS nk N fb := .inr (.inr (s, lane, j))

/-- Native H comes first; E is Z's suffix after sigma and two scalars per
evaluation sumcheck round. Site zero is E, site one is H. -/
def responseAt (s : Fin 2) (i : Fin block) : ResponseIndex block polyS nk :=
  if s = 0 then .inr ⟨1 + 2 * nk + i.1, by omega⟩
    else .inl ⟨i.1, by omega⟩

def inputTable (a : Cell B b block polyS nk N fb → K)
    (s : Fin 2) (lane : Projection.Lane b) : Fin block → K :=
  fun i => a (inputCell s lane i)

def outputTable (a : Cell B b block polyS nk N fb → K)
    (s : Fin 2) (lane : Projection.Lane b) : Fin N → K :=
  fun j => a (outputCell s lane j)

/-- The little-endian bit cells of one raw field element, packed with public
field-basis coefficients. For GF(2^128), these coefficients are `gf2_128E` at
`8*byte+bit`; the bytes are canonical because all 128 bit strings are valid. -/
def packForm (basis : Fin fb → Fin 8 → K) (j : Fin B)
    (q : ResponseIndex block polyS nk) :
    AffineForm K (Cell B b block polyS nk N fb) :=
  AffineForm.sumFin fun byte => AffineForm.sumFin fun bit =>
    basis byte bit • AffineForm.var (bitCell j q byte bit)

def bindingForm (basis : Fin fb → Fin 8 → K)
    (lanes : VerifierReplay.Layout B b) (s : Fin 2)
    (lane : Projection.Lane b) (i : Fin block) :
    AffineForm K (Cell B b block polyS nk N fb) :=
  AffineForm.var (inputCell s lane i) -
    match lanes.slot lane with
    | none => 0
    | some j => packForm basis j (responseAt s i)

noncomputable def inputLaneForm (s : Fin 2) (r : Fin b → K) (i : Fin block) :
    AffineForm K (Cell B b block polyS nk N fb) :=
  AffineForm.sumFin fun u : Fin (2 ^ b) =>
    Projection.weight (GKR.ClaimEvaluation.binaryLabelEquiv b u) r •
      AffineForm.var (inputCell s (GKR.ClaimEvaluation.binaryLabelEquiv b u) i)

noncomputable def outputLaneForm (s : Fin 2) (r : Fin b → K) (j : Fin N) :
    AffineForm K (Cell B b block polyS nk N fb) :=
  AffineForm.sumFin fun u : Fin (2 ^ b) =>
    Projection.weight (GKR.ClaimEvaluation.binaryLabelEquiv b u) r •
      AffineForm.var (outputCell s (GKR.ClaimEvaluation.binaryLabelEquiv b u) j)

/-- One projected output coordinate. Both sites use the same lane weights;
the site changes only which committed endpoint cells are read. -/
noncomputable def projectForm (nodes : Fin block → K) (encoded : Fin N → K)
    (s : Fin 2) (r : Fin b → K) (j : Fin N) :
    AffineForm K (Cell B b block polyS nk N fb) :=
  outputLaneForm s r j -
  (AffineForm.sumFin fun i : Fin block =>
    Lagrange.basisEval Finset.univ nodes i (encoded j) •
      inputLaneForm s r i)

theorem eval_inputLaneForm (a : Cell B b block polyS nk N fb → K)
    (s : Fin 2) (r : Fin b → K) (i : Fin block) :
    (inputLaneForm s r i).eval a =
      (Projection.project (inputTable a s) r) i := by
  simp only [inputLaneForm, AffineForm.eval_sumFin, AffineForm.eval_smul,
    AffineForm.eval_var, smul_eq_mul, Projection.project, Finset.sum_apply,
    Pi.smul_apply, inputTable]
  exact (GKR.ClaimEvaluation.binaryLabelEquiv b).sum_comp
    (fun lane => Projection.weight lane r * a (inputCell s lane i))

theorem eval_outputLaneForm (a : Cell B b block polyS nk N fb → K)
    (s : Fin 2) (r : Fin b → K) (j : Fin N) :
    (outputLaneForm s r j).eval a =
      (Projection.project (outputTable a s) r) j := by
  simp only [outputLaneForm, AffineForm.eval_sumFin, AffineForm.eval_smul,
    AffineForm.eval_var, smul_eq_mul, Projection.project, Finset.sum_apply,
    Pi.smul_apply, outputTable]
  exact (GKR.ClaimEvaluation.binaryLabelEquiv b).sum_comp
    (fun lane => Projection.weight lane r * a (outputCell s lane j))

/-- The projected row equation evaluates to the *actual* two-site shared
projection residual, using the `extension` map of the V2 replay. -/
theorem eval_projectForm (nodes : Fin block → K) (encoded : Fin N → K)
    (a : Cell B b block polyS nk N fb → K)
    (s : Fin 2) (r : Fin b → K) (j : Fin N) :
    (projectForm nodes encoded s r j).eval a =
      (Projection.project (outputTable a s) r) j -
        (V2ResponseReplay.extension nodes encoded
          (Projection.project (inputTable a s) r)) j := by
  simp only [projectForm, AffineForm.eval_sub, AffineForm.eval_sumFin,
    AffineForm.eval_smul, eval_inputLaneForm, eval_outputLaneForm,
    V2ResponseReplay.extension, LigeroInterpolation.interpolateEval, LinearMap.coe_mk,
    AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Projection.project, inputTable]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro lane _
  ring

/-- Bit Booleanity, raw-response packing, and the projected E/H map checks
are public polynomials on one fixed cell type. The common point `r` is used
at both sites. -/
noncomputable def system (basis : Fin fb → Fin 8 → K)
    (lanes : VerifierReplay.Layout B b) (nodes : Fin block → K)
    (encoded : Fin N → K) (r : Fin b → K) :
    QuadraticSystem K (Cell B b block polyS nk N fb) where
  Eq := BitIndex B block polyS nk fb ⊕
    (InputIndex b block ⊕ (Fin 2 × Fin N))
  polynomial
    | .inl (j, q, byte, bit) =>
        X (bitCell j q byte bit) * (X (bitCell j q byte bit) - 1)
    | .inr (.inl (s, lane, i)) =>
        (bindingForm basis lanes s lane i).toMvPolynomial
    | .inr (.inr (s, j)) =>
        (projectForm nodes encoded s r j).toMvPolynomial
  degree := by
    rintro (⟨j, q, byte, bit⟩ | (⟨s, lane, i⟩ | ⟨s, j⟩))
    · apply (totalDegree_mul _ _).trans
      have hsub := totalDegree_sub (X (bitCell j q byte bit) :
        MvPolynomial (Cell B b block polyS nk N fb) K) 1
      simp at hsub ⊢
      omega
    · exact (bindingForm basis lanes s lane i).totalDegree_toMvPolynomial_le.trans
        (by decide)
    · exact (projectForm nodes encoded s r j).totalDegree_toMvPolynomial_le.trans
        (by decide)

theorem eval_packForm (basis : Fin fb → Fin 8 → K) (j : Fin B)
    (q : ResponseIndex block polyS nk)
    (a : Cell B b block polyS nk N fb → K) :
    (packForm basis j q).eval a =
      ∑ byte : Fin fb, ∑ bit : Fin 8,
        basis byte bit * a (bitCell j q byte bit) := by
  simp [packForm]

/-- The polynomial system actually forces every raw response bit to be
Boolean in the field. -/
theorem bits_boolean (basis : Fin fb → Fin 8 → K)
    (lanes : VerifierReplay.Layout B b) (nodes : Fin block → K)
    (encoded : Fin N → K) (r : Fin b → K)
    (a : Cell B b block polyS nk N fb → K)
    (h : (system basis lanes nodes encoded r).Holds a)
    (j : Fin B) (q : ResponseIndex block polyS nk)
    (byte : Fin fb) (bit : Fin 8) :
    a (bitCell j q byte bit) = 0 ∨ a (bitCell j q byte bit) = 1 := by
  have he := h (.inl (j, q, byte, bit))
  simp only [system, map_mul, map_sub, eval_X, map_one] at he
  rcases mul_eq_zero.mp he with hz | ho
  · exact Or.inl hz
  · exact Or.inr (sub_eq_zero.mp ho)

/-- At every active lane, the input cell is the publicly weighted packing
of the *same* raw response bit cells. Inactive lanes are zero-padded. -/
theorem binding_cells (basis : Fin fb → Fin 8 → K)
    (lanes : VerifierReplay.Layout B b) (nodes : Fin block → K)
    (encoded : Fin N → K) (r : Fin b → K)
    (a : Cell B b block polyS nk N fb → K)
    (h : (system basis lanes nodes encoded r).Holds a)
    (s : Fin 2) (lane : Projection.Lane b) (i : Fin block) :
    a (inputCell s lane i) =
      match lanes.slot lane with
      | none => 0
      | some j => ∑ byte : Fin fb, ∑ bit : Fin 8,
          basis byte bit * a (bitCell j (responseAt s i) byte bit) := by
  have he := h (.inr (.inl (s, lane, i)))
  change MvPolynomial.eval a (bindingForm basis lanes s lane i).toMvPolynomial = 0 at he
  rw [AffineForm.eval_toMvPolynomial] at he
  cases hslot : lanes.slot lane with
  | none => simpa [bindingForm, hslot] using he
  | some j =>
    have hs : a (inputCell s lane i) - (packForm basis j (responseAt s i)).eval a = 0 := by
      simpa [bindingForm, hslot] using he
    rw [eval_packForm] at hs
    exact sub_eq_zero.mp hs

/-- Both response sites obey the same lane-point projection check on their
committed input/output cells. No per-site challenge or endpoint copy appears
in this conclusion. -/
theorem projected_cells (basis : Fin fb → Fin 8 → K)
    (lanes : VerifierReplay.Layout B b) (nodes : Fin block → K)
    (encoded : Fin N → K) (r : Fin b → K)
    (a : Cell B b block polyS nk N fb → K)
    (h : (system basis lanes nodes encoded r).Holds a) (s : Fin 2) :
    Projection.project (outputTable a s) r =
      V2ResponseReplay.extension nodes encoded
        (Projection.project (inputTable a s) r) := by
  funext j
  have he := h (.inr (.inr (s, j)))
  change MvPolynomial.eval a (projectForm nodes encoded s r j).toMvPolynomial = 0 at he
  rw [AffineForm.eval_toMvPolynomial, eval_projectForm] at he
  exact sub_eq_zero.mp he

/-- The narrow representation law for a field's native canonical bytes.
It says their bits linearly reconstruct the field element in a public basis;
it does not assume any verifier acceptance or circuit soundness. -/
structure FieldPack (K : Type) [Field K] (fb : ℕ) where
  bytes : SPBCS.Codec.FieldBytes K fb
  basis : Fin fb → Fin 8 → K
  decode : ∀ x : K,
    (∑ byte : Fin fb, ∑ bit : Fin 8,
      basis byte bit *
        (if (bytes.toBytes x byte).val.testBit bit.val then (1 : K) else 0)) = x

def responseField (r : V2ResponseReplay.Responses K block polyS nk) :
    ResponseIndex block polyS nk → K
  | .inl i => r.1 i
  | .inr i => r.2 i

/-- The response bit cells are bound to the canonical H/Z fields parsed from
the *same original proof bytes* at each ordered slot. The next native bridge
must enforce this copy relation from its byte reader; it is not folded into
an opaque verifier predicate. -/
def ParsedBitAgreement (P : FieldPack K fb)
    (slice : V2ResponseReplay.Slice block polyS nk)
    (proofs : IssuedWalletProof.ProofBytes B)
    (a : Cell B b block polyS nk N fb → K) : Prop :=
  ∀ j : Fin B,
    ∃ r : V2ResponseReplay.Responses K block polyS nk,
      V2ResponseReplay.parse P.bytes slice (proofs j) = some r ∧
      ∀ q : ResponseIndex block polyS nk, ∀ byte : Fin fb, ∀ bit : Fin 8,
        a (bitCell j q byte bit) =
          if (P.bytes.toBytes (responseField r q) byte).val.testBit bit.val
          then 1 else 0

/-- At each active lane, the source cell system reads exactly E's suffix
and H's prefix from that lane's original proof bytes. -/
theorem active_inputs_of_parsed (P : FieldPack K fb)
    (slice : V2ResponseReplay.Slice block polyS nk)
    (lanes : VerifierReplay.Layout B b) (nodes : Fin block → K)
    (encoded : Fin N → K) (point : Fin b → K)
    (proofs : IssuedWalletProof.ProofBytes B)
    (a : Cell B b block polyS nk N fb → K)
    (hbits : ParsedBitAgreement P slice proofs a)
    (hsystem : (system P.basis lanes nodes encoded point).Holds a)
    (j : Fin B) :
    ∃ r : V2ResponseReplay.Responses K block polyS nk,
      V2ResponseReplay.parse P.bytes slice (proofs j) = some r ∧
      inputTable a 0 (lanes.lane j) = V2ResponseReplay.eResponse r ∧
      inputTable a 1 (lanes.lane j) = V2ResponseReplay.hResponse r := by
  obtain ⟨r, hparse, hbit⟩ := hbits j
  refine ⟨r, hparse, ?_, ?_⟩
  · funext i
    have hb := binding_cells P.basis lanes nodes encoded point a hsystem 0 (lanes.lane j) i
    rw [lanes.lookup] at hb
    simp [responseAt, responseField, hbit] at hb
    change a (inputCell 0 (lanes.lane j) i) = V2ResponseReplay.eResponse r i
    exact hb.trans (P.decode _)
  · funext i
    have hb := binding_cells P.basis lanes nodes encoded point a hsystem 1 (lanes.lane j) i
    rw [lanes.lookup] at hb
    simp [responseAt, responseField, hbit] at hb
    change a (inputCell 1 (lanes.lane j) i) = V2ResponseReplay.hResponse r i
    exact hb.trans (P.decode _)

/-! ### The binary field's concrete polynomial-basis coefficients -/

def gf128ByteBitEquiv : (Fin 16 × Fin 8) ≃ Fin 128 :=
  (finProdFinEquiv : Fin 16 × Fin 8 ≃ Fin (16 * 8))

def gf128Basis (byte : Fin 16) (bit : Fin 8) : GF2_128 :=
  gf2_128E (gf128ByteBitEquiv (byte, bit))

private theorem digit_val {m n : ℕ} (a : Fin (m ^ n)) (i : Fin n) :
    ((finFunctionFinEquiv.symm a) i).val = a.val / m ^ i.val % m := by
  rfl

/-- `FieldBytes.ofCoords` writes the 128 polynomial coefficients as a
little-endian integer, then splits it into sixteen native bytes. -/
theorem gf128_native_byte_val (x : GF2_128) (byte : Fin 16) :
    (SPBCS.Codec.FieldBytes.gf2_128.toBytes x byte).val =
      x.toNat / 256 ^ byte.val % 256 := by
  change (finFunctionFinEquiv.symm (Fin.castLE (SPBCS.Codec.FieldBytes.coords_le
    (by norm_num : 1 * 128 ≤ 8 * 16))
    (finFunctionFinEquiv (fun i : Fin 128 =>
      (⟨(gf2_128Coords x i).val, (ZMod.val_lt _).trans_le (by norm_num)⟩ :
        Fin (2 ^ 1))))) byte).val = _
  rw [digit_val, Fin.val_castLE]
  have htotal :
      (finFunctionFinEquiv (fun i : Fin 128 =>
        (⟨(gf2_128Coords x i).val, (ZMod.val_lt _).trans_le (by norm_num)⟩ :
          Fin (2 ^ 1))) : ℕ) = x.toNat := by
    change (finFunctionFinEquiv (finFunctionFinEquiv.symm
      (BitVec.equivFin (m := 128) x)) : ℕ) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [htotal]

/-- Exact native bit order of the GF(2^128) canonical field codec. -/
theorem gf128_native_bit_order (x : GF2_128) (byte : Fin 16) (bit : Fin 8) :
    (SPBCS.Codec.FieldBytes.gf2_128.toBytes x byte).val.testBit bit.val =
      gf2_128Unpack x (gf128ByteBitEquiv (byte, bit)) := by
  rw [gf128_native_byte_val]
  change Nat.testBit (x.toNat / 256 ^ byte.val % 256) bit.val =
    Nat.testBit x.toNat (gf128ByteBitEquiv (byte, bit)).val
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  rw [Nat.testBit_mod_two_pow]
  simp only [bit.isLt, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
  rfl

/-- Under the native bit-order identity, the repository's proved GF(2^128)
polynomial basis reconstructs each field element from its canonical bytes. -/
theorem gf128_decode (x : GF2_128) :
    (∑ byte : Fin 16, ∑ bit : Fin 8,
      gf128Basis byte bit *
        (if (SPBCS.Codec.FieldBytes.gf2_128.toBytes x byte).val.testBit bit.val
          then (1 : GF2_128) else 0)) = x := by
  simp only [gf128Basis, mul_ite, mul_one, mul_zero]
  have hb (byte : Fin 16) (bit : Fin 8) := gf128_native_bit_order x byte bit
  simp_rw [hb]
  calc
    _ = ∑ z : Fin 16 × Fin 8,
        if gf2_128Unpack x (gf128ByteBitEquiv z) then
          gf2_128E (gf128ByteBitEquiv z) else 0 := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ i : Fin 128, if gf2_128Unpack x i then gf2_128E i else 0 :=
      gf128ByteBitEquiv.sum_comp
        (fun i : Fin 128 => if gf2_128Unpack x i then gf2_128E i else 0)
    _ = x := gf2_128_pack_unpack x

def gf128FieldPack : FieldPack GF2_128 16 where
  bytes := SPBCS.Codec.FieldBytes.gf2_128
  basis := gf128Basis
  decode := gf128_decode

/-! ### Honest cells for any canonical field-byte packing -/

def honestInput (lanes : VerifierReplay.Layout B b)
    (responses : Fin B → V2ResponseReplay.Responses K block polyS nk)
    (s : Fin 2) (lane : Projection.Lane b) (i : Fin block) : K :=
  match lanes.slot lane with
  | none => 0
  | some j => responseField (responses j) (responseAt s i)

def honestCells (P : FieldPack K fb) (lanes : VerifierReplay.Layout B b)
    (responses : Fin B → V2ResponseReplay.Responses K block polyS nk)
    (nodes : Fin block → K) (encoded : Fin N → K) :
    Cell B b block polyS nk N fb → K
  | .inl (j, q, byte, bit) =>
      if (P.bytes.toBytes (responseField (responses j) q) byte).val.testBit bit.val
      then 1 else 0
  | .inr (.inl (s, lane, i)) => honestInput lanes responses s lane i
  | .inr (.inr (s, lane, j)) =>
      V2ResponseReplay.extension nodes encoded (honestInput lanes responses s lane) j

/-- The canonical response bytes of `makeBytes` are exactly the response-bit
cells of `honestCells`, for every original proof slot. -/
theorem honest_parsed_bits (P : FieldPack K fb)
    (slice : V2ResponseReplay.Slice block polyS nk)
    (pre : Fin B → Fin slice.before → QROM.Byte)
    (suff : Fin B → Fin slice.after → QROM.Byte)
    (responses : Fin B → V2ResponseReplay.Responses K block polyS nk)
    (lanes : VerifierReplay.Layout B b) (nodes : Fin block → K)
    (encoded : Fin N → K) :
    ParsedBitAgreement P slice
      (fun j => V2ResponseReplay.makeBytes P.bytes slice (pre j) (responses j) (suff j))
      (honestCells P lanes responses nodes encoded) := by
  intro j
  exact ⟨responses j, V2ResponseReplay.parse_makeBytes P.bytes slice (pre j)
    (responses j) (suff j), fun q byte bit => rfl⟩

/-- The concrete byte/field and interpolation assignment satisfies every
polynomial of the GH cell system, for any shared lane challenge. -/
theorem honest_system (P : FieldPack K fb) (lanes : VerifierReplay.Layout B b)
    (responses : Fin B → V2ResponseReplay.Responses K block polyS nk)
    (nodes : Fin block → K) (encoded : Fin N → K) (point : Fin b → K) :
    (system P.basis lanes nodes encoded point).Holds
      (honestCells P lanes responses nodes encoded) := by
  intro e
  rcases e with ⟨j, q, byte, bit⟩ | (⟨s, lane, i⟩ | ⟨s, j⟩)
  · simp only [system, map_mul, map_sub, eval_X, map_one]
    change (if (P.bytes.toBytes (responseField (responses j) q) byte).val.testBit bit.val
      then (1 : K) else 0) *
      ((if (P.bytes.toBytes (responseField (responses j) q) byte).val.testBit bit.val
        then (1 : K) else 0) - 1) = 0
    by_cases hb : (P.bytes.toBytes (responseField (responses j) q) byte).val.testBit bit.val
    · simp [hb]
    · simp [hb]
  · change MvPolynomial.eval _ (bindingForm P.basis lanes s lane i).toMvPolynomial = 0
    rw [AffineForm.eval_toMvPolynomial]
    cases hslot : lanes.slot lane with
    | none => simp [bindingForm, honestCells, inputCell, honestInput, hslot]
    | some j =>
      rw [show (bindingForm P.basis lanes s lane i).eval
        (honestCells P lanes responses nodes encoded) =
        honestInput lanes responses s lane i -
          (packForm P.basis j (responseAt s i)).eval
            (honestCells P lanes responses nodes encoded) by
              simp [bindingForm, honestCells, inputCell, hslot]]
      rw [eval_packForm]
      simp only [bitCell, honestCells, honestInput, hslot]
      rw [P.decode]
      exact sub_self _
  · change MvPolynomial.eval _ (projectForm nodes encoded s point j).toMvPolynomial = 0
    rw [AffineForm.eval_toMvPolynomial, eval_projectForm]
    have he : ∀ lane,
        outputTable (honestCells P lanes responses nodes encoded) s lane =
          V2ResponseReplay.extension nodes encoded
            (inputTable (honestCells P lanes responses nodes encoded) s lane) := by
      intro lane
      funext j
      rfl
    rw [Projection.complete (V2ResponseReplay.extension nodes encoded)
      (inputTable (honestCells P lanes responses nodes encoded) s)
      (outputTable (honestCells P lanes responses nodes encoded) s) he point]
    exact sub_self _

/-- Any ordered table of proof bytes whose two native response arrays parse
has one honest assignment for the *same* response-bit, E/H input, and E/H
output cells. The witness uses the original bytes; no reserialization premise
or independently chosen endpoint tape is needed. -/
theorem honest_frontend_of_parses (P : FieldPack K fb)
    (slice : V2ResponseReplay.Slice block polyS nk)
    (proofs : IssuedWalletProof.ProofBytes B)
    (hparse : ∀ j : Fin B, ∃ r : V2ResponseReplay.Responses K block polyS nk,
      V2ResponseReplay.parse P.bytes slice (proofs j) = some r)
    (lanes : VerifierReplay.Layout B b) (nodes : Fin block → K)
    (encoded : Fin N → K) (point : Fin b → K) :
    ∃ a : Cell B b block polyS nk N fb → K,
      ParsedBitAgreement P slice proofs a ∧
      (system P.basis lanes nodes encoded point).Holds a := by
  let responses : Fin B → V2ResponseReplay.Responses K block polyS nk :=
    fun j => Classical.choose (hparse j)
  refine ⟨honestCells P lanes responses nodes encoded, ?_,
    honest_system P lanes responses nodes encoded point⟩
  intro j
  exact ⟨responses j, Classical.choose_spec (hparse j), fun q byte bit => rfl⟩

end GordieHowe.Folding.V2ResponseCells
