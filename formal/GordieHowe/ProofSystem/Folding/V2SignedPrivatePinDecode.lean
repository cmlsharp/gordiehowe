-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateRawBridge
public import GordieHowe.ProofSystem.Folding.AggregateNativeScheme

@[expose] public section

/-!
# A proof-carrying deserializer for the native binary source program

`CertifiedSection` reads source corners, the zero-pad address and ordered bit
addresses directly from a byte array. Its validity fields are checks on the
decoded bytes. The resulting `Program.base` is defined from that decoded
stream, so there is no second, independently supplied corner vector.

The fixed seed-41 stream is too large to reflect into a kernel term here.
`analysis/aggregation/check_signed_private_program.lean` checks its complete
physical byte stream, while this module proves what a certified deserialization
means for any fresh stream, including the native little-endian coefficient
codec and every source-corner address.
-/

namespace GordieHowe.Folding.V2SignedPrivatePinDecode

open GordieHowe GordieHowe.QROM
open GordieHowe.Folding.AggregateNativeRows
open GordieHowe.Folding.V2SignedPrivateRawBridge
open GordieHowe.Folding.V2SignedPrivateSourceEmbed
open GordieHowe.Folding.V2SignedBatchCodec
open GKR SwitchChain SwitchFlatSchedule

variable {k e t bits : ℕ}

/-- Eight little-endian bytes, if the complete word is present. -/
def read64? (data : ByteArray) (offset : ℕ) : Option ℕ :=
  if offset + 8 ≤ data.size then
    some ((List.range 8).reverse.foldl
      (fun acc i => 256 * acc + data[offset+i]!.toNat) 0)
  else none

/-- The exact 32-byte field coefficient following three LE64 indices. -/
def readField? (data : ByteArray) (offset : ℕ) :
    Option (Fin 32 → GordieHowe.QROM.Byte) :=
  if offset + 32 ≤ data.size then
    some (fun i => Fin.ofNat 256 (data[offset+i.val]!.toNat))
  else none

def readCorner? (data : ByteArray) (offset : ℕ) : Option RawCorner := do
  let equation ← read64? data offset
  let left ← read64? data (offset+8)
  let right ← read64? data (offset+16)
  let coefficient ← readField? data (offset+24)
  return ⟨equation,left,right,coefficient⟩

/-- Offset following the `/1` tag, budget/query words, A schedule and empty
source section, and H schedule plus its two counters. The optional radius
prefix is 29 bytes. The standalone stream checker validates each preceding
word before using this offset. -/
def signedHSourceStart (radius : Bool) : ℕ :=
  (if radius then 29 else 0) + 25 + 16 +
    (8 + 2*16 + 16 + 8 + 8 + 512*8 + 8) +
    (8 + 3*16 + 16)

theorem signedHSourceStart_fixed : signedHSourceStart false = 4289 := by decide
theorem signedHSourceStart_radius : signedHSourceStart true = 4318 := by decide

def decodedCorner (data : ByteArray) (start : ℕ) (i : ℕ) : RawCorner :=
  (readCorner? data (start+56*i)).getD ⟨0,0,0,fun _ => 0⟩

/-- Native numeric slots are constant one (0) or one of 16 coordinates in
each of the `k` rows. -/
def validSlot (k n : ℕ) : Prop := n = 0 ∨ (0 < n ∧ n ≤ 16*k)

def coordinate (k n : ℕ) (h : 0 < n ∧ n ≤ 16*k) :
    GKRClaims.Coordinate k :=
  (⟨(n-1)/16, by omega⟩, ⟨(n-1)%16, Nat.mod_lt _ (by omega)⟩)

theorem coordinate_numeric (k n : ℕ) (h : 0 < n ∧ n ≤ 16*k) :
    1 + 16 * (coordinate k n h).1.val + (coordinate k n h).2.val = n := by
  simp only [coordinate]
  omega

def optionalCoordinate (k n : ℕ) (h : validSlot k n) :
    Option (GKRClaims.Coordinate k) :=
  if hz : n = 0 then none else some (coordinate k n (by
    rcases h with hzero | hpos
    · exact False.elim (hz hzero)
    · exact hpos))

theorem optionalCoordinate_numeric (k n : ℕ) (h : validSlot k n) :
    numericSlot (optionalCoordinate k n h) = n := by
  by_cases hz : n = 0
  · simp [optionalCoordinate, hz, numericSlot]
  · simp only [optionalCoordinate, dite_eq_right hz, numericSlot]
    exact coordinate_numeric k n _

/-- A validated native field section. Every executable datum is read from
`data`; the proof fields only establish bounds, nonzero coefficients and
native ordering. The section starts immediately after its two LE64 counters. -/
structure CertifiedSection (k e t bits : ℕ) where
  data : ByteArray
  sourceStart : ℕ
  sourceStartBound : 16 ≤ sourceStart
  sourceHeader : read64? data (sourceStart-16) = some e ∧
    read64? data (sourceStart-8) = some t
  sourcePresent : ∀ i : Fin t,
    readCorner? data (sourceStart+56*i.val) =
      some (decodedCorner data sourceStart i.val)
  sourceEquation : ∀ i : Fin t,
    (decodedCorner data sourceStart i.val).equation < e
  sourceLeft : ∀ i : Fin t,
    validSlot k (decodedCorner data sourceStart i.val).left
  sourceRight : ∀ i : Fin t,
    validSlot k (decodedCorner data sourceStart i.val).right
  sourceCoefficient : ∀ i : Fin t,
    nativeCodec (decodedCorner data sourceStart i.val).coefficient ≠ 0
  ordered : ∀ i : Fin t, (next : i.val+1 < t) →
    (decodedCorner data sourceStart i.val).equation ≤
      (decodedCorner data sourceStart (i.val+1)).equation
  zeroPresent : read64? data (sourceStart+56*t) =
    some ((read64? data (sourceStart+56*t)).getD 0)
  zeroValid : (read64? data (sourceStart+56*t)).getD 0 < 16*k
  bitsHeader : read64? data (sourceStart+56*t+8) = some bits
  bitPresent : ∀ i : Fin bits,
    read64? data (sourceStart+56*t+16+8*i.val) =
      some ((read64? data (sourceStart+56*t+16+8*i.val)).getD 0)
  bitValid : ∀ i : Fin bits,
    (read64? data (sourceStart+56*t+16+8*i.val)).getD 0 < 16*k
  mapsZero : read64? data (sourceStart+56*t+16+8*bits) = some 0

/-- All validity obligations are finite and decidable. Checking adjacent row
order is linear in the source corner count. -/
def valid (data : ByteArray) (start k e t bits : ℕ) : Prop :=
  16 ≤ start ∧
  (read64? data (start-16) = some e ∧ read64? data (start-8) = some t) ∧
  (∀ i : Fin t, readCorner? data (start+56*i.val) =
    some (decodedCorner data start i.val)) ∧
  (∀ i : Fin t, (decodedCorner data start i.val).equation < e) ∧
  (∀ i : Fin t, validSlot k (decodedCorner data start i.val).left) ∧
  (∀ i : Fin t, validSlot k (decodedCorner data start i.val).right) ∧
  (∀ i : Fin t, nativeCodec (decodedCorner data start i.val).coefficient ≠ 0) ∧
  (∀ i : Fin t, (next : i.val+1 < t) →
    (decodedCorner data start i.val).equation ≤
      (decodedCorner data start (i.val+1)).equation) ∧
  (read64? data (start+56*t) =
    some ((read64? data (start+56*t)).getD 0)) ∧
  ((read64? data (start+56*t)).getD 0 < 16*k) ∧
  (read64? data (start+56*t+8) = some bits) ∧
  (∀ i : Fin bits, read64? data (start+56*t+16+8*i.val) =
    some ((read64? data (start+56*t+16+8*i.val)).getD 0)) ∧
  (∀ i : Fin bits,
    (read64? data (start+56*t+16+8*i.val)).getD 0 < 16*k) ∧
  read64? data (start+56*t+16+8*bits) = some 0

def ofValid (data : ByteArray) (start k e t bits : ℕ)
    (h : valid data start k e t bits) : CertifiedSection k e t bits := by
  rcases h with ⟨hstart,hheader,hpresent,heq,hleft,hright,hcoeff,horder,
    hzero,hzeroValid,hbits,hbitPresent,hbitValid,hmaps⟩
  exact {
    data := data, sourceStart := start, sourceStartBound := hstart,
    sourceHeader := hheader, sourcePresent := hpresent,
    sourceEquation := heq, sourceLeft := hleft, sourceRight := hright,
    sourceCoefficient := hcoeff, ordered := horder,
    zeroPresent := hzero, zeroValid := hzeroValid,
    bitsHeader := hbits, bitPresent := hbitPresent, bitValid := hbitValid,
    mapsZero := hmaps }

/-- Executable validation and construction of the *same* typed program from
the decoded bytes. -/
def certify? (data : ByteArray) (start k e t bits : ℕ) :
    Option (CertifiedSection k e t bits) :=
  letI : ∀ i : Fin t,
      Decidable (validSlot k (decodedCorner data start i.val).left) :=
    fun _ => by unfold validSlot; infer_instance
  letI : ∀ i : Fin t,
      Decidable (validSlot k (decodedCorner data start i.val).right) :=
    fun _ => by unfold validSlot; infer_instance
  letI : Decidable (valid data start k e t bits) := by
    unfold valid
    infer_instance
  if h : valid data start k e t bits then
    some (ofValid data start k e t bits h)
  else none

theorem ofValid_data (data : ByteArray) (start k e t bits : ℕ)
    (h : valid data start k e t bits) :
    (ofValid data start k e t bits h).data = data ∧
    (ofValid data start k e t bits h).sourceStart = start := by
  rcases h with ⟨hstart,hheader,hpresent,heq,hleft,hright,hcoeff,horder,
    hzero,hzeroValid,hbits,hbitPresent,hbitValid,hmaps⟩
  constructor <;> rfl

theorem certify?_sound {data : ByteArray} {start k e t bits : ℕ}
    {p : CertifiedSection k e t bits}
    (h : certify? data start k e t bits = some p) :
    p.data = data ∧ p.sourceStart = start := by
  unfold certify? at h
  split at h
  · rename_i hv
    have hp : p = ofValid data start k e t bits hv := by
      simpa only [Option.some.injEq] using h.symm
    subst p
    exact ofValid_data data start k e t bits hv
  · simp at h

theorem certify?_complete (data : ByteArray) (start k e t bits : ℕ)
    (h : valid data start k e t bits) :
    ∃ p : CertifiedSection k e t bits,
      certify? data start k e t bits = some p := by
  refine ⟨ofValid data start k e t bits h, ?_⟩
  simp [certify?, h]

def CertifiedSection.raw (p : CertifiedSection k e t bits) (i : Fin t) : RawCorner :=
  decodedCorner p.data p.sourceStart i.val

def CertifiedSection.zeroSlot (p : CertifiedSection k e t bits) : ℕ :=
  (read64? p.data (p.sourceStart+56*t)).getD 0

def CertifiedSection.bitSlot (p : CertifiedSection k e t bits) (i : Fin bits) : ℕ :=
  (read64? p.data (p.sourceStart+56*t+16+8*i.val)).getD 0

/-- The native source program reconstructed from this one physical section. -/
def CertifiedSection.program (p : CertifiedSection k e t bits) :
    Program GF2_256 k e t bits where
  base i :=
    { equation := ⟨(p.raw i).equation,p.sourceEquation i⟩
      left := optionalCoordinate k (p.raw i).left (p.sourceLeft i)
      right := optionalCoordinate k (p.raw i).right (p.sourceRight i)
      coefficient := nativeCodec (p.raw i).coefficient
      coefficient_ne := p.sourceCoefficient i }
  zeroPad := coordinate k (1+p.zeroSlot) (by
    have hz : p.zeroSlot < 16*k := p.zeroValid
    omega)
  bitCell i := coordinate k (1+p.bitSlot i) (by
    have hb : p.bitSlot i < 16*k := p.bitValid i
    omega)

theorem CertifiedSection.base_from_bytes (p : CertifiedSection k e t bits)
    (i : Fin t) :
    sourceCorner ((p.program).base i) = (p.raw i).typed := by
  simp only [sourceCorner, RawCorner.typed, CertifiedSection.program,
    CertifiedSection.raw]
  congr 1
  · exact optionalCoordinate_numeric k _ (p.sourceLeft i)
  · exact optionalCoordinate_numeric k _ (p.sourceRight i)

theorem CertifiedSection.raw_present (p : CertifiedSection k e t bits)
    (i : Fin t) :
    readCorner? p.data (p.sourceStart+56*i.val) = some (p.raw i) :=
  p.sourcePresent i

theorem CertifiedSection.base_equation_next (p : CertifiedSection k e t bits)
    (i : Fin t) (h : i.val+1 < t) :
    ((p.program).base i).equation.val ≤
      ((p.program).base ⟨i.val+1,h⟩).equation.val :=
  p.ordered i h

theorem CertifiedSection.zeroPad_from_bytes (p : CertifiedSection k e t bits) :
    numericSlot (some p.program.zeroPad) = 1+p.zeroSlot := by
  exact coordinate_numeric k (1+p.zeroSlot) (by
    have hz : p.zeroSlot < 16*k := p.zeroValid
    omega)

theorem CertifiedSection.bitCell_from_bytes (p : CertifiedSection k e t bits)
    (i : Fin bits) :
    numericSlot (some (p.program.bitCell i)) = 1+p.bitSlot i := by
  exact coordinate_numeric k (1+p.bitSlot i) (by
    have hb : p.bitSlot i < 16*k := p.bitValid i
    omega)

/-- Use the deserialized section itself as the binary branch of the
aggregation relation. No independent `Program.base` or source-row equality is
an argument to this constructor. Sites and the RS schedule remain explicit
public geometry, just as in `AggregateNativeScheme.Branch`. -/
def CertifiedSection.binaryBranch {b m : ℕ}
    {H : Oracle GF2_256} {e t : ℕ}
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : ShapeChain GF2_256 H.code.k depth) :
    AggregateNativeScheme.Branch H b m where
  equations := e
  corners := t
  program := p.program
  sites := sites
  site := site
  depth := depth
  positive := positive
  shapes := shapes

theorem CertifiedSection.binaryBranch_source_from_bytes {b m : ℕ}
    {H : Oracle GF2_256} {e t : ℕ}
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : ShapeChain GF2_256 H.code.k depth)
    (i : Fin t) :
    sourceCorner (((p.binaryBranch sites site depth positive shapes).program).base i) =
      (p.raw i).typed :=
  p.base_from_bytes i

/-- An extracted assignment for a pair built from this byte-derived branch
satisfies the source equations of precisely the deserialized program. -/
theorem CertifiedSection.source_literal_of_extracted
    {b m e t : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
    (L : AggregateNativeScheme.Branch A b m)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : ShapeChain GF2_256 H.code.k depth)
    (w : AggregationVerified.Assignments A H)
    (hw : ((),w) ∈ AggregationVerified.relation
      (AggregateNativeScheme.pair L
        (p.binaryBranch sites site depth positive shapes)))
    (n : Fin e) :
    p.program.literal (GKRClaims.assignment w.2)
      (p.program.sourceEquation n) = 0 := by
  have h := (AggregateNativeScheme.extracted_iff L
    (p.binaryBranch sites site depth positive shapes) w).mp hw
  exact h.2.1.1 n

/-- A successful finite byte check fixes each source corner in the actual
binary branch used by extraction to the physical 56-byte record. -/
theorem checked_branch_corner {b m e t : ℕ} {H : Oracle GF2_256}
    (data : ByteArray) (start : ℕ)
    (p : CertifiedSection H.code.k e t (256*m))
    (hcheck : certify? data start H.code.k e t (256*m) = some p)
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : ShapeChain GF2_256 H.code.k depth)
    (i : Fin t) :
    ∃ c : RawCorner,
      readCorner? data (start+56*i.val) = some c ∧
      sourceCorner (((p.binaryBranch sites site depth positive shapes).program).base i) =
        c.typed := by
  rcases certify?_sound hcheck with ⟨hdata,hstart⟩
  refine ⟨p.raw i, ?_, p.binaryBranch_source_from_bytes
    sites site depth positive shapes i⟩
  simpa only [hdata,hstart] using p.raw_present i

end GordieHowe.Folding.V2SignedPrivatePinDecode
