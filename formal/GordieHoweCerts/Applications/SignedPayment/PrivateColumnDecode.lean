-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnSource

@[expose] public section

/-! Construct private binary wallet ports from the extracted assignment.
Unselected query positions use inert zero values; only selected positions
occur in the completed wallet's physical row and nonce splice. -/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnDecode

open GordieHowe.QROM GordieHowe.SPBCS
open V2SignedPrivateOuter V2SignedPrivateSourceEmbed V2SignedPrivateTraceCheck
open V2SignedFreshCompletion V2SignedPrivateLeaf
open V2WalletWireSignedRows V2WalletWireSigned
open SignedPaymentPrivateColumnBlock SignedPaymentPrivateColumnSource
open SignedPaymentFreshOpening V2OpeningEquations V2OpeningPrivateLeaf

structure Layout
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (R : AggregateNativeScheme.Branch O b m)
    (base : HCert) (hidden : ℕ) where
  trace : Fin 34 → Trace
  fragment : ∀ j : Fin 34, j.val < hidden → Fragment R.program (trace j)
  bitPorts : ∀ j : Fin 34, (hj : j.val < hidden) →
    BitPorts R.program (trace j)
  rowMatch : ∀ j : Fin 34, j.val < hidden → (trace j).matches = true
  sourceFlag : ∀ (i : Fin 54) (j : Fin 34), j.val < hidden →
    flagAt base.rows (finProdFinEquiv (i, j)).val =
      some ((trace j).sources[i.val]!.short)

structure Raw
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (R : AggregateNativeScheme.Branch O b m)
    (w : GKRClaims.Coordinate O.code.k → GF2_256)
    (base : HCert) (hidden : ℕ)
    extends Layout R base hidden where
  valuation : ℕ → GF2_256
  one : valuation 0 = 1
  coordinate : ∀ q : Fin O.code.k, ∀ lane : Fin 16,
    valuation (1 + 16 * q.val + lane.val) = w (q, lane)

def rawBits {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    {base : HCert} {hidden : ℕ} (D : Raw R w base hidden)
    (j : Fin 34) : PayloadBits :=
  if j.val < hidden then extractedPayload (D.trace j) D.valuation
  else fun _ _ => false

def rawCells {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    {base : HCert} {hidden : ℕ} (D : Raw R w base hidden)
    (j : Fin 34) : PayloadCells :=
  if j.val < hidden then extractedCells (D.trace j) D.valuation
  else fun _ => 0

def rawInverse {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    {base : HCert} {hidden : ℕ} (D : Raw R w base hidden)
    (j : Fin 34) : Fin 54 → GF2_256 :=
  if j.val < hidden then extractedInverse (D.trace j) D.valuation
  else fun _ => 0

def rawShort {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    {base : HCert} {hidden : ℕ} (D : Raw R w base hidden)
    (j : Fin 34) : Fin 54 → Bool :=
  if j.val < hidden then fun i => (D.trace j).sources[i.val]!.short
  else fun _ => true

theorem zero_word_binds : WordBinds (fun _ _ => false) (fun _ => (0 : GF2_256)) := by
  intro i
  simp [liftBits]

theorem zero_canonical : CanonicalGates (fun _ => true)
    (fun _ _ => false) (fun _ => (0 : GF2_256)) (fun _ => 0) := by
  intro i
  simp [CanonicalGates, outerDelta]

theorem raw_gates
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    {base : HCert} {hidden : ℕ} (D : Raw R w base hidden)
    (hliteral : AggregateNativeScheme.Literal R w)
    (j : Fin 34) (hj : j.val < hidden) :
    PayloadGates (D.trace j).base (D.trace j).coefficients
      (D.trace j).betas (D.trace j).beta[0]!
      (D.trace j).placeholder (rawBits D j) (rawCells D j) ∧
    CanonicalGates (rawShort D j) (rawBits D j)
      (rawCells D j) (rawInverse D j) := by
  have hports := extracted_ports_of_source R.program (D.trace j)
    (D.bitPorts j hj) w hliteral.1 hliteral.2.1 hliteral.2.2.1
    D.valuation D.one D.coordinate
  have hgates := gates_of_branch_literal R (D.trace j) (D.fragment j hj)
    w hliteral D.valuation D.one D.coordinate
    (extractedPayload (D.trace j) D.valuation)
    (extractedCells (D.trace j) D.valuation)
    (extractedInverse (D.trace j) D.valuation) hports.2.1
    (D.rowMatch j hj)
  simpa only [rawBits, rawCells, rawShort, rawInverse,
    if_pos hj] using hgates

noncomputable def gatedPort
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    {base : HCert} {hidden : ℕ} (D : Raw R w base hidden)
    (hliteral : AggregateNativeScheme.Literal R w) :
    GatedPort base hidden (rawBits D) where
  cells := rawCells D
  inverse := rawInverse D
  short := rawShort D
  bind := by
    intro j
    by_cases hj : j.val < hidden
    · exact (raw_gates D hliteral j hj).1.1
    · simpa only [rawBits, rawCells, if_neg hj] using zero_word_binds
  canonical := by
    intro j
    by_cases hj : j.val < hidden
    · exact (raw_gates D hliteral j hj).2
    · simpa only [rawBits, rawCells, rawShort, rawInverse,
        if_neg hj] using zero_canonical
  sourceFlag := by
    intro i j hj
    simpa only [rawShort, if_pos hj] using D.sourceFlag i j hj

/-- The q selected 512-bit nonces are read in the same row-major order as
the native gap splice. Every bit is extracted from its committed binary
coordinate cell; no separate nonce witness is supplied. -/
def rawNonceBits
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    {base : HCert} {hidden : ℕ} (D : Raw R w base hidden)
    (hhidden : hidden ≤ 34) : Fin (512 * hidden) → Bool :=
  fun ordinal =>
    let j : Fin 34 := ⟨ordinal.val / 512, by
      have := ordinal.isLt
      omega⟩
    let bit : Fin 512 := ⟨ordinal.val % 512, Nat.mod_lt _ (by decide)⟩
    readBoolean (D.valuation (1 + (D.trace j).nonceCells[bit.val]!))

theorem rawNonceBits_selected
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    {base : HCert} {hidden : ℕ} (D : Raw R w base hidden)
    (hhidden : hidden ≤ 34) (j : Fin 34) (hj : j.val < hidden)
    (bit : Fin 512) :
    rawNonceBits D hhidden
      ⟨512 * j.val + bit.val, by have := bit.isLt; omega⟩ =
      readBoolean (D.valuation (1 + (D.trace j).nonceCells[bit.val]!)) := by
  have hdiv : (512 * j.val + bit.val) / 512 = j.val := by
    have := bit.isLt
    omega
  have hmod : (512 * j.val + bit.val) % 512 = bit.val := by
    have := bit.isLt
    omega
  unfold rawNonceBits
  simp only [Fin.val_mk, hdiv, hmod]

/-- The complete wallet passed to the ordered public verifier is built from
public typed sections and recovered binary source ports. -/
noncomputable def walletOfRaw
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    (seed : Fin 32 → QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (arithmetic : ACert) (base : HCert)
    (sealBytes : Fin 32 → QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (D : Raw R w base hidden)
    (hliteral : AggregateNativeScheme.Literal R w) :
    SignedPaymentPrivateColumnBlock.Wallet where
  seed := seed
  phase := phase
  arithmetic := arithmetic
  binary := base
  sealBytes := sealBytes
  hidden := hidden
  fits := hhidden
  nonces := rawNonceBits D hhidden
  payload := rawBits D
  canonical := gatedPort D hliteral

theorem walletOfRaw_selected_payload
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    (seed : Fin 32 → QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (arithmetic : ACert) (base : HCert)
    (sealBytes : Fin 32 → QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (D : Raw R w base hidden)
    (hliteral : AggregateNativeScheme.Literal R w)
    (j : Fin 34) (hj : j.val < hidden) :
    (walletOfRaw seed phase arithmetic base sealBytes hidden hhidden D hliteral).payload j =
      extractedPayload (D.trace j) D.valuation := by
  simp [walletOfRaw, rawBits, hj]

theorem walletOfRaw_selected_cells
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    {R : AggregateNativeScheme.Branch O b m}
    {w : GKRClaims.Coordinate O.code.k → GF2_256}
    (seed : Fin 32 → QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (arithmetic : ACert) (base : HCert)
    (sealBytes : Fin 32 → QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (D : Raw R w base hidden)
    (hliteral : AggregateNativeScheme.Literal R w)
    (j : Fin 34) (hj : j.val < hidden) :
    extractedCells (D.trace j) D.valuation =
      (walletOfRaw seed phase arithmetic base sealBytes hidden hhidden D hliteral).canonical.cells j := by
  simp [walletOfRaw, gatedPort, rawCells, hj]

/-- Public source-row and SHA-fragment metadata for one selected query.
The `Layout` owns the affine/bit row IDs and source run tags; this record
binds their field coefficients to deterministic replay and the SHA rows to
the public claimed digest. -/
structure PublicColumn
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (R : AggregateNativeScheme.Branch O b m)
    (base : HCert) (hidden : ℕ)
    (layout : Layout R base hidden)
    (i : SignedPaymentFreshOpening.HInput)
    (j : Fin 34) (hj : j.val < hidden) (claimed : Digest 32) where
  shaTrace : AggregateNativeSHATrace.Trace
  outputs : Array ℕ
  shaFragment : SHAFragment R.program shaTrace outputs
    (layout.bitPorts j hj).zeroCell
    (layout.trace j).firstWordBit
    (fun z => (layout.trace j).nonceCells[z.val]!) claimed
  shaShape : shaTrace.shapeCheck = true
  shaLeaf : AggregateNativeSHAGenericSchedule.leafCheck shaTrace outputs = true
  shaFinal : AggregateNativeSHAGenericSchedule.leafFinalFeedCheck = true
  baseEq : (layout.trace j).base = replayRF base i j
  coeffEq : (layout.trace j).coefficients =
    rowCoefficients i.challenges (coefficients i)
  betaEq : (layout.trace j).betas =
    batchCoefficients i.prior.batch (queryPoint i j)
  betaREq : (layout.trace j).beta[0]! =
    batchRow i.prior.batch.r (queryPoint i j)
  placeholderEq : (layout.trace j).placeholder = sourceWords (sent base) j

/-- All secret payload, cell, and nonce equalities in `ColumnPort` are
computed from the extracted assignment. Only structural public metadata
and SHA fragment rows remain as inputs. -/
noncomputable def columnPort
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (R : AggregateNativeScheme.Branch O b m)
    (w : GKRClaims.Coordinate O.code.k → GF2_256)
    (seed : Fin 32 → QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (arithmetic : ACert) (base : HCert)
    (sealBytes : Fin 32 → QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (D : Raw R w base hidden)
    (hliteral : AggregateNativeScheme.Literal R w)
    (i : SignedPaymentFreshOpening.HInput)
    (j : Fin 34) (hj : j.val < hidden) (claimed : Digest 32)
    (C : PublicColumn R base hidden D.toLayout i j hj claimed) :
    ColumnPort R w
      (walletOfRaw seed phase arithmetic base sealBytes hidden hhidden D hliteral)
      i j claimed where
  selected := hj
  trace := D.trace j
  fragment := D.fragment j hj
  ports := D.bitPorts j hj
  shaTrace := C.shaTrace
  outputs := C.outputs
  shaFragment := C.shaFragment
  shaShape := C.shaShape
  shaLeaf := C.shaLeaf
  shaFinal := C.shaFinal
  valuation := D.valuation
  one := D.one
  coordinate := D.coordinate
  rowMatch := D.rowMatch j hj
  base := by
    simpa only [walletOfRaw, publicRF] using C.baseEq
  coefficients := C.coeffEq
  betas := C.betaEq
  betaR := C.betaREq
  placeholder := by
    simpa only [walletOfRaw] using C.placeholderEq
  payload := walletOfRaw_selected_payload seed phase arithmetic base sealBytes
    hidden hhidden D hliteral j hj |>.symm
  cells := walletOfRaw_selected_cells seed phase arithmetic base sealBytes
    hidden hhidden D hliteral j hj
  nonceBits := by
    intro z
    simpa only [walletOfRaw] using rawNonceBits_selected D hhidden j hj z

end GordieHowe.Folding.SignedPaymentPrivateColumnDecode
