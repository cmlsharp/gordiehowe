-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnBlock
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateSourceEmbed

@[expose] public section

/-! Bind each checked private H column to a literal row of the extracted
binary native program. The metadata equations identify the wallet's public
coefficients, physical bit cells, and selected nonce ports with that row. -/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnSource

open GordieHowe.QROM GordieHowe.SPBCS
open SignedPaymentPrivateColumnBlock
open V2SignedPrivateSourceEmbed V2SignedPrivateTraceCheck
open V2SignedPrivateLeaf V2SignedPrivateOuter V2OpeningPrivateLeaf
open V2OpeningEquations V2AuthenticatedOpening
open V2SignedSolvePart
open V2WalletWireSigned
open V2SignedOpeningPair SignedPaymentFreshOpening
open V2WalletWireNativeTranscript

/-- Finite source-fragment and SHA checks for one selected H column. Every
array equality here is structural metadata: it relates actual source rows
and assignment ports to the publicly replayed wallet coefficients. -/
structure ColumnPort
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (R : AggregateNativeScheme.Branch O b m)
    (w : GKRClaims.Coordinate O.code.k → GF2_256)
    (wallet : Wallet) (i : SignedPaymentFreshOpening.HInput)
    (j : Fin 34) (claimed : Digest 32) where
  selected : j.val < wallet.hidden
  trace : Trace
  fragment : Fragment R.program trace
  ports : BitPorts R.program trace
  shaTrace : AggregateNativeSHATrace.Trace
  outputs : Array ℕ
  shaFragment : SHAFragment R.program shaTrace outputs ports.zeroCell
    trace.firstWordBit (fun z => trace.nonceCells[z.val]!) claimed
  shaShape : shaTrace.shapeCheck = true
  shaLeaf : AggregateNativeSHAGenericSchedule.leafCheck shaTrace outputs = true
  shaFinal : AggregateNativeSHAGenericSchedule.leafFinalFeedCheck = true
  valuation : ℕ → GF2_256
  one : valuation 0 = 1
  coordinate : ∀ q : Fin O.code.k, ∀ lane : Fin 16,
    valuation (1 + 16 * q.val + lane.val) = w (q, lane)
  rowMatch : trace.matches = true
  base : trace.base = publicRF wallet i j
  coefficients : trace.coefficients =
    rowCoefficients i.challenges (SignedPaymentPrivateColumnBlock.coefficients i)
  betas : trace.betas = batchCoefficients i.prior.batch (queryPoint i j)
  betaR : trace.beta[0]! = batchRow i.prior.batch.r (queryPoint i j)
  placeholder : trace.placeholder = sourceWords (sent wallet.binary) j
  payload : extractedPayload trace valuation = wallet.payload j
  cells : extractedCells trace valuation = wallet.canonical.cells j
  nonceBits : ∀ z : Fin 512,
    wallet.nonces ⟨512 * j.val + z.val, by
      have := j.isLt
      have := wallet.fits
      have := selected
      omega⟩ =
      readBoolean (valuation (1 + trace.nonceCells[z.val]!))

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- A literal extracted source fragment supplies the two affine equations
and the exact SHA digest asserted by the selected column check. -/
theorem column_affine_digest
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (R : AggregateNativeScheme.Branch O b m)
    (w : GKRClaims.Coordinate O.code.k → GF2_256)
    (hliteral : AggregateNativeScheme.Literal R w)
    (wallet : Wallet) (i : SignedPaymentFreshOpening.HInput)
    (j : Fin 34) (hj : j.val < wallet.hidden)
    (claimed : Digest 32)
    (P : ColumnPort R w wallet i j claimed) :
    PayloadGates (publicRF wallet i j)
      (rowCoefficients i.challenges (SignedPaymentPrivateColumnBlock.coefficients i))
      (batchCoefficients i.prior.batch (queryPoint i j))
      (batchRow i.prior.batch.r (queryPoint i j))
      (sourceWords (sent wallet.binary) j)
      (wallet.payload j) (wallet.canonical.cells j) ∧
    claimed = V2WalletHash.SHA256.digest (1 :: inputBytes
      ((Codec.chunks 34 64 wallet.completion.fresh.nonces) j)
      (payloadValue (wallet.payload j) 1, payloadValue (wallet.payload j) 0)
      (privateEntries (sent wallet.binary) j (privateWords (wallet.payload j))) j) := by
  let payload := extractedPayload P.trace P.valuation
  let privateSent := privateEntries (sent wallet.binary) j (privateWords payload)
  let rf := (payloadValue payload 1, payloadValue payload 0)
  have hinput : inputBytes (extractedSalt P.trace P.valuation) rf privateSent j =
      inputBytes (extractedSalt P.trace P.valuation) rf privateSent j := rfl
  have hsource := selected_leaf_of_branch_literal R P.trace P.fragment P.ports
    P.shaTrace P.outputs claimed P.shaFragment P.shaShape P.shaLeaf P.shaFinal
    w hliteral P.valuation P.one P.coordinate P.rowMatch
    (sent wallet.binary) privateSent j rf hinput
  have hsalt := selected_salt_eq P.trace P.valuation wallet.hidden wallet.fits
    wallet.binary.nonces wallet.nonces wallet.completion.fresh.nonces rfl j hj
    P.nonceBits
  constructor
  · simpa only [P.base, P.coefficients, P.betas, P.betaR, P.placeholder,
      P.payload, P.cells] using hsource.1.1
  · calc
      claimed = V2WalletHash.SHA256.digest
          (1 :: inputBytes (extractedSalt P.trace P.valuation) rf privateSent j) := hsource.2
      _ = _ := by
        rw [← hsalt]
        simp only [rf, privateSent, payload, P.payload]

/-- Public checks made before the private source rows are instantiated. -/
structure PublicChecks (wallet : Wallet) (cap : ℕ)
    (i : SignedPaymentFreshOpening.HInput)
    (claimed : Fin 34 → Digest 32) (branch : List (Digest 32)) : Prop where
  capacity : 56 * 16 ≤ cap
  firstRowTags : ∀ j : Fin 34,
    V2SignedFreshCompletion.flagAt wallet.binary.rows (34 + j.val) = some true
  siblings : path (parsed wallet.binary) = some branch
  opening : V2SignedPublicDigestOpening.DigestCheck (hashOracle cap)
    (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
    wallet.binary.root (positions i.ix)
    (publicDigests wallet cap i claimed) branch

/-- The actual binary source literal derives both private fields of the
batch verifier's `Checks`; the remaining four fields are public checks. -/
theorem checks_of_literal
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (R : AggregateNativeScheme.Branch O b m)
    (w : GKRClaims.Coordinate O.code.k → GF2_256)
    (hliteral : AggregateNativeScheme.Literal R w)
    (wallet : Wallet) (cap : ℕ) (i : SignedPaymentFreshOpening.HInput)
    (claimed : Fin 34 → Digest 32) (branch : List (Digest 32))
    (pub : PublicChecks wallet cap i claimed branch)
    (ports : ∀ j : Fin 34, (hj : j.val < wallet.hidden) →
      ColumnPort R w wallet i j (claimed j)) :
    Checks wallet cap i claimed branch := by
  refine ⟨pub.capacity, pub.firstRowTags, ?_, ?_,
    pub.siblings, pub.opening⟩
  · intro j hj
    exact (column_affine_digest R w hliteral wallet i j hj
      (claimed j) (ports j hj)).1
  · intro j hj
    exact (column_affine_digest R w hliteral wallet i j hj
      (claimed j) (ports j hj)).2

/-- An actual extracted two-field assignment supplies the binary literal
used at every selected private column. No semantic affine or digest check is
assumed: both are derived from finite source and SHA fragment certificates. -/
theorem accepted_block_of_extracted
    {A : SwitchChain.Oracle GoldilocksExt4}
    {H : SwitchChain.Oracle GF2_256} {b m B : ℕ}
    (L : AggregateNativeScheme.Branch A b m)
    (R : AggregateNativeScheme.Branch H b m)
    (assignment : AggregationVerified.Assignments A H)
    (hrel : ((), assignment) ∈ AggregationVerified.relation
      (AggregateNativeScheme.pair L R))
    (wallets : Fin B → Wallet) (cap : ℕ) (sys : SystemMeta)
    (params : ByteArray) (statements : Fin B → ByteArray)
    (claims : Fin B → Fin 34 → Digest 32)
    (paths : Fin B → List (Digest 32))
    (replay : ∀ lane, publicReplay (wallets lane).completion cap sys params
      (statements lane))
    (pub : ∀ lane i,
      loadH (wallets lane).completion cap sys params (statements lane)
        (wallets lane).binary = some i →
      PublicChecks (wallets lane) cap i (claims lane) (paths lane))
    (ports : ∀ lane i,
      (hload : loadH (wallets lane).completion cap sys params (statements lane)
        (wallets lane).binary = some i) →
      ∀ j : Fin 34, (hj : j.val < (wallets lane).hidden) →
      ColumnPort R (GKRClaims.assignment assignment.2)
        (wallets lane) i j (claims lane j)) :
    PairedWalletReplay.accepts
      (aProgram cap sys (SignedPaymentReductions.concrete params sys))
      (hProgram cap sys (SignedPaymentReductions.concrete params sys))
      (joint sys) (fun _ => ()) statements
      (fun lane => (wallets lane).completion.wire (wallets lane).completion.fresh) := by
  have hliteral := binary_literal_of_extracted_relation L R assignment hrel
  exact SignedPaymentPrivateColumnBlock.accepted_block wallets cap sys params
    statements claims paths replay (fun lane i hload =>
      checks_of_literal R (GKRClaims.assignment assignment.2) hliteral
        (wallets lane) cap i (claims lane) (paths lane)
        (pub lane i hload) (ports lane i hload))

end GordieHowe.Folding.SignedPaymentPrivateColumnSource
