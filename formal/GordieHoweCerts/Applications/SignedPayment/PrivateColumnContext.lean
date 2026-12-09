-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.Release
public import GordieHowe.ProofSystem.Folding.AggregateNativeScheme

@[expose] public section

/-! The measured standalone verifier hashes the signed-payment system and
ordered statements, then hashes that pin with the disclosed aggregate prefix.
Its outer transcript commits this context, the compiled program and the
ordered statements before the two field challenges. -/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnContext

open GordieHowe.QROM GordieHowe.SPBCS
open V2WalletWireSystem V2WalletWireNativeTranscript

structure Public (B : ℕ) where
  statements : Fin B → Fin 1344 → Byte
  disclosed : ByteArray
  programPin : Digest 32

def walletPin {B : ℕ} (p : Public B) (sys : SystemMeta) : Digest 32 :=
  V2WalletHash.SHA256.digest (ascii "GH/signed-payment/issued-block/research-network/v1" ++
    List.ofFn sys.systemDigest ++ Enc.le64 B ++ (List.ofFn (fun j => List.ofFn (p.statements j))).flatten)

def walletContext {B : ℕ} (p : Public B) (sys : SystemMeta) : Digest 32 :=
  V2WalletHash.SHA256.digest (ascii "GH/issued-signed-wallet/private-leaves/v1" ++
    List.ofFn (walletPin p sys) ++ p.disclosed.data.toList.map UInt8.toFin)

def inputs {B : ℕ} (p : Public B) : V2IssuedPublic.Public B where
  statements j := ⟨List.ofFn (p.statements j), by rw [List.length_ofFn]; decide⟩
  outerPin := p.programPin
  identities := none
  lengths := none

def header {B m : ℕ} (p : Public B) (sys : SystemMeta) (fits : m * 256 < 2^32) :
    AggregationContext.Block B :=
  { V2IssuedPublic.header (inputs p) sys fits with walletPin := walletContext p sys }

set_option maxRecDepth 8192 in
theorem statement_bytes {B : ℕ} (p : Public B) (j : Fin B) :
    (V2IssuedPublic.statements (inputs p) j).data.toList.map UInt8.toFin =
      List.ofFn (p.statements j) :=
  V2IssuedPublic.statement_bytes (inputs p) j

/-- Native wire zero denotes the field unit. All other in-range wire
numbers index the extracted row-major, sixteen-lane message. -/
def valuation {k : ℕ} (w : GKRClaims.Coordinate k → GF2_256) : ℕ → GF2_256
  | 0 => 1
  | n+1 => if h : n < k * 16 then w (finProdFinEquiv.symm ⟨n, h⟩) else 0

theorem valuation_coordinate {k : ℕ} (w : GKRClaims.Coordinate k → GF2_256)
    (q : Fin k) (lane : Fin 16) :
    valuation w (1 + 16 * q.val + lane.val) = w (q, lane) := by
  have h : 1 + 16 * q.val + lane.val = (finProdFinEquiv (q, lane)).val + 1 := by
    change 1 + 16 * q.val + lane.val = lane.val + 16 * q.val + 1
    omega
  rw [h]
  simp only [valuation, (finProdFinEquiv (q, lane)).isLt, ↓reduceDIte,
    Fin.eta, Equiv.symm_apply_apply]

end GordieHowe.Folding.SignedPaymentPrivateColumnContext
