-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.IssuedAggregationKnowledge
public import GordieHowe.ProofSystem.Folding.AggregationContext

@[expose] public section

/-!
# Public inputs of the V2 signed-payment aggregate

The label and the verifier use the same ordered statement bytes. Optional
published packet identifiers and lengths constrain the recovered bytes.
The wallet pin binds both field circuit identifiers and the system digest.
-/

namespace GordieHowe.Folding.V2IssuedPublic

open SPBCS QROM IssuedWalletProof VerifierReplay V2WalletWireNativeTranscript
  V2SignedOpeningPair V2IssuedAggregation

structure Public (B : ℕ) where
  outerPin : Digest 32
  statements : Fin B → WalletBlockBytes.Packet
  identities : Option (Fin B → Digest 32)
  lengths : Option (Fin B → Fin (2^64))

variable {B m : ℕ} (p : Public B)

def statements (i : Fin B) : ByteArray := ⟨((p.statements i).val.map UInt8.ofFin).toArray⟩

theorem statement_bytes (i : Fin B) :
    (statements p i).data.toList.map UInt8.toFin = (p.statements i).val := by
  have h : UInt8.toFin ∘ UInt8.ofFin = id := funext fun _ => rfl
  simp [statements,List.map_map,h]

def walletPin (sys : SystemMeta) : Digest 32 := V2WalletHash.SHA256.digest
  (List.ofFn sys.aCircuitId ++ List.ofFn sys.hCircuitId ++ List.ofFn sys.systemDigest)

def header (sys : SystemMeta) (fits : m*256 < 2^32) : AggregationContext.Block B where
  version := .v2
  walletPin := walletPin sys
  outerPin := p.outerPin
  capacity := ⟨m*32,by omega⟩
  statements := p.statements
  identities := p.identities
  oddRoot := fun _ => 0
  binaryRoot := fun _ => 0

def published (ps : ProofBytes B) : Prop :=
  (∀ ids, p.identities = some ids → ∀ i,
    V2WalletHash.SHA256.digest ((ps i).data.toList.map UInt8.toFin) = ids i) ∧
  (∀ n, p.lengths = some n → ∀ i, (ps i).size = (n i).val)

def allow (cap : ℕ) (sys : SystemMeta) (D : Reductions) (ps : ProofBytes B) : Prop :=
  sealedPackets cap sys D (statements p) ps ∧ published p ps

def payment (cap : ℕ) (sys : SystemMeta) (D : Reductions) : Set (Unit × Option (ProofBytes B)) :=
  {v | ∃ ps, v.2 = some ps ∧ published p ps ∧
    PairedWalletReplay.accepts (aProgram cap sys D) (hProgram cap sys D)
      (joint sys) (fun _ => ()) (statements p) ps}

theorem accepted (cap : ℕ) (sys : SystemMeta) (D : Reductions) (ps : ProofBytes B) :
    IssuedAggregationGame.Accepted (outerA cap sys D) (outerH cap sys D)
      (fun _ => ()) (statements p) (allow p cap sys D) ps ↔
      published p ps ∧ PairedWalletReplay.accepts (aProgram cap sys D) (hProgram cap sys D)
        (joint sys) (fun _ => ()) (statements p) ps := by
  constructor
  · rintro ⟨⟨hs,pub⟩,fields⟩
    exact ⟨pub,(accepted_iff cap sys D (statements p) ps).mp ⟨hs,fields⟩⟩
  · rintro ⟨pub,hw⟩
    obtain ⟨hs,fields⟩ := (accepted_iff cap sys D (statements p) ps).mpr hw
    exact ⟨⟨hs,pub⟩,fields⟩

end GordieHowe.Folding.V2IssuedPublic
