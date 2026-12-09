-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletHash
public import GordieHowe.Applications.Keccak.Gadgets.WordAbsorb
public import GordieHowe.ProofSystem.Folding.V2EvaluationTranscript

@[expose] public section

/-!
# Checking a wallet challenge stream with the GH sponge gadget

The same key and seed bytes drive the native cSHAKE sampler and the
packed Keccak constraints. A change in the point's byte grant only
changes how many output bytes are exposed.
-/

namespace GordieHowe.Folding.V2WalletXofCircuit

open QROM Bits Keccak Shake256 KeccakSponge KeccakBatch KeccakTrace PackedClaim
open V2WalletHash

def spec : SpongeSpec := ⟨136, 4, by decide, by decide, by decide, by decide⟩

theorem xof_byte {kS m : ℕ} (key : Digest 32) (salt : FiatShamirSalt kS) (i : Fin m) :
    xofFin spec.xof ((payload key salt).map UInt8.toNat) m i = (fsXof key salt i).val := by
  have roundtrip : Nat.toUInt8 ∘ UInt8.toNat = id := by funext u; exact UInt8.ofNat_toNat
  have hbytes : ((payload key salt).map UInt8.toNat).map Nat.toUInt8 = payload key salt := by
    rw [List.map_map, roundtrip, List.map_id]
  change ((keccakSponge 136 4 _ m).map UInt8.toNat).getD i.val 0 = _
  rw [hbytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    rw [List.length_map, keccakSponge_length (by decide)]; exact i.isLt), Option.getD_some,
    List.getElem_map]
  rfl

theorem fsXof_prefix {kS m m' : ℕ} (key : Digest 32) (salt : FiatShamirSalt kS)
    (h : m ≤ m') (i : Fin m) : fsXof key salt i = fsXof key salt (Fin.castLE h i) := by
  apply Fin.ext
  rw [← xof_byte, ← xof_byte]
  change xofFin (spongeXof 136 4) _ _ _ = xofFin (spongeXof 136 4) _ _ _
  rw [xofFin_spongeXof_eq_getElem! (by decide), xofFin_spongeXof_eq_getElem! (by decide)]
  exact congrArg UInt8.toNat (squeezeXof_prefix _ (by decide) i.isLt h)

/-- The bounded opening reader first requests its largest grant and then
truncates it. It obtains exactly the ordinary, shorter native stream. -/
theorem trim_oracle {kN kS cap extra grant : ℕ} :
    V2EvaluationTranscript.trim (grant := grant) (oracle (kN := kN) (kS := kS) (cap := cap))
      = oracle (extra := extra) := by
  funext q
  cases q with
  | leaf | node | transcript => rfl
  | xof key salt =>
    apply Out.ext
    · funext i
      exact (fsXof_prefix key salt (by omega : 32+extra ≤ 32+(extra+grant)) (Fin.castAdd extra i)).symm
    · funext i
      exact (fsXof_prefix key salt (by omega : 32+extra ≤ 32+(extra+grant)) (Fin.natAdd 32 i)).symm

variable {K : Type} [Field K] [DecidableEq K] [CharP K 2]

/-- For a literal input byte string, the input wires have exactly the bit
values used by the native hash function. -/
def wireBytes (s : List UInt8) (i : Fin s.length) : BitWires K 8 :=
  fun j => constBit (s.get i).toNat j

omit [DecidableEq K] [CharP K 2] in
theorem wireBytes_bool (s : List UInt8) (i : Fin s.length) : AllBool (wireBytes (K := K) s i) :=
  fun _ => constBit_bool _ _

omit [CharP K 2] in
theorem wireBytes_read (s : List UInt8) :
    inputBytes (wireBytes (K := K) s) = s.map UInt8.toNat := by
  apply List.ext_getElem
  · simp [inputBytes]
  · intro i hi hi'
    have hiS : i < s.length := by simpa using hi'
    simp only [inputBytes, List.getElem_ofFn, List.getElem_map]
    change natOfBits (fun j : Fin 8 => constBit (K := K) s[i].toNat j) = _
    rw [natOfBits_constBit]
    exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)

/-- Every squeezed byte of an accepted GH packed sponge equals the
corresponding byte of the point sampled by the wallet. This includes
squeezes across any number of 136-byte boundaries. -/
theorem checked_byte {np a kS m : ℕ} (key : Digest 32) (salt : FiatShamirSalt kS)
    {B : PackedBasis K 4} {sh : Shape np a}
    (c : Call spec sh (payload key salt).length m)
    {start fin : Fin np → State K} {hook out : Fin np → Fin 5 → Fin 5 → Fin 4 → K}
    (hH : Holds sh start fin) (hb : ∀ p x y, AllBool (start p x y))
    (hd : ∀ p x y z, start p x y z = decode B (hook p x y (zChunk z)) (zBit z))
    (hf : ∀ p x y z, fin p x y z = decode B (out p x y (zChunk z)) (zBit z))
    (ha : WordAbsorb B c hook out (wireBytes (payload key salt))) (i : Fin m) :
    natOfBits (squeezeOut (sp := spec) (fun j => fin (c.perm j)) i) = (fsXof key salt i).val := by
  rw [← xof_byte, ← wireBytes_read (K := K)]
  exact wordAbsorb_sound hH hb hd hf (wireBytes_bool _) ha i

end GordieHowe.Folding.V2WalletXofCircuit
