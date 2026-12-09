-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.WalletBlockReader
public import GordieHowe.ProofSystem.Folding.V2WalletHash
public import GordieHowe.SPBCS.Format.ListCodec

@[expose] public section

/-!
# Binding the aggregation instance before drawing any projection point

The first Fiat--Shamir input includes the wallet version and program pin,
the outer configuration pin, the ordered statements, the packet capacity,
optional exact packet digests, and both field roots in odd/binary order.
The input encoding is injective even for a zero-length block. Digest
equality of distinct inputs is precisely a hash collision.
-/

namespace GordieHowe.Folding.AggregationContext

open QROM SPBCS WalletBlockBytes WalletBlockReader V2WalletHash

inductive Generation where
  | v1 | v2
  deriving DecidableEq

def generationTag : Generation → Digest 1
  | .v1 => fun _ => 1
  | .v2 => fun _ => 2

theorem tag_injective : Function.Injective generationTag := by
  intro x y he
  have h := congrFun he 0
  cases x <;> cases y <;> first | rfl | contradiction

structure Block (B : ℕ) where
  version : Generation
  walletPin : Digest 32
  outerPin : Digest 32
  capacity : Fin (2^64)
  statements : Fin B → Packet
  identities : Option (Fin B → Digest 32)
  oddRoot : Digest 32
  binaryRoot : Digest 32

def packet : Codec Packet where
  ser p := Enc.le64 p.val.length ++ p.val
  parse := parsePacket
  parse_ser := parse_packet
  ser_parse := parse_prefix

abbrev Pins := Digest 1 × Digest 32 × Digest 32
abbrev Identity := Digest 1 × List (Digest 32)
abbrev Fields := Pins × (Digest 8 × List Packet × Identity) × (Digest 32 × Digest 32)

def fieldsCodec : Codec Fields :=
  ((Codec.bstr 1).prod ((Codec.bstr 32).prod (Codec.bstr 32))).prod
    (((Codec.bstr 8).prod ((Codec.list packet).prod
      ((Codec.bstr 1).prod (Codec.list (Codec.bstr 32))))).prod
      ((Codec.bstr 32).prod (Codec.bstr 32)))

def identityFields {B : ℕ} : Option (Fin B → Digest 32) → Identity
  | none => (fun _ => 0, [])
  | some ids => (fun _ => 1, List.ofFn ids)

theorem identity_injective (B : ℕ) : Function.Injective (identityFields (B := B)) := by
  intro a b h
  have ht := congrFun (congrArg Prod.fst h) 0
  cases a <;> cases b
  · rfl
  · exact False.elim (by exact (by decide : (0 : Byte) ≠ 1) ht)
  · exact False.elim (by exact (by decide : (1 : Byte) ≠ 0) ht)
  · exact congrArg some (List.ofFn_injective (congrArg Prod.snd h))

def fields {B : ℕ} (x : Block B) : Fields :=
  ((generationTag x.version, x.walletPin, x.outerPin),
    (lengthDigits 8 x.capacity.val, List.ofFn x.statements, identityFields x.identities),
    (x.oddRoot,x.binaryRoot))

theorem fields_injective (B : ℕ) : Function.Injective (fields (B := B)) := by
  rintro ⟨xv,xw,xo,xc,xs,xi,xa,xh⟩ ⟨yv,yw,yo,yc,ys,yi,ya,yh⟩ he
  obtain ⟨⟨hv,hw,ho⟩,⟨hc,hs,hi⟩,ha,hh⟩ := (by
    simpa only [fields, Prod.mk.injEq] using he :
      (generationTag xv = generationTag yv ∧ xw = yw ∧ xo = yo) ∧
      (lengthDigits 8 xc.val = lengthDigits 8 yc.val ∧ List.ofFn xs = List.ofFn ys ∧
        identityFields xi = identityFields yi) ∧ xa = ya ∧ xh = yh)
  have hcap : xc = yc := Fin.ext (Enc.le64_inj xc.isLt yc.isLt (congrArg List.ofFn hc))
  cases tag_injective hv
  cases hw
  cases ho
  cases hcap
  cases List.ofFn_injective hs
  cases identity_injective B hi
  cases ha
  cases hh
  rfl

def domain : List Byte := TranscriptEncoding.labelBytes
  ("GH-issued-aggregation-v1".toUTF8.data.toList.map fun x => ⟨x.toNat,x.toNat_lt⟩)

def input {B : ℕ} (x : Block B) : List Byte := domain ++ fieldsCodec.ser (fields x)

/-- Public inputs available before either root is supplied. The two digests
are subsequently serialized by the joint commitment write. -/
def prefixBytes {B : ℕ} (x : Block B) : List Byte :=
  let pins := (Codec.bstr 1).prod ((Codec.bstr 32).prod (Codec.bstr 32))
  let body := (Codec.bstr 8).prod ((Codec.list packet).prod
    ((Codec.bstr 1).prod (Codec.list (Codec.bstr 32))))
  domain ++ pins.ser (fields x).1 ++ body.ser (fields x).2.1

theorem prefix_then_roots {B : ℕ} (x : Block B) : prefixBytes x ++
    (Codec.bstr 32).ser x.oddRoot ++ (Codec.bstr 32).ser x.binaryRoot = input x := by
  simp [prefixBytes,input,fieldsCodec,fields,Codec.prod,List.append_assoc]

theorem input_injective (B : ℕ) : Function.Injective (input (B := B)) :=
  fun _ _ h => fields_injective B (fieldsCodec.ser_injective (List.append_cancel_left h))

def digest {B : ℕ} (x : Block B) : Digest 32 := SHA256.digest (input x)

theorem collision_of_distinct {B : ℕ} {x y : Block B} (ne : x ≠ y) (h : digest x = digest y) :
    input x ≠ input y ∧ SHA256.digest (input x) = SHA256.digest (input y) :=
  ⟨fun e => ne (input_injective B e),h⟩

end GordieHowe.Folding.AggregationContext
