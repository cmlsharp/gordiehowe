-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Keccak.Sponge
public import GordieHowe.SPBCS.Format.Codec
meta import GordieHowe.Applications.Keccak.Sponge
meta import GordieHowe.SPBCS.Format.Codec

@[expose] public section

/-!
# Concrete hash functions of the classical V2 wallet

This is the byte relation an aggregator can compute inside its witness
verifier. The transcript and Merkle roles use FIPS 180-4 SHA-256. The
challenge role uses SP 800-185 cSHAKE256 with the native customization.
An outer random oracle can be chosen independently of these functions.
-/

namespace GordieHowe.Folding.V2WalletHash

open GordieHowe.QROM GordieHowe.SPBCS

namespace SHA256

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def iv : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def constants : Vector UInt32 64 := ⟨#[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
  0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
  0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
  0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
  0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
  0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2], rfl⟩

def rotate (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32-n))

def advance (w : Fin 16 → UInt32) (r : Fin 64) : Fin 16 → UInt32 :=
  let s0 := rotate (w 1) 7 ^^^ rotate (w 1) 18 ^^^ ((w 1) >>> 3)
  let s1 := rotate (w 14) 17 ^^^ rotate (w 14) 19 ^^^ ((w 14) >>> 10)
  Fin.snoc (fun i => w i.succ) (if r.val < 48 then w 0 + s0 + w 9 + s1 else 0)

def round (s : State) (word k : UInt32) : State :=
  let s1 := rotate s.e 6 ^^^ rotate s.e 11 ^^^ rotate s.e 25
  let ch := (s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)
  let t1 := s.h + s1 + ch + k + word
  let s0 := rotate s.a 2 ^^^ rotate s.a 13 ^^^ rotate s.a 22
  let maj := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  ⟨t1 + s0 + maj, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

def compress (s : State) (words : Fin 16 → UInt32) : State :=
  let out := ((List.finRange 64).foldl (fun (p : State × Vector UInt32 16) r =>
    (round p.1 (p.2.get 0) (constants.get r), Vector.ofFn (advance p.2.get r)))
    (s, Vector.ofFn words)).1
  ⟨s.a + out.a, s.b + out.b, s.c + out.c, s.d + out.d,
   s.e + out.e, s.f + out.f, s.g + out.g, s.h + out.h⟩

def pad (msg : List Byte) : List Byte :=
  msg ++ [(128 : Byte)] ++ List.replicate ((119 - msg.length % 64) % 64) (0 : Byte) ++
    (List.finRange 8).map (fun i => Fin.ofNat 256 ((8 * msg.length) >>> (8 * (7-i.val))))

theorem pad_multiple (msg : List Byte) : (pad msg).length % 64 = 0 := by
  simp [pad]
  omega

/-- The padded message has exactly 16 big-endian words per block. -/
def wordAt (p : Array Byte) (block : Fin (p.size / 64)) (i : Fin 16) : UInt32 :=
  let atByte (j : Fin 4) : UInt32 := (p[64*block.val + 4*i.val + j.val]'(by
    have hb := block.isLt; have hi := i.isLt; have hj := j.isLt; omega)).val.toUInt32
  (atByte 0 <<< 24) ||| (atByte 1 <<< 16) ||| (atByte 2 <<< 8) ||| atByte 3

def digest (msg : List Byte) : Digest 32 :=
  let p := (pad msg).toArray
  let s := (List.finRange (p.size / 64)).foldl (fun h b => compress h (wordAt p b)) iv
  let words : Vector UInt32 8 := ⟨#[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h], rfl⟩
  fun i => ((words.get ⟨i.val / 4, by have := i.isLt; omega⟩ >>>
    (8 * (3-i.val%4)).toUInt32).toUInt8).toFin

end SHA256

/-- bytepad(encode_string("") || encode_string(S),136) for the native S.
All three lengths fit a one-byte left_encode payload. -/
def fsLabel : List UInt8 :=
  [76, 111, 110, 103, 102, 101, 108, 108, 111, 119, 45, 70, 83, 45, 88, 79, 70, 45, 118, 49]

#guard fsLabel == "Longfellow-FS-XOF-v1".toUTF8.data.toList

def customization : List UInt8 :=
  let label := fsLabel
  let header : List UInt8 := [1, 136, 1, 0, 1, (8*label.length).toUInt8] ++ label
  header ++ List.replicate (136-header.length) 0

theorem customization_length : customization.length = 136 := by decide +kernel

def payload {kS : ℕ} (key : Digest 32) (salt : FiatShamirSalt kS) : List UInt8 :=
  customization ++ (List.ofFn key ++ List.ofFn salt).map (fun x => x.val.toUInt8)

def fsXof {saltBytes m : ℕ} (key : Digest 32) (salt : FiatShamirSalt saltBytes) : Fin m → Byte :=
  let output := keccakSponge 136 0x04 (payload key salt) m
  fun i => (output[i.val]'(by rw [keccakSponge_length (rate := 136) (by decide)]; exact i.isLt)).toFin

/-- Native leaf and node role bytes are 0x01 and 0x02. Transcript prefixes
already include their first typed write. Only the XOF role consumes the
extra stream bytes of a typed answer. -/
def oracle {kN kS cap extra : ℕ} : Query 32 kN kS cap → Out 32 extra
  | .leaf salt column => ⟨SHA256.digest (1 :: List.ofFn salt ++ column.toList), fun _ => 0⟩
  | .node left right => ⟨SHA256.digest (2 :: List.ofFn left ++ List.ofFn right), fun _ => 0⟩
  | .transcript bytes => ⟨SHA256.digest bytes.toList, fun _ => 0⟩
  | .xof key salt => Out.streamEquiv.symm (fsXof key salt)

theorem oracle_xof_stream {kN kS cap extra : ℕ} (key : Digest 32) (salt : FiatShamirSalt kS) :
    (oracle (kN := kN) (cap := cap) (extra := extra) (.xof key salt)).stream = fsXof key salt := by
  rw [oracle, ← Out.streamEquiv_apply, Equiv.apply_symm_apply]

-- The classical seeded transcript vector from lib/random/transcript_test.cc,
-- including a multi-block SHA input and the first 32 bytes of its cSHAKE.
private def seed : FiatShamirSalt 32 := fun i => Fin.ofNat 256 (160 + i.val)
private def transcriptVector : List Byte :=
  let bstr (x : List Byte) := 0 :: Enc.le64 x.length ++ x
  bstr ("test".toUTF8.data.toList.map UInt8.toFin) ++ bstr (List.ofFn seed) ++
    bstr ((List.range 100).map (Fin.ofNat 256))
private def expectedKey : Vector Byte 32 := ⟨#[
  0x6d,0x34,0x3c,0xa6,0xc0,0xf2,0xed,0x7f,0xb7,0xbd,0xbe,0x05,0x39,0xc7,0xaa,0x2f,
  0x38,0x48,0x6c,0x24,0x80,0x11,0x4f,0x6b,0x95,0x86,0x5b,0x92,0xde,0x07,0x0b,0x1b], rfl⟩
#guard List.ofFn (SHA256.digest transcriptVector) == expectedKey.toList
private def expectedStream : List Byte :=
  [0xf4,0x15,0x1b,0x4d,0x0b,0x09,0x94,0xac,0xc6,0x57,0x0f,0x16,0x3f,0x42,0x34,0xd4,
   0x6a,0x4b,0xa9,0xe4,0x77,0x32,0x0c,0xe1,0x4f,0x21,0x5e,0x6b,0x7e,0xf7,0x7e,0xaf]
#guard List.ofFn (fsXof (m := 32) expectedKey.get seed) == expectedStream

end GordieHowe.Folding.V2WalletHash
