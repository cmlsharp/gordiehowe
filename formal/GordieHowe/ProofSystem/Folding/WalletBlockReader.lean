-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.WalletBlockBytes

@[expose] public section

/-!
# Recovering the ordered proof packets from a decoded root

The extractor reads the little-endian length of each packet, checks the
available bytes, stops at the public block size and checks every padding
byte. The codec accepts the original packet tuple at every allowed capacity.
-/

namespace GordieHowe.Folding.WalletBlockReader

open QROM SPBCS WalletBlockBytes WalletBitEquality

def packByte (w : Fin 8 → Bool) : Byte :=
  ((BitVec.ofBoolListLE (List.ofFn w)).cast (by simp) : BitVec 8).toFin

theorem read_packByte (w : Fin 8 → Bool) (i : Fin 8) :
    (BitVec.ofFin (w := 8) (packByte w)).getLsbD i.val = w i := by
  simp only [packByte, BitVec.ofFin_toFin, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]
  simp only [List.getElem_ofFn, Option.getD_some]

def bytesOfBits {m : ℕ} (v : Bits m) : Fin (m * 32) → Byte :=
  (Codec.chunks m 32).symm fun j k =>
    packByte fun i => v j (finProdFinEquiv (k,i))

theorem tape_read {m : ℕ} (v : Bits m) : WalletBlockBytes.bitTape (bytesOfBits v) = v := by
  funext j i
  obtain ⟨⟨k,t⟩, rfl⟩ := (finProdFinEquiv (m := 32) (n := 8)).surjective i
  simp only [WalletBlockBytes.bitTape, bytesOfBits, Equiv.symm_apply_apply, Equiv.apply_symm_apply, read_packByte]

theorem read_tape {m : ℕ} (v : Fin (m * 32) → Byte) :
    bytesOfBits (WalletBlockBytes.bitTape v) = v :=
  WalletBlockBytes.bitTape_injective m (tape_read _)

def lengthDigits (w n : ℕ) : Fin w → Byte :=
  fun i => ⟨n / 256 ^ i.val % 256, Nat.mod_lt _ (by decide)⟩

def magnitude {w : ℕ} (v : Fin w → Byte) : ℕ :=
  ∑ i, (v i).val * 256 ^ i.val

theorem read_digits (w n : ℕ) : magnitude (lengthDigits w n) = n % (256^w) := by
  induction w with
  | zero => simp [magnitude, Nat.mod_one]
  | succ w ih =>
    change (∑ i : Fin (w+1), (n / 256^i.val % 256) * 256^i.val) = _
    rw [Fin.sum_univ_castSucc]
    change magnitude (lengthDigits w n) + (n / 256^w % 256) * 256^w = _
    rw [ih, Nat.mod_pow_succ, Nat.mul_comm (n / 256^w % 256)]

def splitPayload (n : ℕ) (hn : n < 2^64) (s : List Byte) : Option (Packet × List Byte) :=
  if h : n ≤ s.length then
    some (⟨s.take n, by rw [List.length_take, Nat.min_eq_left h]; exact hn⟩,s.drop n)
  else none

theorem split_full (p : Packet) (t : List Byte) :
    splitPayload p.val.length p.property (p.val ++ t) = some (p,t) := by
  simp [splitPayload]

theorem split_length {n : ℕ} (hn : n < 2^64) {p : Packet} {s t : List Byte}
    (h : splitPayload n hn s = some (p,t)) : p.val.length = n ∧ s = p.val ++ t := by
  unfold splitPayload at h
  split at h
  next hl =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by simp [hl], (List.take_append_drop _ _).symm⟩
  next => contradiction

def fromHeader (digits : Fin 8 → Byte) (s : List Byte) : Option (Packet × List Byte) :=
  let n := magnitude digits
  if h : n < 2^64 ∧ Enc.le64 n = List.ofFn digits then splitPayload n h.1 s else none

theorem from_honest (p : Packet) (t : List Byte) :
    fromHeader (lengthDigits 8 p.val.length) (p.val ++ t) = some (p,t) := by
  have hn : magnitude (lengthDigits 8 p.val.length) = p.val.length := by
    rw [read_digits, show 256^8 = 2^64 by norm_num, Nat.mod_eq_of_lt p.property]
  unfold fromHeader
  simp only [hn]
  rw [dif_pos ⟨p.property,rfl⟩]
  exact split_full p t

theorem header_prefix {d : Fin 8 → Byte} {s t : List Byte} {p : Packet}
    (h : fromHeader d s = some (p,t)) :
    Enc.le64 p.val.length = List.ofFn d ∧ s = p.val ++ t := by
  dsimp only [fromHeader] at h
  split at h
  next hg =>
    obtain ⟨hn,hs⟩ := split_length hg.1 h
    exact ⟨hn ▸ hg.2,hs⟩
  next => contradiction

def continuePacket (q : (Fin 8 → Byte) × List Byte) : Option (Packet × List Byte) :=
  fromHeader q.1 q.2

def parsePacket (s : List Byte) : Option (Packet × List Byte) :=
  (Enc.takeFin 8 s).bind continuePacket

private theorem consume {α : Type} (f : ((Fin 8 → Byte) × List Byte) → Option α)
    (d : Fin 8 → Byte) (s : List Byte) :
    (Enc.takeFin 8 (List.ofFn d ++ s)).bind f = f (d,s) := by
  rw [Enc.takeFin_append d s]
  rfl

theorem parse_at_header (d : Fin 8 → Byte) (s : List Byte) :
    parsePacket (List.ofFn d ++ s) = fromHeader d s :=
  consume continuePacket d s

theorem parse_packet (p : Packet) (t : List Byte) :
    parsePacket (Enc.le64 p.val.length ++ p.val ++ t) = some (p,t) :=
  (congrArg parsePacket (List.append_assoc (Enc.le64 p.val.length) p.val t)).trans
    ((parse_at_header (lengthDigits 8 p.val.length) (p.val ++ t)).trans (from_honest p t))

theorem parse_prefix {s t : List Byte} {p : Packet} (h : parsePacket s = some (p,t)) :
    s = Enc.le64 p.val.length ++ p.val ++ t := by
  obtain ⟨⟨d,u⟩,hd,hu⟩ := Option.bind_eq_some_iff.mp h
  change fromHeader d u = some (p,t) at hu
  obtain ⟨hn,hs⟩ := header_prefix hu
  rw [Enc.eq_of_takeFin hd,hs,hn,List.append_assoc]


def read : ℕ → List Byte → Option (List Packet × List Byte)
  | 0, s => some ([],s)
  | n+1, s => (parsePacket s).bind fun (p,t) =>
      (read n t).map fun (ps,u) => (p :: ps,u)

theorem read_stream (ps : List Packet) (t : List Byte) :
    read ps.length (stream ps ++ t) = some (ps,t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have he := parse_packet p (stream ps ++ t)
    rw [List.append_assoc] at he
    simp only [List.length_cons,stream, List.append_assoc, read,he,Option.bind_some,ih,
      Option.map_some]

theorem read_sound {n : ℕ} {s u : List Byte} {p : List Packet} (h : read n s = some (p,u)) :
    p.length = n ∧ s = stream p ++ u := by
  induction n generalizing p s u with
  | zero =>
    change some ([],s) = some (p,u) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨⟨a,t⟩,ha,ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ps,r⟩,hp,he⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hlen,hrest⟩ := ih hp
    exact ⟨by simp [hlen], by rw [parse_prefix ha,hrest]; simp [stream,List.append_assoc]⟩

def extract {m : ℕ} (n : ℕ) (v : Bits m) : Option (List Packet) := do
  let (ps, t) ← read n (List.ofFn (bytesOfBits v))
  if t.all (· == 0) then some ps else none

theorem extract_honest {m : ℕ} (ps : List Packet) (cap : (stream ps).length ≤ m * 32) :
    extract ps.length (bitTape (padded m ps cap)) = some ps := by
  simp [extract, read_tape, padded, ofFn_bytesOf, read_stream]

theorem extract_sound {m n : ℕ} {ps : List Packet} {v : Bits m} (h : extract n v = some ps) :
    ps.length = n ∧ ∃ cap : (stream ps).length ≤ m*32, bitTape (padded m ps cap) = v := by
  cases hr : read n (List.ofFn (bytesOfBits v)) with
  | none => simp [extract,hr] at h
  | some z =>
    obtain ⟨q,t⟩ := z
    have hs := read_sound hr
    simp only [extract,hr] at h
    change (if t.all (· == 0) = true then some q else none) = some ps at h
    by_cases ht : t.all (· == 0) = true
    · have he : q = ps := Option.some.inj (by rwa [if_pos ht] at h)
      subst q
      have lb := congrArg List.length hs.2
      simp only [List.length_ofFn, List.length_append] at lb
      have hc : (stream ps).length ≤ m * 32 := by omega
      have tz : t = List.replicate t.length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by simpa using (List.all_eq_true.mp ht) x hx⟩
      refine ⟨hs.1,hc,?_⟩
      rw [← tape_read v]
      apply congrArg bitTape
      apply List.ofFn_injective
      rw [padded, ofFn_bytesOf,hs.2]
      exact congrArg (stream ps ++ ·) (by simpa [show m * 32 - (stream ps).length = t.length by omega] using tz.symm)
    · rw [if_neg ht] at h
      contradiction

end GordieHowe.Folding.WalletBlockReader
