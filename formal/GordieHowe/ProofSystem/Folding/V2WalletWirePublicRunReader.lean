-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePublicControls

@[expose] public section

/-! Byte-consumption facts for the native alternating run parser. -/

namespace GordieHowe.Folding.V2WalletWirePublicRunReader

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.Folding.V2WalletWire
open V2WalletWirePublicControls V2WalletWirePublicLayout
open V2ResponseReplay

abbrev Byte := GordieHowe.QROM.Byte

theorem readElements_drop {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (subfield : Bool) (n : ℕ) (bytes tail : List Byte)
    (xs : List K)
    (h : readElements FB SB subfield n bytes = some (xs, tail)) :
    tail = bytes.drop ((if subfield then sb else fb) * n) := by
  induction n generalizing bytes xs subfield with
  | zero =>
      simp only [readElements, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp
  | succ n ih =>
      cases subfield with
      | false =>
          simp [readElements, Option.bind_eq_some_iff] at h
          rcases h with ⟨a, b, htake, x, _, _, ys, hrec, _⟩
          have hsrc := Enc.eq_of_takeFin htake
          have htail := ih false b ys hrec
          simp only [Bool.false_eq_true, ite_false] at htail ⊢
          rw [htail, hsrc]
          simp [Nat.mul_succ, List.drop_append, List.length_ofFn]
      | true =>
          simp [readElements, Option.bind_eq_some_iff] at h
          rcases h with ⟨a, b, htake, x, _, ys, hrec, _⟩
          have hsrc := Enc.eq_of_takeFin htake
          have htail := ih true b ys hrec
          simp only [ite_true] at htail ⊢
          rw [htail, hsrc]
          simp [Nat.mul_succ, List.drop_append, List.length_ofFn]

theorem codec_tail {A : Type} (C : Codec A) (n : ℕ)
    (hn : ∀ a, (C.ser a).length = n)
    (bytes tail : List Byte) (a : A)
    (h : C.parse bytes = some (a, tail)) :
    tail = bytes.drop n := by
  rw [C.ser_parse h]
  simp [hn a]

theorem rawFieldArray_bytes {K : Type} [Field K] [DecidableEq K]
    {fb : ℕ} (FB : Codec.FieldBytes K fb) (n : ℕ)
    (x : Fin n → K) :
    ((rawFieldArray FB n).ser x).length = n * fb := by
  simp [rawFieldArray, Codec.mapPartial, Codec.framed]

theorem responseCodec_bytes {K : Type} [Field K] [DecidableEq K]
    {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (block polyS nk : ℕ) (x : Responses K block polyS nk) :
    ((responseCodec FB block polyS nk).ser x).length =
      fb * (block + polyS + (1 + 2 * nk + block)) := by
  simp [responseCodec, Codec.prod, rawFieldArray_bytes]
  ring

theorem readResponses_tail {K : Type} [Field K] [DecidableEq K]
    {fb : ℕ} (FB : Codec.FieldBytes K fb) (L : Layout)
    (proof : ByteArray) (r : Responses K L.block L.polyS L.nk)
    (tail : List Byte)
    (h : readResponses FB L proof = some (r, tail)) :
    tail = (proof.data.toList.map UInt8.toFin).drop
      (L.before + fb * (L.block + L.polyS + (1 + 2 * L.nk + L.block))) := by
  simp [readResponses, Option.bind_eq_some_iff] at h
  rcases h with ⟨a, b, htake, hcodec⟩
  have htail := codec_tail (responseCodec FB L.block L.polyS L.nk)
    (fb * (L.block + L.polyS + (1 + 2 * L.nk + L.block)))
    (fun x => responseCodec_bytes FB L.block L.polyS L.nk x)
    b tail r hcodec
  have hsrc := Enc.eq_of_takeFin htake
  rw [htail, hsrc]
  simp [List.drop_append, List.length_ofFn, Nat.add_comm, Nat.add_left_comm]

inductive RunPlan : ℕ → List (Fin (2^32)) → Prop where
  | done : RunPlan 0 []
  | step (remaining : ℕ) (r : Fin (2^32)) (rs : List (Fin (2^32)))
      (hpositive : 0 < remaining) (hle : r.val ≤ remaining)
      (next : RunPlan (remaining - r.val) rs) :
      RunPlan remaining (r :: rs)

theorem seed41_a_plan : RunPlan 1470 seed41Controls.aRuns := by
  change RunPlan 1470 [49, 49, 1372]
  apply RunPlan.step 1470 49 [49, 1372] (by decide +kernel) (by decide +kernel)
  apply RunPlan.step 1421 49 [1372] (by decide +kernel) (by decide +kernel)
  apply RunPlan.step 1372 1372 [] (by decide +kernel) (by decide +kernel)
  exact RunPlan.done

theorem seed41_h_plan : RunPlan 1836 seed41Controls.hRuns := by
  change RunPlan 1836 [34, 34, 1768]
  apply RunPlan.step 1836 34 [34, 1768] (by decide +kernel) (by decide +kernel)
  apply RunPlan.step 1802 34 [1768] (by decide +kernel) (by decide +kernel)
  apply RunPlan.step 1768 1768 [] (by decide +kernel) (by decide +kernel)
  exact RunPlan.done

theorem readRuns_plan {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (maxRun fuel remaining base : ℕ) (flag first : Bool) (prev : ℕ)
    (runs : List (Fin (2^32))) (packet : List Byte)
    (xs : List K) (tail : List Byte)
    (hplan : RunPlan remaining runs)
    (hreads : ∀ q ∈ runHeaders fb sb base flag runs,
      readU32 (packet.drop q.1) = some (q.2.val, packet.drop (q.1 + 4)))
    (hparse : readRuns FB SB maxRun fuel remaining flag first prev
      (packet.drop base) = some (xs, tail)) :
    tail = packet.drop (runEnd fb sb base flag runs) := by
  induction hplan generalizing fuel base flag first prev xs tail with
  | done =>
      simp [readRuns, runEnd] at hparse ⊢
      exact hparse.2.symm
  | step rem r rs hpositive hle next ih =>
      have hhead : readU32 (packet.drop base) =
          some (r.val, packet.drop (base + 4)) := by
        apply hreads (base, r)
        cases flag <;> simp [runHeaders]
      cases fuel with
      | zero =>
          cases rem with
          | zero => omega
          | succ rem' => simp [readRuns] at hparse
      | succ fuel =>
          cases rem with
          | zero => omega
          | succ rem' =>
              simp [readRuns, hhead, Option.bind_eq_some_iff] at hparse
              rcases hparse with ⟨_, a, b, hElems, ys, hRec, _⟩
              let nextBase := base + 4 + (if flag then sb else fb) * r.val
              have hdrop := readElements_drop FB SB flag r.val
                (packet.drop (base + 4)) b a hElems
              have haddr : b = packet.drop nextBase := by
                rw [hdrop, List.drop_drop]
              have hheader : runHeaders fb sb base flag (r :: rs) =
                  (base, r) :: runHeaders fb sb nextBase (!flag) rs := by
                cases flag <;> rfl
              have hend : runEnd fb sb base flag (r :: rs) =
                  runEnd fb sb nextBase (!flag) rs := by
                cases flag <;> rfl
              have htailReads : ∀ q ∈ runHeaders fb sb nextBase (!flag) rs,
                  readU32 (packet.drop q.1) =
                    some (q.2.val, packet.drop (q.1 + 4)) := by
                intro q hq
                apply hreads q
                rw [hheader]
                exact List.mem_cons_of_mem _ hq
              rw [haddr] at hRec
              rw [hend]
              exact ih fuel nextBase (!flag) false r.val ys tail htailReads hRec

/-- The public A controls, if checked against the packet source cells, force
the successful native run reader to arrive at the published sibling header. -/
theorem a_runs_consumed {F : Type} [Field F]
    {J : Type} (FB : Codec.FieldBytes J 16) (SB : SubfieldReader J 8)
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (h : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (hplan : RunPlan 1470 c.aRuns)
    (xs : List J) (tail : List Byte)
    (hparse : readRuns FB SB (2^25 - 1) 1471 1470 false true 0
      ((List.ofFn packet).drop (aRunStart c)) = some (xs, tail)) :
    tail = (List.ofFn packet).drop
      (runEnd 16 8 (aRunStart c) false c.aRuns) := by
  apply readRuns_plan FB SB (2^25 - 1) 1471 1470
    (aRunStart c) false true 0 c.aRuns (List.ofFn packet) xs tail hplan
  · intro q hq
    apply circuit_native_read_mem P c packet hbound a h hpacket q
    simp [controlWords, hq]
  · exact hparse

theorem h_runs_consumed {F : Type} [Field F]
    {J : Type} (FB : Codec.FieldBytes J 16) (SB : SubfieldReader J 2)
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (h : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (hplan : RunPlan 1836 c.hRuns)
    (xs : List J) (tail : List Byte)
    (hparse : readRuns FB SB (2^25 - 1) 1837 1836 false true 0
      ((List.ofFn packet).drop (hRunStart c)) = some (xs, tail)) :
    tail = (List.ofFn packet).drop
      (runEnd 16 2 (hRunStart c) false c.hRuns) := by
  apply readRuns_plan FB SB (2^25 - 1) 1837 1836
    (hRunStart c) false true 0 c.hRuns (List.ofFn packet) xs tail hplan
  · intro q hq
    apply circuit_native_read_mem P c packet hbound a h hpacket q
    simp [controlWords, hq]
  · exact hparse

theorem takeFin_tail (n : ℕ) (bytes tail : List Byte)
    (v : Fin n → Byte)
    (h : Enc.takeFin n bytes = some (v, tail)) :
    tail = bytes.drop n := by
  have hs := Enc.eq_of_takeFin h
  rw [hs]
  simp [List.length_ofFn]

theorem a_sibling_end (c : Controls) (packet : List Byte)
    (v : Fin (c.aSiblings.val * 32) → Byte) (tail : List Byte)
    (h : Enc.takeFin (c.aSiblings.val * 32)
      (packet.drop (runEnd 16 8 (aRunStart c) false c.aRuns + 4)) =
        some (v, tail)) :
    tail = packet.drop c.hStart := by
  rw [takeFin_tail _ _ _ _ h, List.drop_drop]
  congr 1
  have he := aSibling_end c
  omega

theorem h_sibling_end (c : Controls) (packet : List Byte)
    (v : Fin (c.hSiblings.val * 32) → Byte) (tail : List Byte)
    (h : Enc.takeFin (c.hSiblings.val * 32)
      (packet.drop (runEnd 16 2 (hRunStart c) false c.hRuns + 4)) =
        some (v, tail)) :
    tail = packet.drop (c.packetBytes - 32) := by
  rw [takeFin_tail _ _ _ _ h, List.drop_drop]
  congr 1
  have he := hSibling_end c
  omega

theorem parse_components_remainder {J : Type} [Field J] [DecidableEq J]
    {fb sb : ℕ} (FB : Codec.FieldBytes J fb) (SB : SubfieldReader J sb)
    (L : Layout) (proof : ByteArray)
    (p : Parsed J L)
    (h : V2WalletWire.parse FB SB L false proof = some p) :
    ∃ runInput : List Byte, ∃ afterRuns siblingTail : List Byte,
      runInput = (proof.data.toList.map UInt8.toFin).drop
        (L.before + fb * (L.block + L.polyS +
          (1 + 2 * L.nk + L.block)) + L.quad0 * fb +
          L.quad2 * fb + L.nreq * L.saltBytes) ∧
      readRuns FB SB (2^25 - 1) (L.nreq * L.sentRows + 1)
        (L.nreq * L.sentRows) false true 0 runInput =
          some (p.columns, afterRuns) ∧
      readU32 afterRuns = some (p.siblingCount, siblingTail) ∧
      ∃ digest : Fin (p.siblingCount * L.digestBytes) → Byte,
        Enc.takeFin (p.siblingCount * L.digestBytes) siblingTail =
          some (digest, p.remainder) := by
  simp [V2WalletWire.parse, Option.bind_eq_some_iff] at h
  rcases h with ⟨r₀, r₁, b₁, hresp, q₀, b₂, hq₀, q₂, b₃, hq₂,
    nonce, runInput, hnonce, columns, afterRuns, hrun, siblingCount, siblingTail, hsib, _,
    digest, finalTail, hdigest, heq⟩
  rw [← heq]
  refine ⟨runInput, afterRuns, siblingTail, ?_, hrun, hsib, digest, hdigest⟩
  have hb₁ := readResponses_tail FB L proof (r₀, r₁) b₁ hresp
  have hb₂ := codec_tail (rawFieldArray FB L.quad0) (L.quad0 * fb)
    (fun x => rawFieldArray_bytes FB L.quad0 x) b₁ b₂ q₀ hq₀
  have hb₃ := codec_tail (rawFieldArray FB L.quad2) (L.quad2 * fb)
    (fun x => rawFieldArray_bytes FB L.quad2 x) b₂ b₃ q₂ hq₂
  have hb₄ := takeFin_tail (L.nreq * L.saltBytes) b₃ runInput nonce hnonce
  rw [hb₄, hb₃, hb₂, hb₁]
  simp only [List.drop_drop]

def localProof {P : ℕ} (packet : Fin P → Byte) (start : ℕ) : ByteArray :=
  ByteArray.mk ((((List.ofFn packet).drop start).map UInt8.ofFin).toArray)

theorem localProof_bytes {P : ℕ} (packet : Fin P → Byte) (start : ℕ) :
    (localProof packet start).data.toList.map UInt8.toFin =
      (List.ofFn packet).drop start := by
  simp [localProof]
  congr 1

set_option maxRecDepth 4096 in
theorem a_run_parse_base (c : Controls) :
    c.aStart +
      ((V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter
        V2WalletWireSigned.aLayout).before +
      16 * ((V2WalletWireSigned.aLayout.block +
        V2WalletWireSigned.aLayout.polyS) +
        (1 + 2 * V2WalletWireSigned.aLayout.nk +
          V2WalletWireSigned.aLayout.block)) +
      V2WalletWireSigned.aLayout.quad0 * 16 +
      V2WalletWireSigned.aLayout.quad2 * 16 +
      V2WalletWireSigned.aLayout.nreq *
        V2WalletWireSigned.aLayout.saltBytes) = aRunStart c := by
  norm_num [aRunStart, V2WalletWireSigned.aOuter,
    V2WalletWireSigned.aLayout, V2WalletWireOuter.componentLayout,
    V2WalletWireOuter.before, V2WalletWireOuter.rootOffset,
    V2WalletWireOuter.preludeFields, V2WalletWireOuter.sumcheckFields]

set_option maxRecDepth 4096 in
theorem h_run_parse_base (c : Controls) :
    c.hStart +
      ((V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout).before +
      16 * ((V2WalletWireSigned.hLayout.block +
        V2WalletWireSigned.hLayout.polyS) +
        (1 + 2 * V2WalletWireSigned.hLayout.nk +
          V2WalletWireSigned.hLayout.block)) +
      V2WalletWireSigned.hLayout.quad0 * 16 +
      V2WalletWireSigned.hLayout.quad2 * 16 +
      V2WalletWireSigned.hLayout.nreq *
        V2WalletWireSigned.hLayout.saltBytes) = hRunStart c := by
  norm_num [hRunStart, V2WalletWireSigned.hOuter,
    V2WalletWireSigned.hLayout, V2WalletWireOuter.componentLayout,
    V2WalletWireOuter.before, V2WalletWireOuter.rootOffset,
    V2WalletWireOuter.preludeFields, V2WalletWireOuter.sumcheckFields]

set_option maxRecDepth 4096 in
theorem a_parse_remainder {F : Type} [Field F]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (hcircuit : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (hplan : RunPlan 1470 c.aRuns)
    (p : Parsed GoldilocksExt2
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter
        V2WalletWireSigned.aLayout))
    (hparse : V2WalletWire.parse Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter
        V2WalletWireSigned.aLayout) false
      (localProof packet c.aStart) = some p) :
    p.remainder = (List.ofFn packet).drop c.hStart := by
  let L := V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter
    V2WalletWireSigned.aLayout
  rcases parse_components_remainder Codec.FieldBytes.goldilocksExt2
    V2WalletWireFields.goldilocks2 L (localProof packet c.aStart) p hparse with
    ⟨runInput, afterRuns, siblingTail, hinput, hrun, hsib, digest, hdigest⟩
  have hrunInput : runInput = (List.ofFn packet).drop (aRunStart c) := by
    rw [localProof_bytes, List.drop_drop] at hinput
    have hOff : L.before + 16 * (L.block + L.polyS +
        (1 + 2 * L.nk + L.block)) + L.quad0 * 16 +
        L.quad2 * 16 + L.nreq * L.saltBytes = 26608 := by
      decide +kernel
    rw [hOff] at hinput
    have hbase : c.aStart + 26608 = aRunStart c := by
      norm_num [aRunStart, Controls.aStart]
    rw [hbase] at hinput
    exact hinput
  rw [hrunInput] at hrun
  have hrunTail := a_runs_consumed Codec.FieldBytes.goldilocksExt2
    V2WalletWireFields.goldilocks2 P c packet hbound a hcircuit hpacket
    hplan p.columns afterRuns hrun
  let q := (runEnd 16 8 (aRunStart c) false c.aRuns, c.aSiblings)
  have hq : q ∈ controlWords c := by
    simp [q, controlWords]
  have hread := circuit_native_read_mem P c packet hbound a hcircuit
    hpacket q hq
  rw [hrunTail] at hsib
  have hpair := Option.some.inj (hsib.symm.trans hread)
  have hcount : p.siblingCount = c.aSiblings.val := (Prod.mk.inj hpair).1
  have htail : siblingTail = (List.ofFn packet).drop (q.1 + 4) :=
    (Prod.mk.inj hpair).2
  have htailDigest := takeFin_tail (p.siblingCount * L.digestBytes)
    siblingTail p.remainder digest hdigest
  rw [htailDigest, htail, List.drop_drop]
  have hs : L.digestBytes = 32 := by decide +kernel
  rw [hs, hcount]
  congr 1
  have he := aSibling_end c
  simp only [q] at *
  omega

set_option maxRecDepth 4096 in
theorem h_parse_remainder {F : Type} [Field F]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (hcircuit : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (hplan : RunPlan 1836 c.hRuns)
    (p : Parsed GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout))
    (hparse : V2WalletWire.parse Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) false
      (localProof packet c.hStart) = some p) :
    p.remainder = (List.ofFn packet).drop (c.packetBytes - 32) := by
  let L := V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
    V2WalletWireSigned.hLayout
  rcases parse_components_remainder Codec.FieldBytes.gf2_128
    V2WalletWireSigned.nativeBinaryReader L (localProof packet c.hStart) p hparse with
    ⟨runInput, afterRuns, siblingTail, hinput, hrun, hsib, digest, hdigest⟩
  have hrunInput : runInput = (List.ofFn packet).drop (hRunStart c) := by
    rw [localProof_bytes, List.drop_drop] at hinput
    have hOff : L.before + 16 * (L.block + L.polyS +
        (1 + 2 * L.nk + L.block)) + L.quad0 * 16 +
        L.quad2 * 16 + L.nreq * L.saltBytes = 30672 := by
      decide +kernel
    rw [hOff] at hinput
    have hbase : c.hStart + 30672 = hRunStart c := by
      norm_num [hRunStart]
    rw [hbase] at hinput
    exact hinput
  rw [hrunInput] at hrun
  have hrunTail := h_runs_consumed Codec.FieldBytes.gf2_128
    V2WalletWireSigned.nativeBinaryReader P c packet hbound a hcircuit hpacket
    hplan p.columns afterRuns hrun
  let q := (runEnd 16 2 (hRunStart c) false c.hRuns, c.hSiblings)
  have hq : q ∈ controlWords c := by
    simp [q, controlWords]
  have hread := circuit_native_read_mem P c packet hbound a hcircuit
    hpacket q hq
  rw [hrunTail] at hsib
  have hpair := Option.some.inj (hsib.symm.trans hread)
  have hcount : p.siblingCount = c.hSiblings.val := (Prod.mk.inj hpair).1
  have htail : siblingTail = (List.ofFn packet).drop (q.1 + 4) :=
    (Prod.mk.inj hpair).2
  have htailDigest := takeFin_tail (p.siblingCount * L.digestBytes)
    siblingTail p.remainder digest hdigest
  rw [htailDigest, htail, List.drop_drop]
  have hs : L.digestBytes = 32 := by decide +kernel
  rw [hs, hcount]
  congr 1
  have he := hSibling_end c
  simp only [q] at *
  omega

theorem componentReader_parse {J : Type} [Field J] [DecidableEq J]
    {fb sb : ℕ} (FB : Codec.FieldBytes J fb) (SB : SubfieldReader J sb)
    (S : V2WalletWireOuter.OuterShape) (L : Layout)
    (bytes rest : List Byte)
    (h : V2WalletWireOuter.componentReader FB SB S L false bytes = some rest) :
    ∃ p : Parsed J (V2WalletWireOuter.componentLayout fb S L),
      V2WalletWire.parse FB SB (V2WalletWireOuter.componentLayout fb S L)
        false (ByteArray.mk ((bytes.map UInt8.ofFin).toArray)) = some p ∧
      p.remainder = rest := by
  simp [V2WalletWireOuter.componentReader, V2WalletWireOuter.parseOuter,
    Option.bind_eq_some_iff] at h
  rcases h with ⟨_, p, ⟨_, hwith⟩, hrest⟩
  simp [parseWithPrefix, Option.bind_eq_some_iff] at hwith
  exact ⟨p, hwith.1, hrest⟩

theorem native_signed_readers (proof : ByteArray)
    (packet : V2WalletWireSystem.Packet 32)
    (h : V2WalletWireSigned.readNativeSignedProof proof = some packet) :
    ∃ aStart hStart : List Byte,
      aStart = (proof.data.toList.map UInt8.toFin).drop 1328 ∧
      V2WalletWireOuter.componentReader Codec.FieldBytes.goldilocksExt2
        V2WalletWireFields.goldilocks2 V2WalletWireSigned.aOuter
        V2WalletWireSigned.aLayout false aStart = some hStart ∧
      ∃ sealStart,
        V2WalletWireOuter.componentReader Codec.FieldBytes.gf2_128
          V2WalletWireSigned.nativeBinaryReader V2WalletWireSigned.hOuter
          V2WalletWireSigned.hLayout false hStart = some sealStart ∧
        packet.domains =
          [aStart.take (aStart.length - hStart.length),
           hStart.take (hStart.length - sealStart.length)] ∧
        sealStart.length = 32 := by
  simp [V2WalletWireSigned.readNativeSignedProof, V2WalletWireSystem.readPacket,
    Option.bind_eq_some_iff] at h
  rcases h with ⟨seed, afterSeed, hseed, afterMessages, hphase, hpart,
    sections, afterSections, hsections, sealVal, hseal, _, hpacketEq⟩
  simp [V2WalletWireSystem.readSections, Option.bind_eq_some_iff] at hsections
  rcases hsections with ⟨hStart, hA, _, hH, hsectionsEq⟩
  have hphaseLen := V2WalletWirePublicLayout.readPhaseMessages_length
    afterSeed afterMessages hphase
  have htake : afterSeed.length - afterMessages.length = 1296 := by omega
  rw [htake] at hpart
  have hafter : afterMessages = afterSeed.drop 1296 := by
    have hp : afterSeed.take 1296 ++ afterMessages =
        afterSeed.take 1296 ++ afterSeed.drop 1296 := by
      rw [List.take_append_drop]
      exact hpart
    exact List.append_cancel_left hp
  have hseedTail := takeFin_tail 32
    (proof.data.toList.map UInt8.toFin) afterSeed seed hseed
  rw [hseedTail, List.drop_drop] at hafter
  refine ⟨afterMessages, hStart, ?_, hA, afterSections, hH.1, ?_, ?_⟩
  · simpa only [Nat.reduceAdd] using hafter
  · rw [← hpacketEq]
    exact hsectionsEq.symm
  · have hs := Enc.eq_of_takeFin hseal
    have hlen := congrArg List.length hs
    simpa using hlen

/-- The actual accepted signed-V2 parser follows the checked public control
layout from its first fixed domain byte through the final seal. -/
theorem native_signed_public_layout {F : Type} [Field F]
    (P : ℕ) [NeZero P] (c : Controls) (packetBytes : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (hcircuit : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packetBytes z)
    (haPlan : RunPlan 1470 c.aRuns)
    (hhPlan : RunPlan 1836 c.hRuns)
    (proof : ByteArray) (packet : V2WalletWireSystem.Packet 32)
    (hbytes : List.ofFn packetBytes = proof.data.toList.map UInt8.toFin)
    (hparse : V2WalletWireSigned.readNativeSignedProof proof = some packet) :
    ∃ hStart sealStart : List Byte,
      hStart = (List.ofFn packetBytes).drop c.hStart ∧
      sealStart = (List.ofFn packetBytes).drop (c.packetBytes - 32) ∧
      packet.domains =
        [((List.ofFn packetBytes).drop c.aStart).take
          (((List.ofFn packetBytes).drop c.aStart).length - hStart.length),
         hStart.take (hStart.length - sealStart.length)] ∧
      sealStart.length = 32 := by
  rcases native_signed_readers proof packet hparse with
    ⟨aStart, hStart, hAStart, hA, sealStart, hH, hDom, hSealLen⟩
  have hAStart' : aStart = (List.ofFn packetBytes).drop c.aStart := by
    rw [hbytes]
    simpa only [Controls.aStart] using hAStart
  obtain ⟨pA, hpA, hArem⟩ := componentReader_parse
    Codec.FieldBytes.goldilocksExt2 V2WalletWireFields.goldilocks2
    V2WalletWireSigned.aOuter V2WalletWireSigned.aLayout aStart hStart hA
  have hpA' : V2WalletWire.parse Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter
        V2WalletWireSigned.aLayout) false
      (localProof packetBytes c.aStart) = some pA := by
    simpa only [localProof, hAStart'] using hpA
  have hAend := a_parse_remainder P c packetBytes hbound a hcircuit
    hpacket haPlan pA hpA'
  have hStartEq : hStart = (List.ofFn packetBytes).drop c.hStart := by
    rw [← hArem]
    exact hAend
  obtain ⟨pH, hpH, hHrem⟩ := componentReader_parse
    Codec.FieldBytes.gf2_128 V2WalletWireSigned.nativeBinaryReader
    V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout hStart sealStart hH
  have hpH' : V2WalletWire.parse Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) false
      (localProof packetBytes c.hStart) = some pH := by
    simpa only [localProof, hStartEq] using hpH
  have hHend := h_parse_remainder P c packetBytes hbound a hcircuit
    hpacket hhPlan pH hpH'
  refine ⟨hStart, sealStart, hStartEq, ?_, ?_, hSealLen⟩
  · rw [← hHrem]
    exact hHend
  · rw [hAStart'] at hDom
    exact hDom

theorem native_signed_public_sizes {F : Type} [Field F]
    (P : ℕ) [NeZero P] (c : Controls) (packetBytes : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (hcircuit : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packetBytes z)
    (haPlan : RunPlan 1470 c.aRuns)
    (hhPlan : RunPlan 1836 c.hRuns)
    (proof : ByteArray) (packet : V2WalletWireSystem.Packet 32)
    (hbytes : List.ofFn packetBytes = proof.data.toList.map UInt8.toFin)
    (hparse : V2WalletWireSigned.readNativeSignedProof proof = some packet) :
    P = c.packetBytes ∧
      ∃ aBytes hBytes : List Byte,
        packet.domains = [aBytes, hBytes] ∧
        aBytes.length = c.aDomainBytes ∧
        hBytes.length = c.hDomainBytes := by
  rcases native_signed_public_layout P c packetBytes hbound a hcircuit
    hpacket haPlan hhPlan proof packet hbytes hparse with
    ⟨hStart, sealStart, hStartEq, hSealEq, hDomains, hSealLen⟩
  have hlenSeal : P - (c.packetBytes - 32) = 32 := by
    rw [hSealEq] at hSealLen
    simpa only [List.length_drop, List.length_ofFn] using hSealLen
  have hP : P = c.packetBytes := by
    have hLower : 32 ≤ c.packetBytes := by
      simp only [Controls.packetBytes]
      omega
    omega
  let aBytes := ((List.ofFn packetBytes).drop c.aStart).take
    (((List.ofFn packetBytes).drop c.aStart).length - hStart.length)
  let hBytes := hStart.take (hStart.length - sealStart.length)
  have haLen : aBytes.length = c.aDomainBytes := by
    simp only [aBytes, List.length_take, List.length_drop, List.length_ofFn,
      hStartEq]
    rw [hP]
    simp only [Controls.hStart, Controls.packetBytes, Controls.aStart]
    omega
  have hhLen : hBytes.length = c.hDomainBytes := by
    simp only [hBytes, List.length_take, hStartEq, hSealEq,
      List.length_drop, List.length_ofFn]
    rw [hP]
    simp only [Controls.packetBytes]
    omega
  exact ⟨hP, aBytes, hBytes, hDomains, haLen, hhLen⟩

/-- This is the fixed-address bridge used by the non-ZK outer verifier:
public u32 metadata is checked against the original committed bytes, and
every accepted native parser has precisely those domain starts. -/
theorem native_signed_domain_starts {F : Type} [Field F]
    (P : ℕ) [NeZero P] (c : Controls) (packetBytes : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (hcircuit : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packetBytes z)
    (haPlan : RunPlan 1470 c.aRuns)
    (hhPlan : RunPlan 1836 c.hRuns)
    (proof : ByteArray) (packet : V2WalletWireSystem.Packet 32)
    (hbytes : List.ofFn packetBytes = proof.data.toList.map UInt8.toFin)
    (hparse : V2WalletWireSigned.readNativeSignedProof proof = some packet) :
    P = c.packetBytes ∧
      ∃ ia : Fin packet.domains.length,
        ∃ ih : Fin packet.domains.length,
          ia.val = 0 ∧ ih.val = 1 ∧
          V2WalletWireBlockPorts.domainStart packet ia = c.aStart ∧
          V2WalletWireBlockPorts.domainStart packet ih = c.hStart := by
  rcases native_signed_public_sizes P c packetBytes hbound a hcircuit hpacket
    haPlan hhPlan proof packet hbytes hparse with
    ⟨hP, aBytes, hBytes, hDom, haLen, hhLen⟩
  have ha : ∃ a, packet.domains[0]? = some a ∧ a.length = c.aDomainBytes := by
    exact ⟨aBytes, by simp [hDom], haLen⟩
  have hh : ∃ h, packet.domains[1]? = some h ∧ h.length = c.hDomainBytes := by
    exact ⟨hBytes, by simp [hDom], hhLen⟩
  exact ⟨hP, V2WalletWirePublicLayout.checked_starts c packet
    (V2WalletWirePublicLayout.signed_phase_length proof packet hparse) ha hh⟩

/-- The packet bytes can be decoded from the committed field cells themselves.
Every control bit is forced to its public value by the circuit; no separate
physical-bit binding is assumed in this variant. -/
theorem native_signed_domain_starts_decoded {F : Type} [Field F]
    [DecidableEq F] (P : ℕ) [NeZero P] (c : Controls)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (hcircuit : (circuit F P c).Holds a)
    (haPlan : RunPlan 1470 c.aRuns)
    (hhPlan : RunPlan 1836 c.hRuns)
    (packet : V2WalletWireSystem.Packet 32)
    (hparse : V2WalletWireSigned.readNativeSignedProof
      (localProof (decodedPacket P a) 0) = some packet) :
    P = c.packetBytes ∧
      ∃ ia : Fin packet.domains.length,
        ∃ ih : Fin packet.domains.length,
          ia.val = 0 ∧ ih.val = 1 ∧
          V2WalletWireBlockPorts.domainStart packet ia = c.aStart ∧
          V2WalletWireBlockPorts.domainStart packet ih = c.hStart := by
  let bytes := decodedPacket P a
  have hwire := decoded_onWire P c a hcircuit
  have hh : (circuit F P c).Holds (packetBits P bytes) :=
    honest_holds P c bytes hwire
  apply native_signed_domain_starts P c bytes hbound
    (packetBits P bytes) hh (fun _ => rfl) haPlan hhPlan
    (localProof bytes 0) packet
  · simp only [localProof_bytes, List.drop_zero]
  · exact hparse

end GordieHowe.Folding.V2WalletWirePublicRunReader
