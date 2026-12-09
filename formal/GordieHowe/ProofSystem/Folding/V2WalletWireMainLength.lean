-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript
public import GordieHowe.ProofSystem.Folding.V2WalletCryptoPacket

@[expose] public section

/-! Public byte lengths of the actual signed main transcript prefixes. -/

namespace GordieHowe.Folding.V2WalletWireMainLength

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open V2WalletWireNativeTranscript V2WalletWireSigned V2WalletWireSystem
open V2WalletWireOuter
open V2WalletHash

abbrev Byte := GordieHowe.QROM.Byte

theorem quotient_length (n : ℕ) (bytes q rest : List Byte)
    (h : readQuotientTranscript n bytes = some (q, rest)) :
    q.length = 16 * n := by
  induction n generalizing bytes q rest with
  | zero =>
    simp [readQuotientTranscript] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    simp only [readQuotientTranscript] at h
    cases ht : GordieHowe.SPBCS.Enc.takeFin 2 bytes with
    | none => simp [ht] at h
    | some pair =>
      rcases pair with ⟨b, t⟩
      by_cases hv : (b 0).val + 256 * (b 1).val ≥ 13105
      · simp [ht, hv] at h
      · cases htail : readQuotientTranscript n t with
        | none => simp [ht, hv, htail] at h
        | some pair =>
          rcases pair with ⟨tail, after⟩
          simp [ht, hv, htail] at h
          obtain ⟨rfl, rfl⟩ := h
          have ihlen := ih t tail after htail
          simp [ihlen]
          omega

theorem carry_length (n : ℕ) (bytes q rest : List Byte)
    (h : readCarryTranscript n bytes = some (q, rest)) :
    q.length = 16 * n := by
  induction n generalizing bytes q rest with
  | zero =>
    simp [readCarryTranscript] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    simp only [readCarryTranscript] at h
    cases ht : GordieHowe.SPBCS.Enc.takeFin 8 bytes with
    | none => simp [ht] at h
    | some pair =>
      rcases pair with ⟨b, t⟩
      cases htail : readCarryTranscript n t with
      | none => simp [ht, htail] at h
      | some pair =>
        rcases pair with ⟨tail, after⟩
        simp [ht, htail] at h
        obtain ⟨rfl, rfl⟩ := h
        have ihlen := ih t tail after htail
        simp [ihlen]
        omega

theorem phase_length (messages phase : List Byte)
    (h : phaseTranscriptWrites messages = some phase) :
    phase.length = 4139 := by
  unfold phaseTranscriptWrites at h
  by_cases hvalid : readPhaseMessages messages = some []
  · cases hh : GordieHowe.SPBCS.Enc.takeFin 16 messages with
    | none => simp [hvalid, hh] at h
    | some pair =>
      rcases pair with ⟨hb, afterH⟩
      cases hq : readQuotientTranscript 128 afterH with
      | none => simp [hvalid, hh, hq] at h
      | some pair =>
        rcases pair with ⟨q, afterQ⟩
        cases hc : readCarryTranscript 128 afterQ with
        | none => simp [hvalid, hh, hq, hc] at h
        | some pair =>
          rcases pair with ⟨carry, afterC⟩
          simp [hvalid, hh, hq, hc] at h
          obtain ⟨_, rfl⟩ := h
          have hqlen := quotient_length 128 afterH q afterQ hq
          have hclen := carry_length 128 afterQ carry afterC hc
          simp [hqlen, hclen]
  · simp [hvalid] at h

set_option maxRecDepth 8192 in
theorem initial_length (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (p0 : List Byte)
    (h : initial packet statement system = some p0) :
    p0.length = 1563 := by
  unfold initial at h
  by_cases hs : statement.size = nativeSeed41StatementBytes
  · simp [hs] at h
    subst p0
    have hsize : statement.data.toList.length = 1344 := by
      simpa [nativeSeed41StatementBytes] using hs
    simp [initialMain, bstrWrite, ascii, hsize]
    decide +kernel
  · simp [hs] at h

theorem bind_lengths : aBind.length = 89 ∧ hBind.length = 89 := by
  simp [aBind, hBind, extensionBind, bstrWrite, ascii]
  decide +kernel

theorem checkedSlice_length (bytes slice : List Byte) (offset count : ℕ)
    (h : checkedSlice bytes offset count = some slice) :
    slice.length = count := by
  unfold checkedSlice at h
  by_cases hb : offset + count ≤ bytes.length
  · simp [hb] at h
    subst slice
    simp [List.length_take, List.length_drop]
    omega
  · simp [hb] at h

theorem arrayWrite_length (count : ℕ) (bytes write : List Byte)
    (h : arrayWrite count bytes = some write) :
    write.length = 9 + count * 16 := by
  unfold arrayWrite at h
  by_cases hb : bytes.length = count * 16
  · simp [hb] at h
    subst write
    simp [hb]
    omega
  · simp [hb] at h

theorem roots_lengths (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (p0 pA pH : List Byte)
    (h : roots packet statement system = some (p0, pA, pH)) :
    p0.length = 1563 ∧ pA.length = 1693 ∧ pH.length = 1823 := by
  unfold roots at h
  cases ha : packet.domains[0]? with
  | none => simp [ha] at h
  | some a =>
    cases hh : packet.domains[1]? with
    | none => simp [ha, hh] at h
    | some b =>
      cases h0 : initial packet statement system with
      | none => simp [ha, hh, h0] at h
      | some init =>
        cases har : checkedSlice a (rootOffset 16 aOuter) 32 with
        | none => simp [ha, hh, h0, har] at h
        | some aRoot =>
          cases hhr : checkedSlice b (rootOffset 16 hOuter) 32 with
          | none => simp [ha, hh, h0, har, hhr] at h
          | some hRoot =>
            simp [ha, hh, h0, har, hhr] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hinit := initial_length packet statement system init h0
            have haRoot := checkedSlice_length a aRoot (rootOffset 16 aOuter) 32 har
            have hhRoot := checkedSlice_length b hRoot (rootOffset 16 hOuter) 32 hhr
            have hbind := bind_lengths
            simp [hinit, haRoot, hhRoot, hbind.1, hbind.2, bstrWrite]

theorem afterAH_length (packet : Packet 32) (pH pAH : List Byte)
    (h : afterAH packet pH = some pAH) :
    pAH.length = pH.length + 8514 := by
  unfold afterAH at h
  cases ha : packet.domains[0]? with
  | none => simp [ha] at h
  | some a =>
    cases hr : checkedSlice a (before 16 aOuter) (529 * 16) with
    | none => simp [ha, hr] at h
    | some response =>
      cases hw : arrayWrite 529 response with
      | none => simp [ha, hr, hw] at h
      | some write =>
        simp [ha, hr, hw] at h
        subst pAH
        have hwrite := arrayWrite_length 529 response write hw
        simp [V2WalletCryptoPacket.closePoint_length, hwrite]

theorem afterHH_length (packet : Packet 32) (pAH pHH : List Byte)
    (h : afterHH packet pAH = some pHH) :
    pHH.length = pAH.length + 10962 := by
  unfold afterHH at h
  cases hh : packet.domains[1]? with
  | none => simp [hh] at h
  | some b =>
    cases hr : checkedSlice b (before 16 hOuter) (682 * 16) with
    | none => simp [hh, hr] at h
    | some response =>
      cases hw : arrayWrite 682 response with
      | none => simp [hh, hr, hw] at h
      | some write =>
        simp [hh, hr, hw] at h
        subst pHH
        have hwrite := arrayWrite_length 682 response write hw
        simp [V2WalletCryptoPacket.closePoint_length, hwrite]

theorem afterPhase_length (packet : Packet 32) (pHH pPhase : List Byte)
    (h : afterPhase packet pHH = some pPhase) :
    pPhase.length = pHH.length + 4180 := by
  unfold afterPhase at h
  cases hp : phaseTranscriptWrites packet.messages with
  | none => simp [hp] at h
  | some phase =>
    simp [hp] at h
    subst pPhase
    have hphase := phase_length packet.messages phase hp
    simp [V2WalletCryptoPacket.closePoint_length, hphase]

theorem prefixes_lengths (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (ps : List (List Byte))
    (h : prefixes packet statement system = some ps) :
    ∃ p0 pA pH pAH pHH pPhase,
      ps = [p0, pA, pH, pAH, pHH, pPhase] ∧
      p0.length = 1563 ∧ pA.length = 1693 ∧ pH.length = 1823 ∧
      pAH.length = 10337 ∧ pHH.length = 21299 ∧
      pPhase.length = 25479 := by
  unfold prefixes at h
  cases hr : roots packet statement system with
  | none => simp [hr] at h
  | some triple =>
    rcases triple with ⟨p0, pA, pH⟩
    cases ha : afterAH packet pH with
    | none => simp [hr, ha] at h
    | some pAH =>
      cases hh : afterHH packet pAH with
      | none => simp [hr, ha, hh] at h
      | some pHH =>
        cases hp : afterPhase packet pHH with
        | none => simp [hr, ha, hh, hp] at h
        | some pPhase =>
          simp [hr, ha, hh, hp] at h
          subst ps
          obtain ⟨h0, hA, hH⟩ := roots_lengths packet statement system p0 pA pH hr
          have hAH := afterAH_length packet pH pAH ha
          have hHH := afterHH_length packet pAH pHH hh
          have hPhase := afterPhase_length packet pHH pPhase hp
          refine ⟨p0, pA, pH, pAH, pHH, pPhase, rfl,
            h0, hA, hH, ?_, ?_, ?_⟩ <;> omega

theorem prefixes_last_length (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (ps : List (List Byte)) (main : List Byte)
    (h : prefixes packet statement system = some ps)
    (hlast : ps.getLast? = some main) :
    main.length = 25479 := by
  obtain ⟨p0, pA, pH, pAH, pHH, pPhase, rfl,
    _, _, _, _, _, hPhase⟩ := prefixes_lengths packet statement system ps h
  simp at hlast
  subst main
  exact hPhase

end GordieHowe.Folding.V2WalletWireMainLength
