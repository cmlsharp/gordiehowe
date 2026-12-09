-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePhysicalWindow

@[expose] public section

/-! Public signed-V2 section geometry. Native phase parsing fixes the first
domain start. The remaining offsets are computed from public u32 run and
sibling controls in their native writer order. The controls are auxiliary
metadata; matching them to each original on-wire u32 is a separate local
parser equation. -/

namespace GordieHowe.Folding.V2WalletWirePublicLayout

open GordieHowe.QROM GordieHowe.SPBCS
open V2WalletWireSigned V2WalletWireSystem V2WalletWireBlockPorts

abbrev Byte := GordieHowe.QROM.Byte

theorem readPhaseMessages_length (bytes rest : List Byte)
    (h : readPhaseMessages bytes = some rest) :
    bytes.length = 1296 + rest.length := by
  simp [readPhaseMessages, Option.bind_eq_some_iff] at h
  rcases h with ⟨_, _, _, _, _, _, x, htake⟩
  have hs := Enc.eq_of_takeFin htake
  rw [hs]
  simp only [List.length_append, List.length_ofFn]

theorem signed_phase_length (proof : ByteArray) (p : Packet 32)
    (h : readNativeSignedProof proof = some p) :
    p.messages.length = 1296 := by
  simp [readNativeSignedProof, readPacket,
    Option.bind_eq_some_iff] at h
  rcases h with ⟨a,b,_,c,hphase,_,d,e,_,f,_,_,rfl⟩
  have hp := readPhaseMessages_length b c hphase
  simp only [List.length_take]
  omega

theorem signed_a_domain_start (proof : ByteArray) (p : Packet 32)
    (h : readNativeSignedProof proof = some p) :
    domainStart p ⟨0, by have := signed_domains_two proof p h; omega⟩ = 1328 := by
  have hm := signed_phase_length proof p h
  simp [domainStart, hm]

def runPayloadBytes (full sub : ℕ) : Bool → List ℕ → ℕ
  | _, [] => 0
  | false, r :: rs => full * r + runPayloadBytes full sub true rs
  | true, r :: rs => sub * r + runPayloadBytes full sub false rs

def componentBytes (fixed full sub : ℕ) (runs : List ℕ)
    (siblingCount : ℕ) : ℕ :=
  fixed + 4 * runs.length + runPayloadBytes full sub false runs +
    4 + 32 * siblingCount

structure Controls where
  aRuns : List (Fin (2^32))
  aSiblings : Fin (2^32)
  hRuns : List (Fin (2^32))
  hSiblings : Fin (2^32)

def Controls.aDomainBytes (c : Controls) : ℕ :=
  6512 + componentBytes (8464 + 8496 + 3136) 16 8
    (c.aRuns.map Fin.val) c.aSiblings.val

def Controls.hDomainBytes (c : Controls) : ℕ :=
  6800 + componentBytes (10912 + 10784 + 2176) 16 2
    (c.hRuns.map Fin.val) c.hSiblings.val

def Controls.aStart (_ : Controls) : ℕ := 1328
def Controls.hStart (c : Controls) : ℕ := c.aStart + c.aDomainBytes
def Controls.packetBytes (c : Controls) : ℕ :=
  c.hStart + c.hDomainBytes + 32
def Controls.auxBytes (c : Controls) : ℕ :=
  4 * (c.aRuns.length + 1 + c.hRuns.length + 1)

def u32Bytes (n : Fin (2^32)) : List Byte :=
  List.ofFn (fun i : Fin 4 => Fin.ofNat 256 (n.val / 256^i.val))

theorem u32Bytes_length (n : Fin (2^32)) : (u32Bytes n).length = 4 := by
  simp [u32Bytes]

theorem u32Bytes_read (n : Fin (2^32)) (tail : List Byte) :
    V2WalletWire.readU32 (u32Bytes n ++ tail) = some (n.val, tail) := by
  unfold V2WalletWire.readU32 u32Bytes
  rw [Enc.takeFin_append]
  simp [Fin.ofNat]
  have hn := n.isLt
  omega

theorem u32Bytes_injective : Function.Injective u32Bytes := by
  intro x y h
  have hr := congrArg (fun b => V2WalletWire.readU32 (b ++ [])) h
  rw [u32Bytes_read, u32Bytes_read] at hr
  exact Fin.ext (congrArg Prod.fst (Option.some.inj hr))

def Controls.auxList (c : Controls) : List Byte :=
  (c.aRuns.map u32Bytes).flatten ++ u32Bytes c.aSiblings ++
    (c.hRuns.map u32Bytes).flatten ++ u32Bytes c.hSiblings

theorem Controls.auxList_length (c : Controls) : c.auxList.length = c.auxBytes := by
  simp [Controls.auxList, Controls.auxBytes, List.length_flatten,
    u32Bytes_length, List.map_map, Function.comp_def]
  omega

def seed41Controls : Controls :=
  ⟨[49, 49, 1372], 251, [34, 34, 1768], 253⟩

theorem seed41_geometry :
    seed41Controls.aDomainBytes = 57784 ∧
    seed41Controls.hDomainBytes = 67684 ∧
    seed41Controls.aStart = 1328 ∧
    seed41Controls.hStart = 59112 ∧
    seed41Controls.packetBytes = 126828 ∧
    seed41Controls.auxBytes = 32 := by
  decide +kernel

/-- The public controls determine fixed source addresses once the parser's
actual section lengths have been equated to those controls. -/
theorem checked_starts (c : Controls) (p : Packet 32)
    (hphase : p.messages.length = 1296)
    (ha : ∃ a, p.domains[0]? = some a ∧ a.length = c.aDomainBytes)
    (hh : ∃ h, p.domains[1]? = some h ∧ h.length = c.hDomainBytes) :
    ∃ ia : Fin p.domains.length,
      ∃ ih : Fin p.domains.length,
        ia.val = 0 ∧ ih.val = 1 ∧
        domainStart p ia = c.aStart ∧
        domainStart p ih = c.hStart := by
  obtain ⟨a, hidxa, hlenA⟩ := ha
  obtain ⟨h, hidxh, _⟩ := hh
  obtain ⟨hia, hgetA⟩ := getElem?_source p.domains 0 a hidxa
  obtain ⟨hih, _⟩ := getElem?_source p.domains 1 h hidxh
  let ia : Fin p.domains.length := ⟨0, hia⟩
  let ih : Fin p.domains.length := ⟨1, hih⟩
  refine ⟨ia, ih, rfl, rfl, ?_, ?_⟩
  · change 32 + p.messages.length + (p.domains.take 0).flatten.length = 1328
    simp [hphase]
  · have htake : (p.domains.take 1).flatten.length = a.length := by
      have hd : p.domains[0] = a := by
        simpa only [ia, Fin.getElem_fin] using hgetA
      have htakeList : p.domains.take 1 = [a] := by
        have ht := List.take_one_drop_eq_of_lt_length (l := p.domains) (n := 0) hia
        simpa [hd] using ht
      rw [htakeList]
      simp
    simp only [domainStart, Controls.hStart, Controls.aStart]
    change 32 + p.messages.length + (p.domains.take 1).flatten.length =
      1328 + c.aDomainBytes
    rw [hphase, htake, hlenA]

end GordieHowe.Folding.V2WalletWirePublicLayout
