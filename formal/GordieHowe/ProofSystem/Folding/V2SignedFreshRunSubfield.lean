-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedFreshFinish

@[expose] public section

/-! The native first witness row has the public short-run representation. -/

namespace GordieHowe.Folding.V2SignedFreshRunSubfield

open GordieHowe.Folding
open V2SignedFreshCompletion V2SignedFreshFinish
open V2SignedPrivateLeaf V2OpeningPrivateLeaf V2AuthenticatedOpening
open V2WalletWireSignedRows V2WalletWireSigned V2WalletWireOuterRows

/-- The typed source run rows establish the H first-witness subfield check
from the public representation flag at the 34 row-major positions. -/
theorem base_first_subfield (base : HCert)
    (sentBase : V2SignedPrivateLeaf.Sent)
    (hbase : sentRows 53 base.rows.values = some sentBase)
    (hflags : ∀ j : Fin 34, flagAt base.rows (34 + j.val) = some true) :
    ∀ j : Fin 34,
      nativeBinaryReader.contains (sentBase.witness 0 j) = true := by
  intro j
  let ix : Fin (54 * 34) :=
    finProdFinEquiv ((⟨1, by decide⟩ : Fin 54), j)
  have hindex : ix.val = 34 + j.val := by
    dsimp [ix, finProdFinEquiv]
    omega
  have hflag : flagAt base.rows ix.val = some true := by
    simpa only [hindex] using hflags j
  obtain ⟨x, hx, hcontains⟩ := runRows_value_contains base.rows ix.val true hflag
  have hshape : base.rows.values.length = 54 * 34 := by
    simpa [V2WalletWireOuterRows.LayoutOf, V2WalletWireOuter.componentLayout,
      hOuter, hLayout] using
      V2WalletWireColumnRS.RunRows.values_length base.rows
  have hget : base.rows.values[ix.val]? =
      some (base.rows.values.get (Fin.cast hshape.symm ix)) :=
    List.getElem?_eq_getElem (by simpa [hshape] using ix.isLt)
  rw [hget] at hx
  have hvalue := Option.some.inj hx
  have hword := sentRows_word_at base.rows.values sentBase hshape hbase
    (⟨1, by decide⟩ : Fin 54) j
  have heq : sentBase.witness 0 j = x := by
    have : sourceWords sentBase j (⟨1, by decide⟩ : Fin 54) = x :=
      hword.trans hvalue
    simpa [sourceWords, wordsOf] using this
  rw [heq]
  exact hcontains

/-- Selected gate tags are fixed by the same public short-run flag. -/
theorem selected_first_short (base : HCert)
    (hidden : ℕ) (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (G : GatedPort base hidden payload)
    (hflags : ∀ j : Fin 34, flagAt base.rows (34 + j.val) = some true) :
    ∀ j : Fin 34, j.val < hidden → G.short j 1 = true := by
  intro j hj
  have hsource := G.sourceFlag (⟨1, by decide⟩ : Fin 54) j hj
  have hindex :
      (finProdFinEquiv ((⟨1, by decide⟩ : Fin 54), j)).val = 34 + j.val := by
    dsimp [finProdFinEquiv]
    omega
  rw [hindex] at hsource
  exact Option.some.inj (hsource.symm.trans (hflags j))

theorem public_w0_discharge (base : HCert)
    (hidden : ℕ)
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (G : GatedPort base hidden payload)
    (sentBase : V2SignedPrivateLeaf.Sent)
    (hbase : sentRows 53 base.rows.values = some sentBase)
    (hflags : ∀ j : Fin 34, flagAt base.rows (34 + j.val) = some true) :
    (∀ j : Fin 34, j.val < hidden → G.short j 1 = true) ∧
      (∀ j : Fin 34,
        nativeBinaryReader.contains (sentBase.witness 0 j) = true) :=
  ⟨selected_first_short base hidden payload G hflags,
    base_first_subfield base sentBase hbase hflags⟩

end GordieHowe.Folding.V2SignedFreshRunSubfield
