-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Links
public import GordieHowe.Applications.FieldInterps.Registry

@[expose] public section

/-!
# The order of a link's generator in the registry's fields

At a link of a program whose field keys are a descriptor's (`InterpDesc.key`), the generator
decodes to an element of order `2^m - 1` of the binary domain's field
(`LinkSiteOk.orderOf_generator`), through the registry's homomorphism of the code arithmetic
(`InterpDesc.codeHom`).
-/

namespace GordieHowe.RealizedProgram

/-- **A link's generator has order `2^m - 1`** in the field of its binary domain `H`, the program's
fields keyed by the descriptor `D`. -/
theorem LinkSiteOk.orderOf_generator {ir : RealizedProgram} {D : InterpDesc} {p : ℕ}
    {c : CrossPred} {L : LinkRealization} {xs ys : List ℕ} (h : ir.LinkSiteOk D.key p c L xs ys) :
    orderOf ((D.interp (ir.domainField c.dx)).decode L.generator) =
      2 ^ L.shape.groupBits - 1 :=
  h.orderOf_of_hom (D.codeHom _)

end GordieHowe.RealizedProgram
