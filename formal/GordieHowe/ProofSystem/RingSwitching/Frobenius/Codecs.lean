-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Response
public import GordieHowe.ProofSystem.Program.Transcript.GrantedLoads

@[expose] public section

/-!
# The codecs and challenge readers of the Frobenius response

The Frobenius response (`GordieHowe.Frobenius.response`) has two moves: the point `δ ∈ K ^ n`, one
element per squaring relation, then the response, one field element (`frobSpec`). The C++ draws
the point after the whole run on a stream extended for its `n` elements
(`lib/gordiehowe/compiler/tree_zk.h`, `TreeRows::frobenius`: `ts.extend_point_budget_for(n)`, then
`n` draws of `ts.elt`, then `ts.write(resp)`).

* **the codecs** (`GordieHowe.Frobenius.writes`): the point has no codec, the response is one
  field element (`WriteCodec.fieldElem`, `1 + fb` bytes);
* **the challenge readers** (`GordieHowe.Frobenius.readers`): the point's `n` elements from a
  field element reader (`CReader.pi`), granted `g` stream bytes (`CReader.extend`); the response
  has no challenge;
* **the loads and the grants** (`GordieHowe.Frobenius.readers_allLoads`,
  `GordieHowe.Frobenius.readers_allGranted`, `GordieHowe.Frobenius.maxGrant_readers`): the point's
  load is `n` times the reader's; with a reader that grants nothing the largest grant is `g`.
-/

namespace GordieHowe.Frobenius

open IOP GordieHowe.SPBCS

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

/-- **The codecs of the Frobenius response**: the point has no codec, the response is one field
element (`WriteCodec.fieldElem`). -/
def writes {fb B : ℕ} (FB : SPBCS.Codec.FieldBytes K fb) (h : 1 + fb ≤ B) :
    SpecWrites (frobSpec K n) B :=
  SpecWrites.oneV (B := B) ++ SpecWrites.one (WriteCodec.fieldElem FB) h

/-- **The challenge readers of the Frobenius response**: the point's `n` elements from the field
element reader `rd` (`CReader.pi`), granted `g` stream bytes (`CReader.extend`; the C++
`extend_point_budget_for(n)`); the response has no challenge. -/
def readers (rd : CReader K) (g : ℕ) : SpecReaders (frobSpec K n) :=
  SpecReaders.one _ ((CReader.pi n rd).extend g) ++ SpecReaders.oneP K

/-- **The loads of the Frobenius response's readers** are at most `n` times the reader's. -/
theorem readers_allLoads (rd : CReader K) (g : ℕ) :
    (readers (n := n) rd g).AllLoads (· ≤ rd.load.nsmul n) :=
  SpecReaders.append_allLoads (SpecReaders.one_allLoads _ ⟨le_rfl, le_rfl⟩)
    (SpecReaders.oneP_allLoads _ _)

/-- **The Frobenius response's readers at their grants**: a predicate `good` holds at every round
when it holds at the point's grant and its `n` elements' load. -/
theorem readers_allGranted (rd : CReader K) (g : ℕ) {good : ℕ → SPBCS.Load → Prop}
    (h : good ((CReader.pi n rd).extend g).grant (rd.load.nsmul n)) :
    (readers (n := n) rd g).AllGranted good :=
  SpecReaders.AllGranted.append (SpecReaders.AllGranted.one _ h)
    fun i => absurd i.2 (by simp [IOP.one])

/-- **The largest grant of the Frobenius response's readers** is `g` when the field element
reader grants nothing. -/
theorem maxGrant_readers {rd : CReader K} (hrd : rd.grant = 0) (g : ℕ) :
    (readers (n := n) rd g).maxGrant = g := by
  rw [readers, SpecReaders.maxGrant_append, SpecReaders.maxGrant_one,
    (SpecReaders.Ungranted.oneP K).maxGrant_eq, CReader.extend_grant, CReader.pi_grant, hrd]
  simp

end GordieHowe.Frobenius
