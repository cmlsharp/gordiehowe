-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.NARG.OracleProg

@[expose] public section

/-!
# Claims and claim checks of a non-interactive argument

- `Claim Stmt Proof`: a statement and a proof of it, the output of an adversary against a
  verifier.
- `ClaimCheck Qy Ans Stmt Pf`: the functions a verifier supplies to the simulation-extraction game
  (`GordieHowe/Model/NARG/SimExtract.lean`): acceptance of a statement and a proof under an oracle
  `Qy → Ans` on its query alphabet, and the program of its queries.
-/

namespace GordieHowe.NARG

/-- **A claim**: a statement and a proof of it, the output of an adversary against the compiled
verifier. -/
structure Claim (Stmt Proof : Type) where
  /-- The statement. -/
  stmt : Stmt
  /-- The proof. -/
  proof : Proof

/-- **The functions a verifier supplies to the simulation-extraction game**, on the query
alphabet `Qy` with answers in `Ans`: acceptance of a statement and a proof under an oracle, and
the program of its queries. -/
structure ClaimCheck (Qy Ans Stmt Pf : Type) where
  /-- Acceptance of a statement and a proof under an oracle. -/
  accepts : (Qy → Ans) → Stmt → Pf → Prop
  /-- The program of the verifier's queries on a statement and a proof. -/
  prog : Stmt → Pf → OracleProg Qy Ans Unit

/-- The verifier's queries under an oracle: the trace of its program. -/
abbrev ClaimCheck.queries {Qy Ans Stmt Pf : Type} (cv : ClaimCheck Qy Ans Stmt Pf) (x : Stmt)
    (π : Pf) (h : Qy → Ans) : List Qy :=
  (cv.prog x π).trace h

end GordieHowe.NARG
