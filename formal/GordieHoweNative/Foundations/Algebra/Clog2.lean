-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Std

/-!
# GordieHowe: the ceiling logarithm to base two

`clog2 n`, the smallest `k` with `n ≤ 2^k`, by doubling: the kernel and compiled code evaluate
it. It equals `Nat.clog 2 n` (`clog2_eq`, `GordieHowe/Language/Realizations/Circuit/Width.lean`).
-/

@[expose] public section

namespace GordieHowe.RealizedProgram

/-- Doubling `p = 2^k` until it reaches `n`, at most `fuel` times. -/
@[expose] def clog2.go (n p k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 => if n ≤ p then k else go n (2 * p) (k + 1) fuel

/-- **The smallest `k` with `n ≤ 2^k`** (`Nat.clog 2 n`), by doubling. -/
@[expose] def clog2 (n : Nat) : Nat := clog2.go n 1 0 n

end GordieHowe.RealizedProgram
