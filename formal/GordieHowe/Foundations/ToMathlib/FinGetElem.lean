-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public section

/-!
# The bound of a list read at a `Fin` index

`l[i]` with `i : Fin l.length` leaves the bound `↑i < l.length` to `get_elem_tactic`. Its default
search rewrites every hypothesis and calls `omega`, which in a large context costs tens of
milliseconds per occurrence. The scoped rule here closes the bound with `Fin.isLt` first, and
falls back to the default search on any other bound.
-/

namespace GordieHowe.FinGetElem

/-- The bound `↑i < n` of an index `i : Fin n` is `Fin.isLt i`. -/
scoped macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact Fin.isLt _)

end GordieHowe.FinGetElem
