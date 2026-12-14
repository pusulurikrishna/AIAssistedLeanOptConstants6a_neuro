module

public import OptConstants6a.Defs
public import OptConstants6a.UnionClosed

@[expose] public section

/-!
# Palomar Comparator Solution Module

Provides exact, zero-hypothesis proofs matching `Challenge.lean` for both solved bounds
from `FormalConjectures/OptimizationConstants/6a.lean`.
-/

namespace Constant6a

/-- The upper bound `C6a ≤ 1 / 2` (Frankl 1995). It holds because in the family
of all subsets of `{0}` (equivalently `{∅, {0}}`), every element belongs to at most half
of the sets. -/
theorem c6a_upper_bound : C6a ≤ 1 / 2 :=
  c6a_upper_bound_proof

/-- The first entropy lower bound `(3 - √5) / 2 ≤ C6a`, proved independently
by Alweiss–Huang–Sellke, Chase–Lovett, and Sawin (2022). -/
theorem c6a_lower_bound_first : (3 - Real.sqrt 5) / 2 ≤ C6a :=
  c6a_lower_bound_first_proof

end Constant6a
