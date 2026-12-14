module

public import OptConstants6a.Defs

@[expose] public section

/-!
# Tao's Optimization Constant 6a Benchmark Surface

Minimal statement surface for Palomar Comparator matching the solved bounds
from `FormalConjectures/OptimizationConstants/6a.lean`:
- `Constant6a.c6a_upper_bound` (Frankl 1995)
- `Constant6a.c6a_lower_bound_first` (Alweiss–Huang–Sellke / Chase–Lovett / Sawin 2022)
-/

namespace Constant6a

/-- The upper bound `C6a ≤ 1 / 2` (Frankl 1995). It holds because in the family
of all subsets of `{0}` (equivalently `{∅, {0}}`), every element belongs to at most half
of the sets. -/
theorem c6a_upper_bound : C6a ≤ 1 / 2 := by
  sorry

/-- The first entropy lower bound `(3 - √5) / 2 ≤ C6a`, proved independently
by Alweiss–Huang–Sellke, Chase–Lovett, and Sawin (2022). -/
theorem c6a_lower_bound_first : (3 - Real.sqrt 5) / 2 ≤ C6a := by
  sorry

end Constant6a
