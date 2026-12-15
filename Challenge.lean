module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Tao's Optimization Constant 6a Benchmark Surface

Self-contained statement surface for Palomar Comparator (importing only Mathlib)
inlining `Constant6a.C6a` matching `OptConstants6a/Defs.lean` and the solved bounds
from `FormalConjectures/OptimizationConstants/6a.lean`:
- `Constant6a.c6a_upper_bound` (Frankl 1995)
- `Constant6a.c6a_lower_bound_first` (Alweiss–Huang–Sellke / Chase–Lovett / Sawin 2022)
-/

open Finset

namespace Constant6a

/-- **Tao's Optimization Constant 6a / The union-closed sets conjecture**:
the largest `c` such that every union-closed family `A ≠ {∅}` of finite
subsets of `ℕ` has an element belonging to at least a `c` fraction of its sets. -/
noncomputable def C6a : ℝ :=
  sSup {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}}

/-- The upper bound `C6a ≤ 1 / 2` (Frankl 1995). It holds because in the family
of all subsets of `{0}` (equivalently `{∅, {0}}`), every element belongs to at most half
of the sets. -/
theorem c6a_upper_bound : C6a ≤ 1 / 2 := by
  sorry

/-- The `(3 - √5) / 2` entropy lower bound `(3 - Real.sqrt 5) / 2 ≤ C6a`, proved
independently by Alweiss–Huang–Sellke, Chase–Lovett, and Sawin (2022). Named
`c6a_lower_bound_first` as the first lower bound listed in
`FormalConjectures/OptimizationConstants/6a.lean` (following Gilmer's earlier `0.01`
entropy bound). -/
theorem c6a_lower_bound_first : (3 - Real.sqrt 5) / 2 ≤ C6a := by
  sorry

end Constant6a
