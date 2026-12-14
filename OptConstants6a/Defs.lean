module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Core Definition for Tao's Optimization Constant 6a

Matches `Constant6a.C6a` in Google DeepMind's `formal-conjectures`
(`FormalConjectures/OptimizationConstants/6a.lean`).
-/

open Finset

namespace Constant6a

/-- **Tao's Optimization Constant 6a / The union-closed sets conjecture**:
the largest `c` such that every union-closed family `A ≠ {∅}` of finite
subsets of `ℕ` has an element belonging to at least a `c` fraction of its sets. -/
noncomputable def C6a : ℝ :=
  sSup {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}}

end Constant6a
