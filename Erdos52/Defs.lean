module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

@[expose] public section

open scoped Pointwise

namespace Erdos52

open scoped Classical in
/-- The **sum-product exponent for the reals**: the largest `s` such that
`max |A + A| |A * A| ≫_ε |A| ^ (s - ε)` for every `ε > 0` and every finite nonempty `A ⊆ ℝ`.

This is the real analogue of `erdos_52`, which concerns finite sets of integers.
Matches `Erdos52.sumProductExponentReal` (`@[optimization_constant "84b"]`) in
`FormalConjectures/ErdosProblems/52.lean`. -/
noncomputable def sumProductExponentReal : ℝ :=
  sSup {s : ℝ | ∀ ε > 0, ∃ C > 0, ∀ A : Finset ℝ, A.Nonempty →
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (s - ε)}

end Erdos52
