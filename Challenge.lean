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

open scoped Classical in
/-- Solymosi's (2009) multiplicative-energy sum-product inequality for finite positive sets
`B ⊆ (0, ∞)`. -/
theorem solymosi_sum_product_pos (B : Finset ℝ) (hB : B.Nonempty) (hpos : ∀ b ∈ B, 0 < b) :
    B.card ^ 4 ≤ 8 * (Nat.log 2 B.card + 1) * (B * B).card * (B + B).card ^ 2 := by
  sorry

open scoped Classical in
/-- Explicit Solymosi (2009) sum-product bound for every finite nonempty set `A ⊆ ℝ`. -/
theorem solymosi_sum_product_explicit (A : Finset ℝ) (hA : A.Nonempty) :
    A.card ^ 4 ≤ 648 * (Nat.log 2 A.card + 1) * (max (A + A).card (A * A).card) ^ 3 := by
  sorry

open scoped Classical in
/-- Solymosi's (2009) asymptotic `4/3` sum-product bound over `ℝ`. -/
theorem solymosi_sum_product_exponent :
    ∀ ε > 0, ∃ C > 0, ∀ A : Finset ℝ, A.Nonempty →
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
  sorry

/-- Solymosi's (2009) lower bound `4 / 3 ≤ sumProductExponentReal` on Erdős Problem #52
optimization constant `84b`. -/
theorem solymosi_lower_bound :
    (4 : ℝ) / 3 ≤ sumProductExponentReal := by
  sorry

/-- Trivial quadratic upper bound `sumProductExponentReal ≤ 2`. -/
theorem sumProductExponentReal_le_two :
    sumProductExponentReal ≤ 2 := by
  sorry

end Erdos52
