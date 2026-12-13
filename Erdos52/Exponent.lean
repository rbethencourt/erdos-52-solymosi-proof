module

public import Erdos52.Solymosi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Exponent Bounds on `Erdos52.sumProductExponentReal`

Derives:
1. `solymosi_sum_product_exponent`: for every `ε > 0`, `∃ C > 0` such that
   `max(|A + A|, |A * A|) ≥ C * |A|^(4/3 - ε)` for all finite nonempty `A ⊆ ℝ`.
2. `solymosi_lower_bound`: `(4 : ℝ) / 3 ≤ Erdos52.sumProductExponentReal`.
3. `sumProductExponentReal_le_two`: `Erdos52.sumProductExponentReal ≤ 2`.
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Erdos52

open scoped Classical

/-- Elementary sub-polynomial upper bound on `Nat.log 2 n + 1`:
for any `δ > 0` and any `n ≥ 1`,
`(Nat.log 2 n + 1 : ℝ) ≤ (1 / (δ * Real.log 2) + 1) * (n : ℝ) ^ δ`. -/
private lemma nat_log_add_one_le_rpow {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (1 / (δ * Real.log 2) + 1) * (n : ℝ) ^ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_pow : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n)) hpow_le
    simpa [Real.log_pow] using h
  have hlog_rpow : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hlog_le : ((Nat.log 2 n : ℕ) : ℝ) ≤ (1 / (δ * Real.log 2)) * (n : ℝ) ^ δ := by
    have hmul : ((Nat.log 2 n : ℕ) : ℝ) * (δ * Real.log 2) ≤ (n : ℝ) ^ δ := by
      have h1 : ((Nat.log 2 n : ℕ) : ℝ) * (δ * Real.log 2) =
          δ * (((Nat.log 2 n : ℕ) : ℝ) * Real.log 2) := by ring
      rw [h1]
      exact le_trans (mul_le_mul_of_nonneg_left hlog_pow (le_of_lt hδ)) hlog_rpow
    have hd_pos : 0 < δ * Real.log 2 := mul_pos hδ hlog2_pos
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hd_pos]
    exact hmul
  have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn_ge1 (le_of_lt hδ)
  push_cast
  linarith

/-- Solymosi's (2009) asymptotic `4/3` sum-product bound over `ℝ`:
for every `ε > 0`, there exists `C > 0` such that
`max(|A + A|, |A * A|) ≥ C * |A|^(4/3 - ε)` for every finite nonempty `A ⊆ ℝ`. -/
theorem solymosi_sum_product_exponent :
    ∀ ε > 0, ∃ C > 0, ∀ A : Finset ℝ, A.Nonempty →
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
  intro ε hε
  have hδ : 0 < 3 * ε := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := 1 / ((3 * ε) * Real.log 2) + 1 with hD_def
  have hD_pos : 0 < D := by positivity
  set M : ℝ := 648 * D with hM_def
  have hM_pos : 0 < M := by positivity
  set C : ℝ := M ^ (-(1 / 3 : ℝ)) with hC_def
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hM_pos _
  refine ⟨C, hC_pos, fun A hA => ?_⟩
  set n : ℕ := A.card
  set K : ℕ := max (A + A).card (A * A).card
  have hn_ge1 : 1 ≤ n := card_pos.mpr hA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn_ge1)
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  -- Cast Solymosi's exact `ℕ` bound into `ℝ`.
  have hsol_real :
      (n : ℝ) ^ (4 : ℕ) ≤ 648 * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (K : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast solymosi_sum_product_explicit A hA
  have hlog_bound : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (3 * ε) :=
    nat_log_add_one_le_rpow hδ hn_ge1
  have hstep1 : (n : ℝ) ^ (4 : ℝ) ≤ M * (n : ℝ) ^ (3 * ε) * (K : ℝ) ^ (3 : ℕ) := by
    have h4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by norm_cast
    rw [h4]
    calc (n : ℝ) ^ (4 : ℕ)
        ≤ 648 * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (K : ℝ) ^ (3 : ℕ) := hsol_real
      _ ≤ 648 * (D * (n : ℝ) ^ (3 * ε)) * (K : ℝ) ^ (3 : ℕ) := by
          gcongr
      _ = M * (n : ℝ) ^ (3 * ε) * (K : ℝ) ^ (3 : ℕ) := by rw [hM_def]; ring
  -- Divide out `M * n^(3ε)` and take cube roots.
  have hstep2 : (C * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)) ^ (3 : ℕ) ≤ (K : ℝ) ^ (3 : ℕ) := by
    have hC3 : C ^ (3 : ℕ) = M⁻¹ := by
      rw [hC_def, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]
      norm_num
      rw [Real.rpow_neg_one]
    have hn3 : ((n : ℝ) ^ ((4 : ℝ) / 3 - ε)) ^ (3 : ℕ) = (n : ℝ) ^ (4 - 3 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      congr 1; ring
    rw [mul_pow, hC3, hn3]
    have hmul_pos : 0 < M * (n : ℝ) ^ (3 * ε) :=
      mul_pos hM_pos (Real.rpow_pos_of_pos hn_pos _)
    have hsplit : (n : ℝ) ^ (4 - 3 * ε) * (n : ℝ) ^ (3 * ε) = (n : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hkey : M⁻¹ * (n : ℝ) ^ (4 - 3 * ε) * (M * (n : ℝ) ^ (3 * ε)) ≤
        (K : ℝ) ^ (3 : ℕ) * (M * (n : ℝ) ^ (3 * ε)) := by
      have hlhs : M⁻¹ * (n : ℝ) ^ (4 - 3 * ε) * (M * (n : ℝ) ^ (3 * ε)) = (n : ℝ) ^ (4 : ℝ) := by
        calc M⁻¹ * (n : ℝ) ^ (4 - 3 * ε) * (M * (n : ℝ) ^ (3 * ε))
            = (M⁻¹ * M) * ((n : ℝ) ^ (4 - 3 * ε) * (n : ℝ) ^ (3 * ε)) := by ring
          _ = 1 * (n : ℝ) ^ (4 : ℝ) := by rw [inv_mul_cancel₀ (ne_of_gt hM_pos), hsplit]
          _ = (n : ℝ) ^ (4 : ℝ) := one_mul _
      rw [hlhs]
      linarith
    exact le_of_mul_le_mul_right hkey hmul_pos
  have hbase_nonneg : 0 ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) :=
    mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hn_pos) _)
  -- Since `x^3 ≤ y^3` with `x, y ≥ 0`, we get `x ≤ y`.
  have hle : C * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ (K : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hcube : (K : ℝ) ^ (3 : ℕ) < (C * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt hK_nonneg (by norm_num)
    linarith
  simpa [K, n, Nat.cast_max] using hle

/-- Every exponent in the defining set of `sumProductExponentReal` is at most `2`. -/
private lemma mem_exponent_set_le_two {s : ℝ}
    (hs : ∀ ε > 0, ∃ C > 0, ∀ A : Finset ℝ, A.Nonempty →
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (s - ε)) :
    s ≤ 2 := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := (s - 2) / 2 with hε_def
  have hε : 0 < ε := by linarith
  obtain ⟨C, hC_pos, hC⟩ := hs ε hε
  -- Pick `n ∈ ℕ` with `n ≥ 1` and `(n : ℝ) > (C⁻¹) ^ (1 / ε)`.
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (1 : ℝ) ((C⁻¹) ^ (1 / ε)))
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_gtC : (C⁻¹) ^ (1 / ε) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hn_pos_nat : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; norm_num at hn_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let A : Finset ℝ := (range n).image (fun k : ℕ => (k : ℝ))
  have hA_card : A.card = n := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hA_ne : A.Nonempty := card_pos.mp (by rw [hA_card]; exact hn_pos_nat)
  have hadd_le : (A + A).card ≤ n * n := by
    calc (A + A).card ≤ A.card * A.card := card_add_le
      _ = n * n := by rw [hA_card]
  have hmul_le : (A * A).card ≤ n * n := by
    calc (A * A).card ≤ A.card * A.card := card_mul_le
      _ = n * n := by rw [hA_card]
  have hmax_le : (max (A + A).card (A * A).card : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    have hnat : max (A + A).card (A * A).card ≤ n * n := max_le hadd_le hmul_le
    have hreal : (max (A + A).card (A * A).card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [sq, Real.rpow_two] using hreal
  have hbound := hC A hA_ne
  rw [hA_card] at hbound
  have hexp : s - ε = 2 + ε := by rw [hε_def]; ring
  rw [hexp, Real.rpow_add hn_pos] at hbound
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hn_pos 2
  have hCn_le : C * (n : ℝ) ^ ε ≤ 1 := by
    have h1 : C * (n : ℝ) ^ ε * (n : ℝ) ^ (2 : ℝ) ≤ 1 * (n : ℝ) ^ (2 : ℝ) := by
      have : C * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ε) ≤ (n : ℝ) ^ (2 : ℝ) :=
        le_trans hbound hmax_le
      linarith
    exact le_of_mul_le_mul_right h1 hn2_pos
  -- On the other hand, `(n : ℝ) > (C⁻¹) ^ (1 / ε)` implies `C * n^ε > 1`.
  have hpow_gt : C⁻¹ < (n : ℝ) ^ ε := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (inv_nonneg.mpr (le_of_lt hC_pos)) _) hn_gtC hε
    rw [← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hC_pos)), one_div_mul_cancel (ne_of_gt hε),
      Real.rpow_one] at h1
    exact h1
  have hCn_gt : 1 < C * (n : ℝ) ^ ε := by
    calc (1 : ℝ) = C * C⁻¹ := (mul_inv_cancel₀ (ne_of_gt hC_pos)).symm
      _ < C * (n : ℝ) ^ ε := mul_lt_mul_of_pos_left hpow_gt hC_pos
  linarith

/-- Solymosi's (2009) lower bound `4 / 3 ≤ Erdos52.sumProductExponentReal` on Erdős Problem #52
optimization constant `84b`. -/
theorem solymosi_lower_bound :
    (4 : ℝ) / 3 ≤ sumProductExponentReal := by
  refine le_csSup ?_ solymosi_sum_product_exponent
  exact ⟨2, fun _ hs => mem_exponent_set_le_two hs⟩

/-- Trivial quadratic upper bound `Erdos52.sumProductExponentReal ≤ 2`. -/
theorem sumProductExponentReal_le_two :
    sumProductExponentReal ≤ 2 := by
  refine csSup_le ⟨(4 : ℝ) / 3, solymosi_sum_product_exponent⟩ ?_
  intro s hs
  exact mem_exponent_set_le_two hs

end Erdos52
