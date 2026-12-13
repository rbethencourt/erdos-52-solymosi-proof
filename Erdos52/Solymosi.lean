module

public import Erdos52.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Solymosi's (2009) Elementary Sum-Product Inequality

Implements József Solymosi's 2009 multiplicative-energy proof of the `4/3` sum-product bound
over `ℝ` ("Bounding multiplicative energy by the sumset", *Advances in Mathematics* 222 (2009),
402–408), using only elementary 2D ray/sector ordering, dyadic pigeonholing, and Cauchy–Schwarz
(no Szemerédi–Trotter incidence theorem required).
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Erdos52

open scoped Classical

/-- Elementary Cauchy–Schwarz inequality over `ℕ`:
`(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
lemma sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h : ((∑ i ∈ s, f i : ℕ) : ℤ) ^ 2 ≤
      (s.card : ℤ) * ∑ i ∈ s, ((f i : ℕ) : ℤ) ^ 2 := by
    have hnonneg :
        (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    have hexpand :
        ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
      have h1 : ∀ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
            ∑ j ∈ s, (f j : ℤ) ^ 2 := by
        intro i _
        have : ∀ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
            (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2 := fun j _ => by ring
        rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
          ← mul_sum]
      rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul]
      have h2 : ∑ i ∈ s, 2 * (f i : ℤ) * ∑ j ∈ s, (f j : ℤ) =
          2 * (∑ i ∈ s, (f i : ℤ)) ^ 2 := by
        rw [← sum_mul, ← mul_sum, sq, mul_assoc]
      rw [h2]
      ring
    push_cast
    linarith
  exact_mod_cast h

/-- For a finite nonempty set `B ⊆ ℝ`, `|B| ≤ |B + B|`. -/
lemma card_le_card_add_self (B : Finset ℝ) (hB : B.Nonempty) :
    B.card ≤ (B + B).card := by
  obtain ⟨b₀, hb₀⟩ := hB
  have hsub : B.image (fun x => x + b₀) ⊆ B + B := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    exact add_mem_add hx hb₀
  calc B.card = (B.image (fun x => x + b₀)).card :=
        (card_image_of_injective B (add_left_injective b₀)).symm
    _ ≤ (B + B).card := card_le_card hsub

/-- Rays in `B × B` of slope `s`: `L_s = {(x, y) ∈ B × B | y = s * x}`. -/
private noncomputable def rayPoints (B : Finset ℝ) (s : ℝ) : Finset (ℝ × ℝ) :=
  (B ×ˢ B).filter (fun p => p.2 = s * p.1)

/-- Each ray `L_s` has at most `|B|` points (since `x` uniquely determines `y = s * x`). -/
private lemma card_rayPoints_le (B : Finset ℝ) (s : ℝ) :
    (rayPoints B s).card ≤ B.card := by
  have hinj : Set.InjOn Prod.fst (rayPoints B s : Set (ℝ × ℝ)) := by
    intro p hp q hq hfst
    simp only [mem_coe, rayPoints, mem_filter] at hp hq
    ext
    · exact hfst
    · rw [hp.2, hq.2, hfst]
  have hsub : (rayPoints B s).image Prod.fst ⊆ B := by
    intro x hx
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    simp only [rayPoints, mem_filter, mem_product] at hp
    exact hp.1.1
  calc (rayPoints B s).card = ((rayPoints B s).image Prod.fst).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ B.card := card_le_card hsub

/-- On two strictly ordered slopes `s₁ < s₂`, vector addition `L_{s₁} × L_{s₂} → (B+B) × (B+B)`
is injective. -/
private lemma ray_add_injOn (B : Finset ℝ) {s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    Set.InjOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
      ((rayPoints B s₁ ×ˢ rayPoints B s₂ : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
        Set ((ℝ × ℝ) × (ℝ × ℝ))) := by
  intro a ha b hb heq
  simp only [mem_coe, mem_product, rayPoints, mem_filter] at ha hb
  have hx : a.1.1 + a.2.1 = b.1.1 + b.2.1 := congrArg Prod.fst heq
  have hy : a.1.2 + a.2.2 = b.1.2 + b.2.2 := congrArg Prod.snd heq
  have ha1 : a.1.2 = s₁ * a.1.1 := ha.1.2
  have ha2 : a.2.2 = s₂ * a.2.1 := ha.2.2
  have hb1 : b.1.2 = s₁ * b.1.1 := hb.1.2
  have hb2 : b.2.2 = s₂ * b.2.1 := hb.2.2
  have hdiff : (s₂ - s₁) * (a.2.1 - b.2.1) = 0 := by
    linear_combination hy - ha1 - ha2 + hb1 + hb2 - s₁ * hx
  have hsne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  have h21 : a.2.1 = b.2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsne)
  have h11 : a.1.1 = b.1.1 := by linarith
  have h12 : a.1.2 = b.1.2 := by rw [ha1, hb1, h11]
  have h22 : a.2.2 = b.2.2 := by rw [ha2, hb2, h21]
  ext <;> assumption

/-- Every vector sum `(u, v)` of a point on ray `s₁` and a point on ray `s₂` (with `s₁ < s₂`,
in the positive quadrant) satisfies `0 < u` and strictly lies in the open sector
`s₁ * u < v < s₂ * u`. -/
private lemma ray_add_sector (B : Finset ℝ) (hpos : ∀ b ∈ B, 0 < b) {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    {p q : ℝ × ℝ} (hp : p ∈ rayPoints B s₁) (hq : q ∈ rayPoints B s₂) :
    0 < p.1 + q.1 ∧ s₁ * (p.1 + q.1) < p.2 + q.2 ∧ p.2 + q.2 < s₂ * (p.1 + q.1) := by
  simp only [rayPoints, mem_filter, mem_product] at hp hq
  have hx1 : 0 < p.1 := hpos p.1 hp.1.1
  have hx2 : 0 < q.1 := hpos q.1 hq.1.1
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hp.2, hq.2]; nlinarith
  · rw [hp.2, hq.2]; nlinarith

/-- Solymosi's sector-sumset bound: if `D` is a finite set of slopes each containing at least
`M` points of `B × B`, then `|D| * M^2 ≤ 2 * |B + B|^2`. -/
private lemma solymosi_sector_bound (B : Finset ℝ) (hB : B.Nonempty) (hpos : ∀ b ∈ B, 0 < b)
    (D : Finset ℝ) (M : ℕ) (hM : ∀ s ∈ D, M ≤ (rayPoints B s).card) :
    D.card * M ^ 2 ≤ 2 * (B + B).card ^ 2 := by
  set m := D.card with hm_def
  by_cases hm0 : m = 0
  · simp [hm0]
  by_cases hm1 : m = 1
  · have hDne : D.Nonempty := card_pos.mp (by omega)
    obtain ⟨s, hs⟩ := hDne
    have hMB : M ≤ (B + B).card :=
      le_trans (hM s hs) (le_trans (card_rayPoints_le B s) (card_le_card_add_self B hB))
    have hsq : M ^ 2 ≤ (B + B).card ^ 2 := Nat.pow_le_pow_left hMB 2
    rw [hm1, one_mul]
    omega
  have hm2 : 2 ≤ m := by omega
  -- Order the slopes strictly increasingly: `f : Fin m ↪o ℝ` with range `D`.
  let f : Fin m ↪o ℝ := D.orderEmbOfFin hm_def.symm
  have hf_mem : ∀ i : Fin m, f i ∈ D := fun i => orderEmbOfFin_mem D hm_def.symm i
  -- For each adjacent pair `i : Fin (m - 1)`, form the vector sumset `P i ⊆ (B + B) × (B + B)`.
  let i0 : Fin (m - 1) → Fin m := fun i => ⟨i.1, by omega⟩
  let i1 : Fin (m - 1) → Fin m := fun i => ⟨i.1 + 1, by omega⟩
  let P : Fin (m - 1) → Finset (ℝ × ℝ) := fun i =>
    (rayPoints B (f (i0 i)) ×ˢ rayPoints B (f (i1 i))).image
      (fun pq => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
  -- (a) Each `P i ⊆ (B + B) × (B + B)`.
  have hP_sub : ∀ i : Fin (m - 1), P i ⊆ (B + B) ×ˢ (B + B) := by
    intro i uv huv
    rcases mem_image.mp huv with ⟨pq, hpq, rfl⟩
    simp only [mem_product, rayPoints, mem_filter] at hpq ⊢
    exact ⟨add_mem_add hpq.1.1.1 hpq.2.1.1, add_mem_add hpq.1.1.2 hpq.2.1.2⟩
  -- (b) Each `P i` has cardinality at least `M^2`.
  have hP_card : ∀ i : Fin (m - 1), M ^ 2 ≤ (P i).card := by
    intro i
    have hlt : f (i0 i) < f (i1 i) := f.strictMono (by show (i0 i).1 < (i1 i).1; simp [i0, i1])
    rw [card_image_of_injOn (ray_add_injOn B hlt), card_product, sq]
    exact Nat.mul_le_mul (hM _ (hf_mem (i0 i))) (hM _ (hf_mem (i1 i)))
  -- (c) The sets `P i` are pairwise disjoint because they occupy disjoint open slope sectors.
  have hP_disj : Set.PairwiseDisjoint (univ : Finset (Fin (m - 1))) P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro uv huv_i huv_j
    rcases mem_image.mp huv_i with ⟨pq, hpq, rfl⟩
    rcases mem_image.mp huv_j with ⟨rs, hrs, heq⟩
    simp only [mem_product] at hpq hrs
    have hlt_i : f (i0 i) < f (i1 i) := f.strictMono (by show (i0 i).1 < (i1 i).1; simp [i0, i1])
    have hlt_j : f (i0 j) < f (i1 j) := f.strictMono (by show (i0 j).1 < (i1 j).1; simp [i0, i1])
    have hi_sec := ray_add_sector B hpos hlt_i hpq.1 hpq.2
    have hj_sec := ray_add_sector B hpos hlt_j hrs.1 hrs.2
    have hx_eq : rs.1.1 + rs.2.1 = pq.1.1 + pq.2.1 := congrArg Prod.fst heq
    have hy_eq : rs.1.2 + rs.2.2 = pq.1.2 + pq.2.2 := congrArg Prod.snd heq
    rw [hx_eq, hy_eq] at hj_sec
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : f (i1 i) ≤ f (i0 j) := f.monotone (by
        show (i1 i).1 ≤ (i0 j).1
        have : i.1 < j.1 := hlt
        simp only [i1, i0]; omega)
      nlinarith
    · have hle : f (i1 j) ≤ f (i0 i) := f.monotone (by
        show (i1 j).1 ≤ (i0 i).1
        have : j.1 < i.1 := hgt
        simp only [i1, i0]; omega)
      nlinarith
  -- Sum cardinalities over the disjoint union inside `(B + B) × (B + B)`.
  have hunion : (m - 1) * M ^ 2 ≤ (B + B).card ^ 2 := by
    calc (m - 1) * M ^ 2
        = ∑ _i ∈ (univ : Finset (Fin (m - 1))), M ^ 2 := by simp
      _ ≤ ∑ i ∈ (univ : Finset (Fin (m - 1))), (P i).card :=
          sum_le_sum fun i _ => hP_card i
      _ = ((univ : Finset (Fin (m - 1))).biUnion P).card :=
          (card_biUnion (fun i hi j hj hij => hP_disj hi hj hij)).symm
      _ ≤ ((B + B) ×ˢ (B + B)).card :=
          card_le_card (biUnion_subset.mpr fun i _ => hP_sub i)
      _ = (B + B).card ^ 2 := by rw [card_product, sq]
  have hm_le : m ≤ 2 * (m - 1) := by omega
  calc m * M ^ 2 ≤ 2 * (m - 1) * M ^ 2 := Nat.mul_le_mul_right _ hm_le
    _ = 2 * ((m - 1) * M ^ 2) := by ring
    _ ≤ 2 * (B + B).card ^ 2 := Nat.mul_le_mul_left 2 hunion

/-- Multiplicative energy equals ratio-slope energy for positive sets `B ⊆ (0, ∞)`:
`∑ p ∈ B * B, r_*(p)^2 = ∑ s ∈ Q, |L_s|^2`. -/
private lemma mul_energy_eq_ratio_energy (B : Finset ℝ) (hpos : ∀ b ∈ B, 0 < b) :
    ∑ p ∈ B * B, ((B ×ˢ B).filter (fun q => q.1 * q.2 = p)).card ^ 2 =
      ∑ s ∈ (B ×ˢ B).image (fun p => p.2 / p.1), (rayPoints B s).card ^ 2 := by
  set Q := (B ×ˢ B).image (fun p => p.2 / p.1)
  -- Express LHS as cardinality of multiplicative quadruples in `(B × B) × (B × B)`.
  have hLHS : ∑ p ∈ B * B, ((B ×ˢ B).filter (fun q => q.1 * q.2 = p)).card ^ 2 =
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2)).card := by
    have hdisj : Set.PairwiseDisjoint ((B * B : Finset ℝ) : Set ℝ)
        (fun p => ((B ×ˢ B).filter (fun q => q.1 * q.2 = p)) ×ˢ
                  ((B ×ˢ B).filter (fun q => q.1 * q.2 = p))) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_product, mem_filter] at hx₁ hx₂
      exact hne (hx₁.1.2.symm.trans hx₂.1.2)
    have hbiU : (B * B).biUnion (fun p =>
        ((B ×ˢ B).filter (fun q => q.1 * q.2 = p)) ×ˢ
        ((B ×ˢ B).filter (fun q => q.1 * q.2 = p))) =
        ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2) := by
      ext q
      simp only [mem_biUnion, mem_product, mem_filter]
      constructor
      · rintro ⟨p, _, ⟨hq1, hp1⟩, ⟨hq2, hp2⟩⟩
        exact ⟨⟨hq1, hq2⟩, hp1.trans hp2.symm⟩
      · rintro ⟨⟨hq1, hq2⟩, heq⟩
        refine ⟨q.1.1 * q.1.2, mul_mem_mul hq1.1 hq1.2, ⟨hq1, rfl⟩, ⟨hq2, heq.symm⟩⟩
    rw [← hbiU, card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hdisj hp₁ hp₂ hne)]
    refine sum_congr rfl fun p _ => ?_
    rw [card_product, sq]
  -- Express RHS as cardinality of ratio quadruples in `(B × B) × (B × B)`.
  have hRHS : ∑ s ∈ Q, (rayPoints B s).card ^ 2 =
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.2 * q.2.1 = q.2.2 * q.1.1)).card := by
    have hdisj : Set.PairwiseDisjoint ((Q : Finset ℝ) : Set ℝ)
        (fun s => rayPoints B s ×ˢ rayPoints B s) := by
      intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_product, rayPoints, mem_filter] at hx₁ hx₂
      have hxpos : x.1.1 ≠ 0 := ne_of_gt (hpos x.1.1 hx₁.1.1.1)
      have heq : s₁ * x.1.1 = s₂ * x.1.1 := hx₁.1.2.symm.trans hx₂.1.2
      exact hne (mul_right_cancel₀ hxpos heq)
    have hbiU : Q.biUnion (fun s => rayPoints B s ×ˢ rayPoints B s) =
        ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.2 * q.2.1 = q.2.2 * q.1.1) := by
      ext q
      simp only [mem_biUnion, mem_product, rayPoints, mem_filter]
      constructor
      · rintro ⟨s, _, ⟨hq1, hs1⟩, ⟨hq2, hs2⟩⟩
        refine ⟨⟨hq1, hq2⟩, ?_⟩
        rw [hs1, hs2]; ring
      · rintro ⟨⟨hq1, hq2⟩, heq⟩
        have hx1 : q.1.1 ≠ 0 := ne_of_gt (hpos q.1.1 hq1.1)
        refine ⟨q.1.2 / q.1.1, mem_image.mpr ⟨q.1, mem_product.mpr hq1, rfl⟩,
          ⟨hq1, (div_mul_cancel₀ q.1.2 hx1).symm⟩, ⟨hq2, ?_⟩⟩
        rw [div_mul_eq_mul_div, eq_div_iff hx1]
        linarith
    rw [← hbiU, card_biUnion (fun s₁ hs₁ s₂ hs₂ hne => hdisj hs₁ hs₂ hne)]
    refine sum_congr rfl fun s _ => ?_
    rw [card_product, sq]
  rw [hLHS, hRHS]
  -- Explicit bijection `((a, b), (c, d)) ↦ ((c, a), (b, d))`.
  refine card_bij (fun q _ => ((q.2.1, q.1.1), (q.1.2, q.2.2))) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_product] at hq ⊢
    exact ⟨⟨⟨hq.1.2.1, hq.1.1.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, by linarith⟩
  · intro q₁ _ q₂ _ h
    have h1 := congrArg (fun x => x.1.2) h
    have h2 := congrArg (fun x => x.2.1) h
    have h3 := congrArg (fun x => x.1.1) h
    have h4 := congrArg (fun x => x.2.2) h
    ext <;> assumption
  · intro r hr
    simp only [mem_filter, mem_product] at hr
    refine ⟨((r.1.2, r.2.1), (r.1.1, r.2.2)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨⟨hr.1.1.2, hr.1.2.1⟩, ⟨hr.1.1.1, hr.1.2.2⟩⟩, by linarith⟩

/-- Solymosi's (2009) multiplicative-energy sum-product inequality for finite positive sets
`B ⊆ (0, ∞)`:
`|B|^4 ≤ 8 * (Nat.log 2 |B| + 1) * |B * B| * |B + B|^2`. -/
theorem solymosi_sum_product_pos (B : Finset ℝ) (hB : B.Nonempty) (hpos : ∀ b ∈ B, 0 < b) :
    B.card ^ 4 ≤ 8 * (Nat.log 2 B.card + 1) * (B * B).card * (B + B).card ^ 2 := by
  set N := B.card with hN_def
  set Q := (B ×ˢ B).image (fun p => p.2 / p.1) with hQ_def
  set E := ∑ s ∈ Q, (rayPoints B s).card ^ 2 with hE_def
  -- Step 1: Cauchy–Schwarz gives `N^4 ≤ |B * B| * E`.
  have hCS : N ^ 4 ≤ (B * B).card * E := by
    have hsum : ∑ p ∈ B * B, ((B ×ˢ B).filter (fun q => q.1 * q.2 = p)).card = N ^ 2 := by
      have hdisj : Set.PairwiseDisjoint ((B * B : Finset ℝ) : Set ℝ)
          (fun p => (B ×ˢ B).filter (fun q => q.1 * q.2 = p)) := by
        intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        simp only [mem_filter] at hq₁ hq₂
        exact hne (hq₁.2.symm.trans hq₂.2)
      have hbiU : (B * B).biUnion (fun p => (B ×ˢ B).filter (fun q => q.1 * q.2 = p)) = B ×ˢ B := by
        ext q
        simp only [mem_biUnion, mem_filter, mem_product]
        constructor
        · rintro ⟨_, _, hq, _⟩; exact hq
        · intro hq; exact ⟨q.1 * q.2, mul_mem_mul hq.1 hq.2, hq, rfl⟩
      rw [← card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hdisj hp₁ hp₂ hne), hbiU, card_product, sq]
    have hsq := sq_sum_le_card_mul_sum_sq_nat (B * B)
      (fun p => ((B ×ˢ B).filter (fun q => q.1 * q.2 = p)).card)
    rw [hsum, ← pow_mul, mul_energy_eq_ratio_energy B hpos] at hsq
    simpa [E, Q] using hsq
  -- Step 2: Dyadic pigeonholing on `s ∈ Q` into `Nat.log 2 N + 1` buckets.
  set k := Nat.log 2 N
  let D : ℕ → Finset ℝ := fun j => Q.filter (fun s => Nat.log 2 (rayPoints B s).card = j)
  have hQ_part : ∑ s ∈ Q, (rayPoints B s).card ^ 2 =
      ∑ j ∈ range (k + 1), ∑ s ∈ D j, (rayPoints B s).card ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun s => Nat.log 2 (rayPoints B s).card)
      (t := range (k + 1))]
    intro s _
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (card_rayPoints_le B s)
  -- Pick the bucket `j ∈ range (k + 1)` maximizing `∑ s ∈ D j, |L_s|^2`.
  have hrange_ne : (range (k + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos k)⟩
  obtain ⟨j, hj_mem, hj_max⟩ := exists_max_image (range (k + 1))
    (fun j => ∑ s ∈ D j, (rayPoints B s).card ^ 2) hrange_ne
  have hpigeon : E ≤ (k + 1) * ∑ s ∈ D j, (rayPoints B s).card ^ 2 := by
    calc E = ∑ i ∈ range (k + 1), ∑ s ∈ D i, (rayPoints B s).card ^ 2 := hQ_part
      _ ≤ ∑ _i ∈ range (k + 1), ∑ s ∈ D j, (rayPoints B s).card ^ 2 :=
          sum_le_sum fun i hi => hj_max i hi
      _ = (k + 1) * ∑ s ∈ D j, (rayPoints B s).card ^ 2 := by simp
  -- Every `s ∈ D j` has `2^j ≤ |L_s| < 2 * 2^j`, hence `|L_s|^2 ≤ 4 * (2^j)^2`.
  have hD_bounds : ∀ s ∈ D j, 2 ^ j ≤ (rayPoints B s).card ∧ (rayPoints B s).card < 2 * 2 ^ j := by
    intro s hs
    simp only [D, mem_filter] at hs
    rcases mem_image.mp hs.1 with ⟨p, hp, rfl⟩
    have hpos_card : (rayPoints B (p.2 / p.1)).card ≠ 0 := by
      refine card_ne_zero.mpr ⟨p, ?_⟩
      simp only [rayPoints, mem_filter]
      refine ⟨hp, ?_⟩
      have hx : p.1 ≠ 0 := ne_of_gt (hpos p.1 (mem_product.mp hp).1)
      exact (div_mul_cancel₀ p.2 hx).symm
    have hlog := hs.2
    constructor
    · rw [← hlog]
      exact Nat.pow_log_le_self 2 hpos_card
    · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (rayPoints B (p.2 / p.1)).card
      rw [hlog, pow_succ'] at hlt
      exact hlt
  have hbucket_le : ∑ s ∈ D j, (rayPoints B s).card ^ 2 ≤ (D j).card * (4 * (2 ^ j) ^ 2) := by
    calc ∑ s ∈ D j, (rayPoints B s).card ^ 2
        ≤ ∑ _s ∈ D j, (4 * (2 ^ j) ^ 2) := by
          refine sum_le_sum fun s hs => ?_
          have hlt := (hD_bounds s hs).2
          have hle : (rayPoints B s).card ≤ 2 * 2 ^ j := le_of_lt hlt
          calc (rayPoints B s).card ^ 2 ≤ (2 * 2 ^ j) ^ 2 := Nat.pow_le_pow_left hle 2
            _ = 4 * (2 ^ j) ^ 2 := by ring
      _ = (D j).card * (4 * (2 ^ j) ^ 2) := by simp
  -- Step 3: Solymosi's sector sumset bound gives `|D j| * (2^j)^2 ≤ 2 * |B + B|^2`.
  have hsec : (D j).card * (2 ^ j) ^ 2 ≤ 2 * (B + B).card ^ 2 :=
    solymosi_sector_bound B hB hpos (D j) (2 ^ j) (fun s hs => (hD_bounds s hs).1)
  have hE_le : E ≤ 8 * (k + 1) * (B + B).card ^ 2 := by
    calc E ≤ (k + 1) * ∑ s ∈ D j, (rayPoints B s).card ^ 2 := hpigeon
      _ ≤ (k + 1) * ((D j).card * (4 * (2 ^ j) ^ 2)) := Nat.mul_le_mul_left _ hbucket_le
      _ = 4 * (k + 1) * ((D j).card * (2 ^ j) ^ 2) := by ring
      _ ≤ 4 * (k + 1) * (2 * (B + B).card ^ 2) := Nat.mul_le_mul_left _ hsec
      _ = 8 * (k + 1) * (B + B).card ^ 2 := by ring
  -- Step 4: Combine Cauchy–Schwarz with the Solymosi energy bound.
  calc N ^ 4 ≤ (B * B).card * E := hCS
    _ ≤ (B * B).card * (8 * (k + 1) * (B + B).card ^ 2) := Nat.mul_le_mul_left _ hE_le
    _ = 8 * (k + 1) * (B * B).card * (B + B).card ^ 2 := by ring

/-- Reduction from arbitrary finite nonempty `A ⊆ ℝ` to a positive subset `B ⊆ (0, ∞)` of size
at least `|A| / 3` (when `|A| ≥ 3`). -/
private lemma exists_pos_subset_of_card_ge_three (A : Finset ℝ) (hA : 3 ≤ A.card) :
    ∃ B : Finset ℝ, B.Nonempty ∧ (∀ b ∈ B, 0 < b) ∧
      A.card ≤ 3 * B.card ∧ B.card ≤ A.card ∧
      (B + B).card ≤ (A + A).card ∧ (B * B).card ≤ (A * A).card := by
  let Apos := A.filter (fun x => 0 < x)
  let Aneg := A.filter (fun x => x < 0)
  let Azero := A.filter (fun x => x = 0)
  have hzero_le : Azero.card ≤ 1 := by
    have hsub : Azero ⊆ {0} := fun x hx => by
      simp only [Azero, mem_filter, mem_singleton] at hx ⊢
      exact hx.2
    exact le_trans (card_le_card hsub) (by simp)
  have hsplit : A.card ≤ Apos.card + Aneg.card + Azero.card := by
    have hsub : A ⊆ Apos ∪ Aneg ∪ Azero := by
      intro x hx
      simp only [mem_union, Apos, Aneg, Azero, mem_filter]
      rcases lt_trichotomy x 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · exact Or.inr ⟨hx, heq⟩
      · exact Or.inl (Or.inl ⟨hx, hgt⟩)
    calc A.card ≤ (Apos ∪ Aneg ∪ Azero).card := card_le_card hsub
      _ ≤ (Apos ∪ Aneg).card + Azero.card := card_union_le _ _
      _ ≤ Apos.card + Aneg.card + Azero.card := Nat.add_le_add_right (card_union_le _ _) _
  by_cases hcmp : Aneg.card ≤ Apos.card
  · have h3 : A.card ≤ 3 * Apos.card := by omega
    have hne : Apos.Nonempty := card_pos.mp (by omega)
    have hsubA : Apos ⊆ A := filter_subset _ _
    refine ⟨Apos, hne, fun b hb => (mem_filter.mp hb).2, h3, card_le_card hsubA,
      card_le_card (add_subset_add hsubA hsubA), card_le_card (mul_subset_mul hsubA hsubA)⟩
  · have h3 : A.card ≤ 3 * Aneg.card := by omega
    let B := Aneg.image (fun x => -x)
    have hB_card : B.card = Aneg.card := card_image_of_injective Aneg neg_injective
    have hne : B.Nonempty := card_pos.mp (by omega)
    have hsubA : Aneg ⊆ A := filter_subset _ _
    have hB_pos : ∀ b ∈ B, 0 < b := by
      intro b hb
      rcases mem_image.mp hb with ⟨x, hx, rfl⟩
      exact neg_pos.mpr (mem_filter.mp hx).2
    have hB_add : (B + B).card ≤ (A + A).card := by
      have hsub : B + B ⊆ (Aneg + Aneg).image (fun x => -x) := by
        intro z hz
        rcases mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
        rcases mem_image.mp hu with ⟨x, hx, rfl⟩
        rcases mem_image.mp hv with ⟨y, hy, rfl⟩
        exact mem_image.mpr ⟨x + y, add_mem_add hx hy, by ring⟩
      calc (B + B).card ≤ ((Aneg + Aneg).image (fun x => -x)).card := card_le_card hsub
        _ = (Aneg + Aneg).card := card_image_of_injective _ neg_injective
        _ ≤ (A + A).card := card_le_card (add_subset_add hsubA hsubA)
    have hB_mul : (B * B).card ≤ (A * A).card := by
      have hsub : B * B ⊆ Aneg * Aneg := by
        intro z hz
        rcases mem_mul.mp hz with ⟨u, hu, v, hv, rfl⟩
        rcases mem_image.mp hu with ⟨x, hx, rfl⟩
        rcases mem_image.mp hv with ⟨y, hy, rfl⟩
        have hxy : (-x) * (-y) = x * y := by ring
        rw [hxy]
        exact mul_mem_mul hx hy
      exact le_trans (card_le_card hsub) (card_le_card (mul_subset_mul hsubA hsubA))
    refine ⟨B, hne, hB_pos, by omega, by rw [hB_card]; exact card_le_card hsubA, hB_add, hB_mul⟩

/-- Explicit Solymosi (2009) sum-product inequality for every finite nonempty set `A ⊆ ℝ`:
`|A|^4 ≤ 648 * (Nat.log 2 |A| + 1) * (max |A + A| |A * A|)^3`. -/
theorem solymosi_sum_product_explicit (A : Finset ℝ) (hA : A.Nonempty) :
    A.card ^ 4 ≤ 648 * (Nat.log 2 A.card + 1) * (max (A + A).card (A * A).card) ^ 3 := by
  set K := max (A + A).card (A * A).card with hK_def
  by_cases hsmall : A.card < 3
  · have hAK : A.card ≤ K := le_trans (card_le_card_add_self A hA) (le_max_left _ _)
    have hpos1 : 1 ≤ A.card := card_pos.mpr hA
    have hlog : 1 ≤ Nat.log 2 A.card + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hA_le : A.card ^ 4 ≤ 16 := by
      have : A.card ≤ 2 := by omega
      calc A.card ^ 4 ≤ 2 ^ 4 := Nat.pow_le_pow_left this 4
        _ = 16 := by norm_num
    have hK_pos : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K (by omega)
    calc A.card ^ 4 ≤ 16 := hA_le
      _ ≤ 648 * 1 * 1 := by norm_num
      _ ≤ 648 * (Nat.log 2 A.card + 1) * K ^ 3 := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 648 hlog) hK_pos
  · have h3 : 3 ≤ A.card := by omega
    obtain ⟨B, hBne, hBpos, hA3B, hBA, hBadd, hBmul⟩ := exists_pos_subset_of_card_ge_three A h3
    have hsol := solymosi_sum_product_pos B hBne hBpos
    have hlog_le : Nat.log 2 B.card + 1 ≤ Nat.log 2 A.card + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right hBA) 1
    have haddK : (B + B).card ≤ K := le_trans hBadd (le_max_left _ _)
    have hmulK : (B * B).card ≤ K := le_trans hBmul (le_max_right _ _)
    have hB4 : B.card ^ 4 ≤ 8 * (Nat.log 2 A.card + 1) * K ^ 3 := by
      calc B.card ^ 4
          ≤ 8 * (Nat.log 2 B.card + 1) * (B * B).card * (B + B).card ^ 2 := hsol
        _ ≤ 8 * (Nat.log 2 A.card + 1) * K * K ^ 2 := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left haddK 2)
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 hlog_le) hmulK
        _ = 8 * (Nat.log 2 A.card + 1) * K ^ 3 := by ring
    calc A.card ^ 4 ≤ (3 * B.card) ^ 4 := Nat.pow_le_pow_left hA3B 4
      _ = 81 * B.card ^ 4 := by ring
      _ ≤ 81 * (8 * (Nat.log 2 A.card + 1) * K ^ 3) := Nat.mul_le_mul_left 81 hB4
      _ = 648 * (Nat.log 2 A.card + 1) * K ^ 3 := by ring

end Erdos52
