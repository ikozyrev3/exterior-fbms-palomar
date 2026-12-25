module

public import SteklovLean.Realization.Analytic.Holder.CircleDerivatives

@[expose] public section

/-! # Hölder bounds for the actual first circle harmonics
A shortest representative of the quotient difference transfers the real-line
Lipschitz bound to the circle metric. Boundedness then gives Hölder constant
two for every exponent between zero and one, without a metric assumption.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

/-- A real-line distance bound for a lifted function descends to the actual
quotient-circle metric by the shortest representative formula. -/
theorem circle_dist_bound_of_lift (T : ℝ) (f : AddCircle T → ℝ)
    (hf : ∀ a b : ℝ, |f (a : AddCircle T) - f (b : AddCircle T)| ≤ |a - b|)
    (x y : AddCircle T) : |f x - f y| ≤ dist x y := by
  induction x using QuotientAddGroup.induction_on with | H a => ?_
  induction y using QuotientAddGroup.induction_on with | H b => ?_
  let r : ℤ := round (T⁻¹ * (a - b))
  let a' : ℝ := a - (r : ℝ) * T
  have hr : (((r : ℝ) * T : ℝ) : AddCircle T) = 0 := by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  have ha : (a' : AddCircle T) = (a : AddCircle T) := by
    change ((a - (r : ℝ) * T : ℝ) : AddCircle T) = _
    rw [AddCircle.coe_sub, hr, sub_zero]
  have hd : |a' - b| = dist (a : AddCircle T) (b : AddCircle T) := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
    congr 1
    dsimp [a', r]
    ring
  have h := hf a' b
  rw [ha, hd] at h
  exact h

theorem unitCircleCosine_dist_bound (x y : AddCircle (2 * Real.pi)) :
    |circleCosine (2 * Real.pi) 1 x - circleCosine (2 * Real.pi) 1 y| ≤ dist x y := by
  apply circle_dist_bound_of_lift
  intro a b
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Set.univ) => (Steklov.Realization.Analytic.Neck.hasDerivAt_unitCircleCosine 1 t).hasDerivWithinAt)
    (fun t (_ : t ∈ Set.univ) => by
      simpa only [Int.cast_one, neg_one_mul, Real.norm_eq_abs, abs_neg] using abs_circleSine_le_one (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi)))
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

theorem unitCircleSine_dist_bound (x y : AddCircle (2 * Real.pi)) :
    |circleSine (2 * Real.pi) 1 x - circleSine (2 * Real.pi) 1 y| ≤ dist x y := by
  apply circle_dist_bound_of_lift
  intro a b
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Set.univ) => (Steklov.Realization.Analytic.Neck.hasDerivAt_unitCircleSine 1 t).hasDerivWithinAt)
    (fun t (_ : t ∈ Set.univ) => by
      simpa only [Int.cast_one, one_mul, Real.norm_eq_abs] using abs_circleCosine_le_one (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi)))
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

theorem holder_of_bounded_lipschitz {X : Type*} [MetricSpace X] (f : X → ℝ)
    (hb : ∀ x, |f x| ≤ 1) (hl : ∀ x y, |f x - f y| ≤ dist x y)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (x y : X) :
    |f x - f y| ≤ 2 * dist x y ^ (α : ℝ) := by
  by_cases hd : dist x y ≤ 1
  · have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg : 0 ≤ dist x y) hd α.coe_nonneg hα
    nlinarith only [hl x y, hp, Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y) (α : ℝ)]
  · have h1 := Real.one_le_rpow (le_of_not_ge hd) α.coe_nonneg
    have ht := abs_add_le (f x) (-f y)
    simp only [← sub_eq_add_neg, abs_neg] at ht
    linarith only [ht, hb x, hb y, h1]

theorem unitCircleCosine_holder (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (x y : AddCircle (2 * Real.pi)) :
    |circleCosine (2 * Real.pi) 1 x - circleCosine (2 * Real.pi) 1 y| ≤ 2 * dist x y ^ (α : ℝ) :=
  holder_of_bounded_lipschitz _ (abs_circleCosine_le_one _ 1) unitCircleCosine_dist_bound α hα x y

theorem unitCircleSine_holder (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (x y : AddCircle (2 * Real.pi)) :
    |circleSine (2 * Real.pi) 1 x - circleSine (2 * Real.pi) 1 y| ≤ 2 * dist x y ^ (α : ℝ) :=
  holder_of_bounded_lipschitz _ (abs_circleSine_le_one _ 1) unitCircleSine_dist_bound α hα x y

end Steklov.Realization.Analytic.Holder
