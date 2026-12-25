module

public import SteklovLean.Realization.Analytic.NeckHigherBoundaryPoissonDensities

@[expose] public section

/-! The genuine coupled densities of higher Hessian data have no low modes. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_8d68f97a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckCrossPoissonCLM_moment {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0)
    (q : CircleHolderMeanZero α) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α (neckCrossPoissonCLM hS α q).val) =
      Real.exp (-(2*S))^n*continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α q.val) := by
  have he : sourceToContinuousCLM α (neckCrossPoissonCLM hS α q).val =
      circlePoissonFamily (Real.exp (-(2*S))) (sourceToContinuousCLM α q.val) := by
    ext θ
    exact neckCrossPoissonCLM_values hS α q θ
  rw [he]
  exact angularMoment_circlePoissonFamily (Real.exp_pos _).le (by
    have h := exp_neg_two_mul_le_third hS
    linarith) _ n sine

theorem higherHessianBoundaryDensityPair_first_moments {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (sine : Bool) :
    continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α (higherHessianBoundaryDensityPair hS hα0 hα1 q).1.val) = 0 ∧
      continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α (higherHessianBoundaryDensityPair hS hα0 hα1 q).2.val) = 0 := by
  let F : CircleHolderMeanZero α → ℝ := fun z => continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α z.val)
  have h0 := congrArg F (neckBoundaryPoissonInverse_left_equation hS α (higherHessianBoundaryDataPair hS hα0 hα1 q))
  have h1 := congrArg F (neckBoundaryPoissonInverse_right_equation hS α (higherHessianBoundaryDataPair hS hα0 hα1 q))
  change continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α
    ((higherHessianBoundaryDensityPair hS hα0 hα1 q).1.val+
      (neckCrossPoissonCLM hS α (higherHessianBoundaryDensityPair hS hα0 hα1 q).2).val)) =
    continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α (higherHessianBoundaryTrace hS hα0 hα1 q (-S))) at h0
  change continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α
    ((higherHessianBoundaryDensityPair hS hα0 hα1 q).2.val+
      (neckCrossPoissonCLM hS α (higherHessianBoundaryDensityPair hS hα0 hα1 q).1).val)) =
    continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α (higherHessianBoundaryTrace hS hα0 hα1 q S)) at h1
  have hlow (s : ℝ) : continuousAngularMomentCLM sine 1
      (sourceToContinuousCLM α (higherHessianBoundaryTrace hS hα0 hα1 q s)) = 0 := by
    simpa only [Nat.cast_one] using! higherHessianBoundaryTrace_low_moment hS hα0 hα1 q s sine ⟨1,by decide⟩
  have hcross (z : CircleHolderMeanZero α) : continuousAngularMomentCLM sine 1
      (sourceToContinuousCLM α (neckCrossPoissonCLM hS α z).val) =
      Real.exp (-(2*S))*continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α z.val) := by
    simpa only [Nat.cast_one,pow_one] using! neckCrossPoissonCLM_moment hS α z sine 1
  rw [map_add,map_add,hcross,hlow] at h0 h1
  have hr : 0 < Real.exp (-(2*S)) := Real.exp_pos _
  have hr1 := exp_neg_two_mul_le_third hS
  have hne : 1-(Real.exp (-(2*S)))^2 ≠ 0 := by nlinarith
  have ha : (1-(Real.exp (-(2*S)))^2)*
      continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α (higherHessianBoundaryDensityPair hS hα0 hα1 q).1.val) = 0 := by
    linear_combination h0-Real.exp (-(2*S))*h1
  have ha0 := (mul_eq_zero.mp ha).resolve_left hne
  exact ⟨ha0,by rw [ha0,mul_zero,add_zero] at h1; exact h1⟩

end Steklov.Realization.Analytic.Neck
