module

public import SteklovLean.Realization.Analytic.Holder.RectangleDerivativeEstimate
public import SteklovLean.Realization.Analytic.NeckHigherInteriorPartialDerivatives
public import SteklovLean.Realization.Analytic.NeckHigherMixedCircleHolder

@[expose] public section

/-! Radial Holder control for the original mixed Hessian in the physical interior. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_816bfceb_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

 theorem circle_dist_real_le (x y : ℝ) :
    dist (x : AddCircle (2*Real.pi)) (y : AddCircle (2*Real.pi)) ≤ |x-y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

 theorem higherInteriorMixedLift_angular_oscillation {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    {r : ℝ} (hr : r ∈ Ioo (-S) S) (θ x h : ℝ) (_hh : 0 ≤ h) (hx : x ∈ Icc θ (θ+h)) :
    |higherInteriorMixedLift hS hα0 hα1.le q (r,x)-higherInteriorMixedLift hS hα0 hα1.le q (r,θ)| ≤
      (higherMixedCircleHolderConstant α*‖q‖)*h^(α : ℝ) := by
  let r' : Icc (-S) S := ⟨r,hr.1.le,hr.2.le⟩
  have hv (y : ℝ) := higherMixedCircleHolderSource_value_interior hS hα0 hα1 q r' hr (y : AddCircle (2*Real.pi))
  change |globalFlatInteriorMixedContribution S _ r (x : AddCircle (2*Real.pi))-
    globalFlatInteriorMixedContribution S _ r (θ : AddCircle (2*Real.pi))| ≤ _
  rw [← hv x, ← hv θ]
  have hb := higherMixedContinuousCylinderField_angular_holder hS hα0 hα1 q r'
    (x : AddCircle (2*Real.pi)) (θ : AddCircle (2*Real.pi))
  have hc : 0 ≤ higherMixedCircleHolderConstant α*‖q‖ :=
    (norm_nonneg _).trans (norm_higherMixedCircleHolderSource_le hS hα0 hα1 q r')
  have hd : dist (x : AddCircle (2*Real.pi)) (θ : AddCircle (2*Real.pi)) ≤ h :=
    (circle_dist_real_le x θ).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2])
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd α.property) hc)

 theorem higherInteriorRRLift_angular_oscillation {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    {r : ℝ} (hr : r ∈ Ioo (-S) S) (θ h : ℝ) (hh : 0 ≤ h) :
    |higherInteriorRRLift hS hα0 hα1.le q (r,θ+h)-higherInteriorRRLift hS hα0 hα1.le q (r,θ)| ≤
      ‖higherClosedRadialHessianSource hS hα0 hα1 q‖*h^(α : ℝ) := by
  let r' : Icc (-S) S := ⟨r,hr.1.le,hr.2.le⟩
  have hv (y : ℝ) := higherClosedRadialHessianSource_value_interior hS hα0 hα1 q (r',(y : AddCircle (2*Real.pi))) hr
  change |globalFlatInteriorRadialContribution S _ r ((θ+h : ℝ) : AddCircle (2*Real.pi))-
    globalFlatInteriorRadialContribution S _ r (θ : AddCircle (2*Real.pi))| ≤ _
  rw [← hv (θ+h), ← hv θ]
  have hb := values_holder_bound (higherClosedRadialHessianSource hS hα0 hα1 q)
    (r',((θ+h : ℝ) : AddCircle (2*Real.pi))) (r',(θ : AddCircle (2*Real.pi)))
  have hd : dist (r',((θ+h : ℝ) : AddCircle (2*Real.pi))) (r',(θ : AddCircle (2*Real.pi))) ≤ h := by
    simp only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
    exact (circle_dist_real_le (θ+h) θ).trans (by rw [add_sub_cancel_left, abs_of_nonneg hh])
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd α.property) (norm_nonneg _))

 theorem higherInteriorMixedLift_radial_holder_of_lt {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    {s t : ℝ} (hs : s ∈ Ioo (-S) S) (ht : t ∈ Ioo (-S) S) (hst : s < t) (θ : ℝ) :
    |higherInteriorMixedLift hS hα0 hα1.le q (t,θ)-higherInteriorMixedLift hS hα0 hα1.le q (s,θ)| ≤
      (2*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖)*
        (t-s)^(α : ℝ) := by
  have hi (r : ℝ) (hr : r ∈ Icc s t) : r ∈ Ioo (-S) S := ⟨lt_of_lt_of_le hs.1 hr.1,lt_of_le_of_lt hr.2 ht.2⟩
  have hb := abs_mixed_radial_sub_le
    (R := fun r x => higherInteriorRadialLift hS hα0 q (r,x))
    (RR := fun r x => higherInteriorRRLift hS hα0 hα1.le q (r,x))
    (M := fun r x => higherInteriorMixedLift hS hα0 hα1.le q (r,x))
    hst
    (fun r hr x _ => hasDerivAt_higherInteriorRadialLift_angular hS hα0 hα1.le q (r,x) ⟨hi r hr,mem_univ _⟩)
    (fun r hr x => hasDerivAt_higherInteriorRadialLift_radial hS hα0 hα1.le q (r,x) ⟨hi r hr,mem_univ _⟩)
    (fun r hr x hx => higherInteriorMixedLift_angular_oscillation hS hα0 hα1 q (hi r hr) θ x (t-s) (sub_pos.mpr hst).le hx)
    (fun r hr => higherInteriorRRLift_angular_oscillation hS hα0 hα1 q (hi r hr) θ (t-s) (sub_pos.mpr hst).le)
  calc
    _ ≤ _ := hb
    _ = _ := by ring

theorem higherInteriorMixedLift_radial_holder {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    {s t : ℝ} (hs : s ∈ Ioo (-S) S) (ht : t ∈ Ioo (-S) S) (θ : ℝ) :
    |higherInteriorMixedLift hS hα0 hα1.le q (t,θ)-higherInteriorMixedLift hS hα0 hα1.le q (s,θ)| ≤
      (2*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖)*
        |t-s|^(α : ℝ) := by
  rcases lt_trichotomy s t with h | h | h
  · simpa only [abs_of_pos (sub_pos.mpr h)] using
      higherInteriorMixedLift_radial_holder_of_lt hS hα0 hα1 q hs ht h θ
  · subst t; simp only [sub_self, abs_zero, Real.zero_rpow (ne_of_gt hα0), mul_zero, le_refl]
  · have hb := higherInteriorMixedLift_radial_holder_of_lt hS hα0 hα1 q ht hs h θ
    rw [abs_sub_comm] at hb
    simpa only [abs_of_neg (sub_neg.mpr h), neg_sub] using hb

end Steklov.Realization.Analytic.Neck
