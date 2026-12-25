module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonLiftHolder
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift

@[expose] public section

/-! # No-loss Hölder bounds in the actual quotient-circle metric -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Holder
open Set Filter
local instance localInstance_f8f9cd89_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem conjugatePoisson_circle_holder {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) (r : Ioi (0 : ℝ)) (hr1 : r.val < 1)
    (θ φ : AddCircle (2 * Real.pi)) :
    |circleConjugatePoissonClosed hα0 q (r, θ) - circleConjugatePoissonClosed hα0 q (r, φ)| ≤
      conjugateHolderSeminormConstant α * ‖q‖ * dist θ φ ^ (α : ℝ) := by
  obtain ⟨h, he, hd⟩ := exists_circle_difference_lift θ φ
  have hb := conjugatePoisson_real_shift_holder hα0 hα1 q (r, θ) hr1 h
  rw [he, hd] at hb
  simpa only [abs_sub_comm] using! hb

/-- The genuine boundary singular transform preserves the original Hölder
exponent, by passing the radius-uniform intrinsic estimate to its true limit. -/
theorem circleConjugatePoissonBoundary_holder {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) (θ φ : AddCircle (2 * Real.pi)) :
    |circleConjugatePoissonBoundary hα0 q θ - circleConjugatePoissonBoundary hα0 q φ| ≤
      conjugateHolderSeminormConstant α * ‖q‖ * dist θ φ ^ (α : ℝ) := by
  let R : ℝ → Ioi (0 : ℝ) := fun r => ⟨max r (1/2), by
    exact lt_of_lt_of_le (show (0 : ℝ) < 1/2 by norm_num) (le_max_right r _)⟩
  have hR : Continuous R := (continuous_id.max continuous_const).subtype_mk _
  have hR1 : R 1 = ⟨1, by norm_num⟩ := Subtype.ext (max_eq_left (by norm_num))
  have hcθ := (circleConjugatePoissonClosed hα0 q).continuous.comp (hR.prodMk (continuous_const : Continuous (fun _ : ℝ => θ)))
  have hcφ := (circleConjugatePoissonClosed hα0 q).continuous.comp (hR.prodMk (continuous_const : Continuous (fun _ : ℝ => φ)))
  have hlim : Tendsto (fun r : ℝ => |circleConjugatePoissonClosed hα0 q (R r, θ) -
      circleConjugatePoissonClosed hα0 q (R r, φ)|) (𝓝[<] 1)
      (𝓝 |circleConjugatePoissonBoundary hα0 q θ - circleConjugatePoissonBoundary hα0 q φ|) := by
    simpa only [Function.comp_def, Pi.sub_apply, hR1, circleConjugatePoissonBoundary, ContinuousMap.curry_apply] using!
      (((hcθ.sub hcφ).abs).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (show (1/2 : ℝ) < 1 by norm_num)] with r hr
  have hr0 : 0 < r := by linarith [hr.1]
  have hre : R r = ⟨r, hr0⟩ := Subtype.ext (max_eq_left hr.1.le)
  rw [hre]
  exact conjugatePoisson_circle_holder hα0 hα1 q ⟨r, hr0⟩ hr.2 θ φ


end Steklov.Realization.Analytic.Holder
