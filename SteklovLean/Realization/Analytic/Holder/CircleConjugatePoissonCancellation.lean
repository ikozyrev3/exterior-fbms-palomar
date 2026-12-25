module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBounds

@[expose] public section

/-! # Actual shifted-kernel cancellation and quantitative truncated integrals
Uncentered integrals through the singularity are used only at 0<r<1.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_91d9779a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem conjugateKernel_lift_odd (r x : ℝ) :
    circleConjugatePoissonKernel r ((-x : ℝ) : AddCircle (2 * Real.pi)) =
      -circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi)) := by
  rw [AddCircle.coe_neg]
  exact circleConjugatePoissonKernel_neg r _

theorem integral_conjugateKernel_symmetric (r d : ℝ) :
    (∫ x in (-d)..d, circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))) = 0 := by
  have he := intervalIntegral.integral_comp_neg (a := -d) (b := d)
    (fun x : ℝ => circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi)))
  simp_rw [conjugateKernel_lift_odd] at he
  rw [intervalIntegral.integral_neg] at he
  simp only [neg_neg] at he
  linarith

theorem integral_conjugateKernel_shifted_symmetric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (δ h : ℝ) :
    (∫ x in (-δ)..δ, circleConjugatePoissonKernel r ((x-h : ℝ) : AddCircle (2 * Real.pi))) =
      -(∫ x in (δ-h)..(δ+h), circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))) := by
  have hc : Continuous (fun x : ℝ => circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))) :=
    (continuous_circleConjugatePoissonKernel hr0 hr1).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hshift : (∫ x in (-δ)..δ, circleConjugatePoissonKernel r ((x-h : ℝ) : AddCircle (2 * Real.pi))) =
      ∫ x in (-δ-h)..(δ-h), circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi)) :=
    intervalIntegral.integral_comp_sub_right (a := -δ) (b := δ)
      (fun x : ℝ => circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))) h
  rw [hshift]
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-δ-h) (δ-h)) (hc.intervalIntegrable (δ-h) (δ+h))
  rw [show -δ-h = -(δ+h) by ring, integral_conjugateKernel_symmetric] at hi
  rw [show -δ-h = -(δ+h) by ring]
  linarith

theorem tail_kernel_bound {r δ h x : ℝ} (hr : 0 < r)
    (hsep : |h| < δ) (hπ : δ+|h| ≤ Real.pi) (hx : x ∈ uIoc (δ-h) (δ+h)) :
    ‖circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))‖ ≤ Real.pi / (δ-|h|) := by
  have hx' := uIoc_subset_uIcc hx
  have hlo : δ-|h| ≤ min (δ-h) (δ+h) := le_min (by linarith [le_abs_self h]) (by linarith [neg_abs_le h])
  have hhi : max (δ-h) (δ+h) ≤ δ+|h| := max_le (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
  have hxlow : δ-|h| ≤ x := hlo.trans hx'.1
  have hxhigh : x ≤ δ+|h| := hx'.2.trans hhi
  have hxpos : 0 < x := lt_of_lt_of_le (sub_pos.mpr hsep) hxlow
  have hbound := abs_circleConjugatePoissonKernel_coe_le_of_pos hr
    (show |x| ≤ Real.pi by rw [abs_of_pos hxpos]; exact hxhigh.trans hπ) hxpos.ne'
  rw [abs_of_pos hxpos] at hbound
  exact hbound.trans (div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.mpr hsep) hxlow)


theorem abs_integral_conjugateKernel_tail_le {r δ h : ℝ} (hr : 0 < r)
    (hsep : |h| < δ) (hπ : δ+|h| ≤ Real.pi) :
    |∫ x in (δ-h)..(δ+h), circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))| ≤
      (Real.pi / (δ-|h|)) * (2*|h|) := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => tail_kernel_bound hr hsep hπ hx)
  simpa only [show (δ+h)-(δ-h) = 2*h by ring, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using! hb

/-- The truncated shifted singular kernel has a uniform normalized bound;
its cancellation is derived before taking absolute values. -/
theorem abs_normalized_integral_conjugateKernel_shifted_le {r δ h : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hsep : |h| < δ) (hπ : δ+|h| ≤ Real.pi) :
    |(2*Real.pi)⁻¹ * ∫ x in (-δ)..δ, circleConjugatePoissonKernel r ((x-h : ℝ) : AddCircle (2 * Real.pi))| ≤
      |h| / (δ-|h|) := by
  rw [integral_conjugateKernel_shifted_symmetric hr0.le hr1, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr (show 0 < 2*Real.pi by positivity))]
  calc
    _ ≤ (2*Real.pi)⁻¹ * ((Real.pi / (δ-|h|)) * (2*|h|)) :=
      mul_le_mul_of_nonneg_left (abs_integral_conjugateKernel_tail_le hr0 hsep hπ) (by positivity)
    _ = _ := by field_simp

end Steklov.Realization.Analytic.Holder
