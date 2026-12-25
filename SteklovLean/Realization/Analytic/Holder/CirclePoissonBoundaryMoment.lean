module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonFarEstimate
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonBoundaryKernelBounds

@[expose] public section

/-! # Quantitative genuine Poisson moments with the original Hölder exponent -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_dc2feae2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def poissonHolderMomentIntegrand (α : ℝ≥0) (r x : ℝ) : ℝ :=
  circlePoissonKernel r (x : AddCircle (2 * Real.pi)) * |x| ^ (α : ℝ)

theorem continuous_poissonHolderMomentIntegrand (α : ℝ≥0) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (poissonHolderMomentIntegrand α r) :=
  ((continuous_circlePoissonKernel hr0 hr1).comp (AddCircle.continuous_mk' (2 * Real.pi))).mul
    (continuous_abs.rpow_const (fun _ => Or.inr α.property))

theorem integral_poissonHolderMoment_near_le (α : ℝ≥0) {r δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hδ : 0 < δ) :
    (∫ x in (0 : ℝ)..δ, poissonHolderMomentIntegrand α r x) ≤
      (2/(1-r))*δ^((α : ℝ)+1) := by
  have hb := intervalIntegral.integral_mono_on hδ.le
    ((continuous_poissonHolderMomentIntegrand α hr0 hr1).intervalIntegrable 0 δ)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (2/(1-r))*δ^(α : ℝ)) volume 0 δ)
    (fun x hx => by
      unfold poissonHolderMomentIntegrand
      apply mul_le_mul (circlePoissonKernel_le_boundary_scale hr0 hr1 _) _ (by positivity) (by positivity)
      rw [abs_of_nonneg hx.1]
      exact Real.rpow_le_rpow hx.1 hx.2 α.property)
  apply hb.trans_eq
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  rw [Real.rpow_add hδ, Real.rpow_one]
  ring

theorem integral_poissonHolderMoment_far_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {r δ : ℝ} (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1)
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (∫ x in δ..Real.pi, poissonHolderMomentIntegrand α r x) ≤
      Real.pi^2*(1-r) * (δ^((α : ℝ)-1)/(1-(α : ℝ))) := by
  have hr : 0 ≤ r := by linarith
  have hz : (0 : ℝ) ∉ uIcc δ Real.pi := by
    rw [uIcc_of_le hδπ]
    intro hx
    linarith [hx.1]
  have hi := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := δ) (b := Real.pi)
    (r := (α : ℝ)-2) (Or.inr hz)).const_mul (Real.pi^2*(1-r))
  have hb := intervalIntegral.integral_mono_on hδπ
    ((continuous_poissonHolderMomentIntegrand α hr hr1).intervalIntegrable δ Real.pi) hi
    (fun x hx => by
      have hxpos : 0 < x := hδ.trans_le hx.1
      unfold poissonHolderMomentIntegrand
      have he := circlePoissonKernel_coe_le_boundary_tail hr0 hr1
        (show |x| ≤ Real.pi by rw [abs_of_pos hxpos]; exact hx.2) hxpos.ne'
      have h := mul_le_mul_of_nonneg_right he (show 0 ≤ |x|^(α : ℝ) by positivity)
      apply h.trans_eq
      rw [abs_of_pos hxpos, Real.rpow_sub hxpos, Real.rpow_two]
      ring)
  rw [intervalIntegral.integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (integral_conjugate_far_majorant_le hα1 hδ hδπ)
    (by positivity))

theorem integral_poissonHolderMoment_positive_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {r : ℝ} (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) :
    (∫ x in (0 : ℝ)..Real.pi, poissonHolderMomentIntegrand α r x) ≤
      (2+Real.pi^2/(1-(α : ℝ))) * (1-r)^(α : ℝ) := by
  have hr : 0 ≤ r := by linarith
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  have hδπ : 1-r ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hc := continuous_poissonHolderMomentIntegrand α hr hr1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1-r)) (hc.intervalIntegrable (1-r) Real.pi)]
  apply (add_le_add (integral_poissonHolderMoment_near_le α hr hr1 hδ)
    (integral_poissonHolderMoment_far_le hα1 hr0 hr1 hδ hδπ)).trans_eq
  rw [Real.rpow_add hδ, Real.rpow_one, Real.rpow_sub hδ, Real.rpow_one]
  field_simp

theorem circlePoissonKernel_neg (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonKernel r (-θ) = circlePoissonKernel r θ := by
  have hf : (fourier 1 (-θ) : ℂ) = star (fourier 1 θ) := by
    change (AddCircle.toCircle (1 • (-θ)) : ℂ) = _
    rw [smul_neg]
    exact fourier_neg'
  rw [circlePoissonKernel_rational, circlePoissonKernel_rational]
  unfold circlePoissonDenominator circleCosine
  rw [hf]
  simp only [Complex.star_def, Complex.conj_re]

theorem poissonHolderMomentIntegrand_even (α : ℝ≥0) (r x : ℝ) :
    poissonHolderMomentIntegrand α r (-x) = poissonHolderMomentIntegrand α r x := by
  unfold poissonHolderMomentIntegrand
  rw [AddCircle.coe_neg, circlePoissonKernel_neg, abs_neg]

def poissonHolderBoundaryConstant (α : ℝ≥0) : ℝ :=
  (2+Real.pi^2/(1-(α : ℝ)))/Real.pi

theorem poissonHolderBoundaryConstant_nonneg {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    0 ≤ poissonHolderBoundaryConstant α := by
  unfold poissonHolderBoundaryConstant
  positivity

/-- The exact Haar-normalized principal-interval moment has the original
alpha boundary rate, with an explicit alpha-only constant. -/
theorem normalized_poissonHolderMoment_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {r : ℝ} (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) :
    (2*Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi, poissonHolderMomentIntegrand α r x) ≤
      poissonHolderBoundaryConstant α * (1-r)^(α : ℝ) := by
  have hr : 0 ≤ r := by linarith
  have hc := continuous_poissonHolderMomentIntegrand α hr hr1
  have hn : (∫ x in (-Real.pi)..(0 : ℝ), poissonHolderMomentIntegrand α r x) =
      ∫ x in (0 : ℝ)..Real.pi, poissonHolderMomentIntegrand α r x := by
    have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0)
      (poissonHolderMomentIntegrand α r)
    simpa only [poissonHolderMomentIntegrand_even, neg_zero, neg_neg] using! h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi), hn]
  have hb := integral_poissonHolderMoment_positive_le hα1 hr0 hr1
  calc
    _ ≤ (2*Real.pi)⁻¹ * (2*((2+Real.pi^2/(1-(α : ℝ)))*(1-r)^(α : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold poissonHolderBoundaryConstant; field_simp

end Steklov.Realization.Analytic.Holder
