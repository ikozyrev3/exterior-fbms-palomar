module

public import SteklovLean.Realization.Finite.GreenRegularizedHigherSeries
public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The original zero Green coefficient after its radial jump and the
original homogeneous subtraction have both been retained explicitly. -/
def greenZeroRegularizedMean (c s t : ℝ) : ℝ :=
  greenZeroKernel c t s - |t - s| / 2 - radialW s * upsilon c t / criticality c

/-- The zero-mode radial jump cancels the half-modulus, and the ACTUAL
homogeneous subtraction leaves exactly one half by the source Wronskian. -/
theorem greenZeroRegularizedMean_hasDerivAt_pole {c : ℝ} (hd : criticality c ≠ 0) (s : ℝ) :
    HasDerivAt (greenZeroRegularizedMean c s) (1 / 2 : ℝ) s := by
  have hj : upsilon c s * deriv radialW s / criticality c -
      deriv (upsilon c) s * radialW s / criticality c = 1 := by
    rw [← sub_div, radial_wronskian_w, div_self hd]
  have hh := (hasDerivAt_sub_half_abs_of_unit_jump
    (greenZeroKernel_hasDeriv_left c s) (greenZeroKernel_hasDeriv_right c s) hj).sub
      (((upsilon_derivative c s).const_mul (radialW s)).div_const (criticality c))
  change HasDerivAt (greenZeroRegularizedMean c s) _ s at hh
  apply hh.congr_deriv
  rw [← (upsilon_derivative c s).deriv]
  linear_combination (1 / 2 : ℝ) * hj


/-- Actual derivative on both original radial branches. -/
def greenZeroRegularizedMeanDerivative (c s t : ℝ) : ℝ :=
  if t ≤ s then 1 / 2 else
    upsilon c s * deriv radialW t / criticality c -
      radialW s * deriv (upsilon c) t / criticality c - 1 / 2

theorem greenZeroRegularizedMean_hasDerivAt {c : ℝ} (hd : criticality c ≠ 0) (s t : ℝ) :
    HasDerivAt (greenZeroRegularizedMean c s) (greenZeroRegularizedMeanDerivative c s t) t := by
  rcases lt_trichotomy t s with ht | rfl | ht
  · have he : greenZeroRegularizedMean c s =ᶠ[𝓝 t] (fun u : ℝ => (u - s) / 2) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      unfold greenZeroRegularizedMean
      rw [greenZeroKernel_left c hu.le, abs_of_nonpos (sub_nonpos.mpr hu.le)]
      ring
    unfold greenZeroRegularizedMeanDerivative
    rw [ite_eq_left ht.le]
    exact (((hasDerivAt_id t).sub_const s).div_const 2).congr_of_eventuallyEq he
  · simpa [greenZeroRegularizedMeanDerivative] using greenZeroRegularizedMean_hasDerivAt_pole hd t
  · have he : greenZeroRegularizedMean c s =ᶠ[𝓝 t]
        (fun u => upsilon c s * radialW u / criticality c -
          radialW s * upsilon c u / criticality c - (u - s) / 2) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      unfold greenZeroRegularizedMean
      rw [greenZeroKernel_right c hu.le, abs_of_nonneg (sub_nonneg.mpr hu.le)]
      ring
    have hh := ((((radialW_derivative t).const_mul (upsilon c s)).div_const (criticality c)).sub
      (((upsilon_derivative c t).const_mul (radialW s)).div_const (criticality c))).sub
        (((hasDerivAt_id t).sub_const s).div_const 2)
    rw [greenZeroRegularizedMeanDerivative, ite_eq_right (not_le.mpr ht)]
    rw [(radialW_derivative t).deriv, (upsilon_derivative c t).deriv]
    exact hh.congr_of_eventuallyEq he

/-- Matching branch derivatives are continuous through the original pole. -/
theorem greenZeroRegularizedMeanDerivative_continuous {c : ℝ} (hd : criticality c ≠ 0) (s : ℝ) :
    Continuous (greenZeroRegularizedMeanDerivative c s) := by
  have hW : Continuous (deriv radialW) := (contDiff_infty_iff_deriv.mp radialW_contDiff).2.continuous
  have hU : Continuous (deriv (upsilon c)) :=
    (contDiff_infty_iff_deriv.mp (upsilon_contDiff c)).2.continuous
  unfold greenZeroRegularizedMeanDerivative
  apply continuous_if_le continuous_id continuous_const continuous_const.continuousOn
    (((continuous_const.mul hW).div_const _).sub ((continuous_const.mul hU).div_const _)|>.sub continuous_const).continuousOn
  intro t ht
  change t = s at ht
  subst t
  change (1 / 2 : ℝ) = upsilon c s * deriv radialW s / criticality c -
    radialW s * deriv (upsilon c) s / criticality c - 1 / 2
  have hj : upsilon c s * deriv radialW s / criticality c -
      radialW s * deriv (upsilon c) s / criticality c = 1 := by
    rw [← sub_div, mul_comm (radialW s) (deriv (upsilon c) s), radial_wronskian_w, div_self hd]
  linarith

/-- C1 of the ACTUAL compensated zero mode, on the whole radial line. -/
theorem greenZeroRegularizedMean_contDiff_one {c : ℝ} (hd : criticality c ≠ 0) (s : ℝ) :
    ContDiff ℝ 1 (greenZeroRegularizedMean c s) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (greenZeroRegularizedMean_hasDerivAt hd s t).differentiableAt, ?_⟩
  have he : deriv (greenZeroRegularizedMean c s) = greenZeroRegularizedMeanDerivative c s :=
    funext (fun t => (greenZeroRegularizedMean_hasDerivAt hd s t).deriv)
  rw [he]
  exact greenZeroRegularizedMeanDerivative_continuous hd s

/-- The ACTUAL zero mode plus original logarithmic correction in the
flat field coordinates. The source homogeneous solution is subtracted. -/
def greenZeroLogRegularPart (c s : ℝ) (x : ℝ × ℝ) : ℝ :=
  greenZeroKernel c x.1 s - radialW s * upsilon c x.1 / criticality c +
    logarithmicPoleCorrection (x.1 - s, x.2)

/-- Exact algebraic separation of the two individually proved jump
cancellations; both original nonsmooth terms are still identified. -/
theorem greenZeroLogRegularPart_eq_parts (c s : ℝ) (x : ℝ × ℝ) :
    greenZeroLogRegularPart c s x = greenZeroRegularizedMean c s x.1 +
      (logarithmicPoleCorrection (x.1 - s, x.2) + |x.1 - s| / 2) := by
  unfold greenZeroLogRegularPart greenZeroRegularizedMean
  ring

/-- ACTUAL two-variable derivative of the original zero/logarithmic
component, with its homogeneous subtraction. Its radial jet is 1/2 and
its angular jet is zero, by proven cancellation through the source. -/
theorem greenZeroLogRegularPart_hasFDerivAt_pole {c : ℝ} (hd : criticality c ≠ 0) (s : ℝ) :
    HasFDerivAt (greenZeroLogRegularPart c s)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
  have hM := (greenZeroRegularizedMean_hasDerivAt_pole hd s).hasFDerivAt.comp (s, (0 : ℝ))
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℝ))))
  have hX : HasFDerivAt (fun x : ℝ × ℝ => (x.1 - s, x.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, 0) := by
    convert (hasFDerivAt_id (s, (0 : ℝ))).sub_const (s, (0 : ℝ)) using 1 <;>
      first | rfl | (funext x; exact Prod.ext rfl (sub_zero x.2).symm)
  have hC : HasFDerivAt (fun x : ℝ × ℝ => logarithmicPoleCorrection x + |x.1| / 2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) ((s : ℝ) - s, 0) := by
    simpa only [sub_self] using logarithmicPoleCorrection_add_half_abs_hasFDerivAt_zero
  have hh := hM.add (hC.comp (s, 0) hX)
  have he : greenZeroLogRegularPart c s =
      (fun x : ℝ × ℝ => greenZeroRegularizedMean c s x.1 +
        (logarithmicPoleCorrection (x.1 - s, x.2) + |x.1 - s| / 2)) :=
    funext (greenZeroLogRegularPart_eq_parts c s)
  rw [he]
  convert hh using 1 <;> first | rfl | (simp; apply ContinuousLinearMap.ext; intro y; change (2 : ℝ)⁻¹ * y.1 = y.1 * (2 : ℝ)⁻¹; ring)

/-- The actual zero/logarithmic component is C1 on a neighborhood of the
pole, after both proved first-order cancellations and homogeneous subtraction. -/
theorem greenZeroLogRegularPart_contDiffAt_one {c : ℝ} (hd : criticality c ≠ 0) (s : ℝ) :
    ContDiffAt ℝ 1 (greenZeroLogRegularPart c s) (s, 0) := by
  have hM : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => greenZeroRegularizedMean c s x.1) (s, 0) :=
    ((greenZeroRegularizedMean_contDiff_one hd s).comp contDiff_fst).contDiffAt
  have hC : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => logarithmicPoleCorrection x + |x.1| / 2)
      ((s : ℝ) - s, 0) := by
    simpa only [sub_self] using logarithmicPoleCorrection_add_half_abs_contDiffAt_one
  have hX : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => (x.1 - s, x.2)) (s, 0) := by fun_prop
  have hh := hM.add (hC.comp (s, 0) hX)
  have he : greenZeroLogRegularPart c s =
      (fun x : ℝ × ℝ => greenZeroRegularizedMean c s x.1 +
        (logarithmicPoleCorrection (x.1 - s, x.2) + |x.1 - s| / 2)) :=
    funext (greenZeroLogRegularPart_eq_parts c s)
  rw [he]
  exact hh

/-- The literal regularized Fourier expression: original zero mean,
all actual regularized positive modes, and actual logarithmic correction.
Identification with the punctured original pole field is a separate step. -/
def greenFourierPoleRegularPart (c s : ℝ) (x : ℝ × ℝ) : ℝ :=
  greenZeroLogRegularPart c s x + greenRegularizedPositiveField c s x

/-- Exact value of the assembled original regularized Fourier expression. -/
theorem greenFourierPoleRegularPart_at_pole {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    greenFourierPoleRegularPart c s (s, 0) = selfForceR1 c s := by
  unfold greenFourierPoleRegularPart greenZeroLogRegularPart
  rw [greenRegularizedPositiveField_at_pole hc hc1 hs, greenZeroKernel_left c le_rfl]
  simp only [sub_self, logarithmicPoleCorrection_zero]
  ring

/-- Exact first jet of the assembled original regularized Fourier
expression, using ACTUAL derivatives of all infinite components. -/
theorem greenFourierPoleRegularPart_hasFDerivAt_pole {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {s : ℝ} (hs : Real.artanh c < s) :
    HasFDerivAt (greenFourierPoleRegularPart c s)
      (((1 + deriv (selfForceR1 c) s) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
  have hh := (greenZeroLogRegularPart_hasFDerivAt_pole hd s).add
    (greenRegularizedPositiveField_hasFDerivAt_pole hc hc1 hd hs)
  change HasFDerivAt (greenFourierPoleRegularPart c s) _ (s, 0) at hh
  have he : (((1 + deriv (selfForceR1 c) s) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
      (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / 2 : ℝ) * deriv (selfForceR1 c) s) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro y
    change ((1 + deriv (selfForceR1 c) s) / 2) * y.1 =
      (1 / 2 : ℝ) * y.1 + ((1 / 2 : ℝ) * deriv (selfForceR1 c) s) * y.1
    ring
  rw [he]
  exact hh

end SteklovLean.Realization.Finite


