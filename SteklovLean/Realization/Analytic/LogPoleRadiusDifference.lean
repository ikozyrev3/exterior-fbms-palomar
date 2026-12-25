module

public import SteklovLean.Realization.Analytic.LogPoleFilledCorrection
public import SteklovLean.Realization.Analytic.LogPoleResidualPointEnvelope

@[expose] public section

/-! For lem:sheet and (eq:monopole), half centres. The residual of the logarithmic seed is continued into the hole of
radius `R`, so the corrected logarithmic field depends on `R`. Here two radii `S ≤ R ≤ 2S` are compared: on the sheet the
two residuals agree outside the disk of radius `R`, and their difference has the size `R⁻¹` and mass `O(R)`, as the
residuals in lem:lift. This is the dyadic step in the proof of (eq:monopole). -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory

/-- The constant in the envelope `E / max R |z|` of the residual. -/
def logPoleEnvelope {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ := 2 * Real.exp 8 * logPoleFullFlatResidualBudget hα1

theorem logPoleEnvelope_nonneg {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : 0 ≤ logPoleEnvelope hα1 := by
  unfold logPoleEnvelope; positivity [logPoleFullFlatResidualBudget_nonneg hα1]

/-- Comparable radii give comparable scaled norms. -/
theorem sourceScaledHolderNorm_le_two_mul_of_le {X : Type*} [MetricSpace X] {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R S : ℝ}
    (hS : 0 < S) (hSR : S ≤ R) (hRS : R ≤ 2 * S) (q : Source X α) :
    sourceScaledHolderNorm R q ≤ 2 * sourceScaledHolderNorm S q := by
  have h1 : R ^ (α : ℝ) ≤ 2 * S ^ (α : ℝ) := by
    calc R ^ (α : ℝ) ≤ (2 * S) ^ (α : ℝ) := Real.rpow_le_rpow (hS.le.trans hSR) hRS α.coe_nonneg
      _ = 2 ^ (α : ℝ) * S ^ (α : ℝ) := Real.mul_rpow (by norm_num) hS.le
      _ ≤ 2 * S ^ (α : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hS.le _)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  unfold sourceScaledHolderNorm
  have h2 : (0 : ℝ) ≤ (nnHolderNorm α (values q) : ℝ) := NNReal.coe_nonneg _
  nlinarith [norm_nonneg (values q), mul_le_mul_of_nonneg_right h1 h2]

section
variable {d R S : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
  (t : Ici (filledDoublingA d)) (hR : 0 < R) (hR1 : R ≤ 1) (hS : 0 < S) (hS1 : S ≤ 1)

theorem logPoleContinuedMetricResidualSource_change_radius {z : ℂ} (hre : 0 ≤ z.re) (hzR : R ≤ ‖z‖) (hzS : S ≤ ‖z‖) :
    values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) z =
      values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hS hS1) z := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have h1 := logPoleContinuedFlatResidualSource_on_exterior hd0 hd hα1 t.val hk hR hR1 ⟨z, hre, hzR⟩
  have h2 := logPoleContinuedFlatResidualSource_on_exterior hd0 hd hα1 t.val hk hS hS1 ⟨z, hre, hzS⟩
  have h3 := logPoleExteriorFlatResidualSource_change_radius hd0 hd hα1 t hk hR hR1 hS hS1 ⟨z, hre, hzR⟩ hzS
  exact congrArg (fun x : ℝ => values (logPolePhysicalInverseMetricSource hd0 hd hα1 t.val hk) z * x)
    (h1.trans (h3.trans h2.symm))

/-- The difference of the residuals continued from the radii `R` and `S`. -/
def logPoleRadiusDifference : CompactFourSource α :=
  logPoleCompactMetricResidual hd0 hd hα1 t hR hR1 - logPoleCompactMetricResidual hd0 hd hα1 t hS hS1

theorem logPoleRadiusDifference_values (z : ℂ) :
    values (logPoleRadiusDifference hd0 hd hα1 t hR hR1 hS hS1).val z =
      values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) z -
        values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hS hS1) z := rfl

/-- On the sheet with a half centre the difference vanishes outside the larger disk. -/
theorem logPoleRadiusDifference_zero (hcentre : t.val = filledDoublingA d) (hSR : S ≤ R) (θ0 : ℝ) {z : ℂ}
    (hz : z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)) (hzR : R ≤ ‖z‖) :
    values (logPoleRadiusDifference hd0 hd hα1 t hR hR1 hS hS1).val z = 0 := by
  rw [mem_filledDoublingComplexEndDomain_iff (filledDoublingScale_pos hd0 hd t.property)] at hz
  change _ * (filledDoublingA d - t.val) ≤ _ at hz
  rw [hcentre, sub_self, mul_zero] at hz
  rw [logPoleRadiusDifference_values,
    logPoleContinuedMetricResidualSource_change_radius hd0 hd hα1 t hR hR1 hS hS1 hz hzR (hSR.trans hzR), sub_self]

/-- The difference has the size `R⁻¹`. -/
theorem abs_logPoleRadiusDifference_le (hRS : R ≤ 2 * S) (z : ℂ) :
    |values (logPoleRadiusDifference hd0 hd hα1 t hR hR1 hS hS1).val z| ≤ 3 * logPoleEnvelope hα1 / R := by
  have hE := logPoleEnvelope_nonneg hα1
  have h1 : |values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) z| ≤ logPoleEnvelope hα1 / R :=
    (abs_logPoleContinuedMetricResidualSource_le_envelope hd0 hd hα1 t hR hR1 z).trans
      (div_le_div_of_nonneg_left hE hR (le_max_left _ _))
  have h2 : |values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hS hS1) z| ≤ 2 * logPoleEnvelope hα1 / R := by
    refine (abs_logPoleContinuedMetricResidualSource_le_envelope hd0 hd hα1 t hS hS1 z).trans
      ((div_le_div_of_nonneg_left hE hS (le_max_left _ _)).trans ?_)
    rw [div_le_div_iff₀ hS hR]
    nlinarith
  rw [logPoleRadiusDifference_values]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem scaledNorm_logPoleRadiusDifference_le (hSR : S ≤ R) (hRS : R ≤ 2 * S) :
    sourceScaledHolderNorm R (logPoleRadiusDifference hd0 hd hα1 t hR hR1 hS hS1).val ≤
      80 * logPoleEnvelope hα1 / R := by
  have hE := logPoleEnvelope_nonneg hα1
  have h1 : sourceScaledHolderNorm R (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) ≤
      16 * logPoleEnvelope hα1 / R :=
    (scaledNorm_logPoleContinuedMetricResidualSource_le hd0 hd hα1 t hR hR1).trans_eq
      (by unfold logPoleEnvelope; ring)
  have h2 : sourceScaledHolderNorm S (logPoleContinuedMetricResidualSource hd0 hd hα1 t hS hS1) ≤
      32 * logPoleEnvelope hα1 / R := by
    refine (scaledNorm_logPoleContinuedMetricResidualSource_le hd0 hd hα1 t hS hS1).trans ?_
    rw [show 32 * Real.exp 8 * logPoleFullFlatResidualBudget hα1 = 16 * logPoleEnvelope hα1 by
      unfold logPoleEnvelope; ring, div_le_div_iff₀ hS hR]
    nlinarith
  have h3 := sourceScaledHolderNorm_le_two_mul_of_le hα1 hS hSR hRS
    (logPoleContinuedMetricResidualSource hd0 hd hα1 t hS hS1)
  have h4 : (logPoleRadiusDifference hd0 hd hα1 t hR hR1 hS hS1).val =
      logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1 +
        (-1 : ℝ) • logPoleContinuedMetricResidualSource hd0 hd hα1 t hS hS1 := by
    rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  rw [h4]
  refine (sourceScaledHolderNorm_add_le hR.le _ _).trans ?_
  rw [sourceScaledHolderNorm_smul, abs_neg, abs_one, one_mul]
  exact (add_le_add h1 (h3.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))).trans_eq (by ring)

theorem logPoleRadiusDifference_integrable :
    Integrable (fun z : ℂ => |values (logPoleRadiusDifference hd0 hd hα1 t hR hR1 hS hS1).val z|) volume := by
  have hi {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
      Integrable (fun z : ℂ => values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hT hT1) z) volume :=
    (values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hT hT1)).continuous.integrable_of_hasCompactSupport
      (logPoleContinuedMetricResidualSource_hasCompactSupport hd0 hd hα1 t hT hT1)
  exact ((hi hR hR1).sub (hi hS hS1)).abs

/-- The mass of the difference on the sheet is `O(R)`. -/
theorem logPoleRadiusDifference_mass (hcentre : t.val = filledDoublingA d) (hSR : S ≤ R) (hRS : R ≤ 2 * S) (θ0 : ℝ) :
    (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0),
      |values (logPoleRadiusDifference hd0 hd hα1 t hR hR1 hS hS1).val z| ∂volume) ≤
      3 * Real.pi * logPoleEnvelope hα1 * R := by
  set D := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)
  set q := (logPoleRadiusDifference hd0 hd hα1 t hR hR1 hS hS1).val
  have hE := logPoleEnvelope_nonneg hα1
  have hq := logPoleRadiusDifference_integrable hd0 hd hα1 t hR hR1 hS hS1
  let g : ℂ → ℝ := (Metric.closedBall (0 : ℂ) R).indicator fun _ => 3 * logPoleEnvelope hα1 / R
  have hg : Integrable g volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne)
  have hg0 : ∀ z, 0 ≤ g z := fun z => indicator_nonneg (fun _ _ => by positivity) z
  have hD : MeasurableSet D := by
    have h : D = {z : ℂ | filledDoublingScale d t.val * (filledDoublingA d - t.val) ≤ z.re} :=
      Set.ext fun z => mem_filledDoublingComplexEndDomain_iff (filledDoublingScale_pos hd0 hd t.property) (t.val, θ0) z
    rw [h]
    exact (isClosed_le continuous_const Complex.continuous_re).measurableSet
  have hle : ∀ z ∈ D, |values q z| ≤ g z := by
    intro z hz
    by_cases h : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [show g z = _ from indicator_of_mem h _]
      exact abs_logPoleRadiusDifference_le hd0 hd hα1 t hR hR1 hS hS1 hRS z
    · rw [show g z = _ from indicator_of_notMem h _]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
      rw [logPoleRadiusDifference_zero hd0 hd hα1 t hR hR1 hS hS1 hcentre hSR θ0 hz h.le, abs_zero]
  calc (∫ z in D, |values q z| ∂volume) ≤ ∫ z in D, g z ∂volume :=
        setIntegral_mono_on hq.integrableOn hg.integrableOn hD hle
    _ ≤ ∫ z, g z ∂volume := setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)
    _ = 3 * Real.pi * logPoleEnvelope hα1 * R := by
        rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, Measure.real,
          Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
          smul_eq_mul]
        change R ^ 2 * Real.pi * _ = _
        field_simp

end


end Steklov.Realization.Analytic
