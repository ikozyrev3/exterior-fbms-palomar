module

public import SteklovLean.Realization.Analytic.LogPoleJointFlatNativeReading
public import SteklovLean.Realization.Analytic.LogPoleJointInverseMetric

@[expose] public section

/-! Complete joint Holder continuation of the METRIC-normalized native log
residual, retaining the exact inverse conformal metric ratio. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_a36315aa_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def logPoleContinuedMetricResidualSource {d R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t : Ici (filledDoublingA d))
    (hR : 0 < R) (hR1 : R ≤ 1) : Source ℂ α :=
  sourceProduct
    (logPolePhysicalInverseMetricSource hd0 hd hα1 t.val (filledDoublingScale_pos hd0 hd t.property))
    (logPoleContinuedFlatResidualSource hd0 hd hα1 t.val (filledDoublingScale_pos hd0 hd t.property) hR hR1)

theorem logPoleContinuedMetricResidualSource_zero_outer {d R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t : Ici (filledDoublingA d))
    (hR : 0 < R) (hR1 : R ≤ 1) (z : ℂ) (hz : 2 ≤ ‖z‖) :
    values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) z = 0 := by
  change values (logPolePhysicalInverseMetricSource hd0 hd hα1 t.val
    (filledDoublingScale_pos hd0 hd t.property)) z *
    values (logPoleContinuedFlatResidualSource hd0 hd hα1 t.val
      (filledDoublingScale_pos hd0 hd t.property) hR hR1) z = 0
  rw [logPoleContinuedFlatResidualSource_zero_outer hd0 hd hα1 t.val
    (filledDoublingScale_pos hd0 hd t.property) hR hR1 z hz,mul_zero]

theorem logPoleContinuedMetricResidualSource_hasCompactSupport {d R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t : Ici (filledDoublingA d))
    (hR : 0 < R) (hR1 : R ≤ 1) :
    HasCompactSupport (fun z : ℂ => values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) z) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
  intro z hz
  apply logPoleContinuedMetricResidualSource_zero_outer hd0 hd hα1 t hR hR1 z
  exact le_of_lt (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hz)

theorem logPoleContinuedMetricResidualSource_native {d s R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hs : 0 < s) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (hR : 0 < R) (hR1 : R ≤ 1) (x : Icc (1 : ℝ) 2) (θ : ℝ)
    (hcut : R ≤ s*x.val)
    (hhalf : 0 ≤ (holePolarPoint s x.val (θ : AddCircle (2*Real.pi))).re)
    (hend : filledDoublingA d ≤ holeDyadicProfileMap t.val (s/filledDoublingScale d t.val)
      (x,(θ : AddCircle (2*Real.pi)))) :
    values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1)
      (holePolarPoint s x.val (θ : AddCircle (2*Real.pi))) =
      logPoleNativeMetricResidual hd0 hd t θ0 (realPolarPoint (s*x.val) θ) := by
  let z := holePolarPoint s x.val (θ : AddCircle (2*Real.pi))
  let k := filledDoublingScale d t.val
  have hk : 0 < k := filledDoublingScale_pos hd0 hd t.property
  have hklo : 1/2 ≤ k := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  have hr : 0 < s*x.val := hR.trans_le hcut
  have hz : ‖z‖ = s*x.val := holePolarPoint_norm hs.le (by linarith [x.property.1]) _
  have hre : z.re = s*x.val*Real.cos θ := by
    change s*x.val*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)) = _
    rw [circleFirstCosine_real]
  let m := filledDoublingCentreInverseMetricProfile d t.val (t.val+z.re/k)
  let q := logPoleContinuedFlatResidualSource hd0 hd hα1 t.val hk hR hR1
  let a := logPolePhysicalInverseMetricSource hd0 hd hα1 t.val hk
  have hflat := logPoleContinuedFlatResidualSource_native hd0 hd t θ0 hs hα1 hR hR1 x θ hcut hhalf hend
  have hn := logPoleNativeMetricResidual_normalization hd0 hd t θ0 (realPolarPoint (s*x.val) θ)
  have hcover : (filledDoublingCentreCover k (t.val,θ0) (realPolarPoint (s*x.val) θ)).1 =
      t.val+z.re/k := by
    change t.val+(s*x.val*Real.cos θ)/k = _
    rw [hre]
  change logPoleNativeMetricResidual hd0 hd t θ0 (realPolarPoint (s*x.val) θ) =
    filledDoublingCentreInverseMetricProfile d t.val
      (filledDoublingCentreCover k (t.val,θ0) (realPolarPoint (s*x.val) θ)).1 * _ at hn
  rw [hcover] at hn
  have hprod : values a z * values q z = m * values q z := by
    by_cases hr2 : s*x.val ≤ 2
    · have hshift : |z.re/k| ≤ 4 := by
        rw [abs_div,abs_of_pos hk]
        apply (div_le_iff₀ hk).mpr
        have hb : |z.re| ≤ 2 := (Complex.abs_re_le_norm z).trans (hz.le.trans hr2)
        nlinarith only [hb,hklo]
      exact congrArg (fun c : ℝ => c * values q z)
        (logPolePhysicalInverseMetricSource_values hd0 hd hα1 t.val hk z hshift)
    · have hzero : values q z = 0 :=
        logPoleContinuedFlatResidualSource_zero_outer hd0 hd hα1 t.val hk hR hR1 z
          (by rw [hz]; exact le_of_lt (lt_of_not_ge hr2))
      rw [hzero,mul_zero,mul_zero]
  change values a z * values q z = _
  calc
    _ = m * values q z := hprod
    _ = m * filledDoublingCentreNativeGlobalPhysicalOperator (k := k) hd0 hd
        (t.val,θ0) logPoleCartesianSeed (realPolarPoint (s*x.val) θ) := congrArg (m * ·) hflat
    _ = _ := hn.symm

end Steklov.Realization.Analytic
