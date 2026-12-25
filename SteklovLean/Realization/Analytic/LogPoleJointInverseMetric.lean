module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreInverseMetric
public import SteklovLean.Realization.Analytic.LogPoleJointGeometricCoefficients

@[expose] public section

/-! A bounded joint Holder inverse-metric multiplier, exact on the physical
support of the logarithmic residual. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def logPoleMetricHeightClamp (t0 t : ℝ) : ℝ := max (t0-4) (min (t0+4) t)

theorem logPoleMetricHeightClamp_mem (t0 t : ℝ) :
    logPoleMetricHeightClamp t0 t ∈ Icc (t0-4) (t0+4) :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem logPoleMetricHeightClamp_eq {t0 t : ℝ} (ht : |t-t0| ≤ 4) :
    logPoleMetricHeightClamp t0 t = t := by
  rw [abs_le] at ht
  simp only [logPoleMetricHeightClamp,min_eq_right (by linarith : t ≤ t0+4),
    max_eq_right (by linarith : t0-4 ≤ t)]

theorem logPoleMetricHeightClamp_lipschitz (t0 : ℝ) :
    LipschitzWith 1 (logPoleMetricHeightClamp t0) :=
  (LipschitzWith.id.const_min (t0+4)).const_max (t0-4)

def logPoleClippedInverseMetric {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2) (t0 : ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => filledDoublingCentreInverseMetricProfile d t0 (logPoleMetricHeightClamp t0 t),
    (continuous_iff_continuousAt.mpr (fun t =>
      (filledDoublingCentreInverseMetricProfile_hasDerivAt hd0 hd t0 t).continuousAt)).comp
      (logPoleMetricHeightClamp_lipschitz t0).continuous⟩

theorem logPoleClippedInverseMetric_bound {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    (t0 t : ℝ) : |logPoleClippedInverseMetric hd0 hd t0 t| ≤ Real.exp 8 := by
  change |filledDoublingCentreInverseMetricProfile d t0 (logPoleMetricHeightClamp t0 t)| ≤ _
  rw [abs_of_pos (filledDoublingCentreInverseMetricProfile_pos hd0 hd t0 _)]
  apply filledDoublingCentreInverseMetricProfile_le hd0 hd
  have h := logPoleMetricHeightClamp_mem t0 t
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

theorem logPoleClippedInverseMetric_lipschitz {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    (t0 x y : ℝ) :
    |logPoleClippedInverseMetric hd0 hd t0 x-logPoleClippedInverseMetric hd0 hd t0 y| ≤
      (2*Real.exp 8)*|x-y| := by
  have h := filledDoublingCentreInverseMetricProfile_lipschitz hd0 hd
    (logPoleMetricHeightClamp_mem t0 x) (logPoleMetricHeightClamp_mem t0 y)
  have hc := (logPoleMetricHeightClamp_lipschitz t0).dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hc
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

def logPoleInverseMetricProfileSource {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) : Source ℝ α :=
  boundedLipschitzHolderSource hα1 (logPoleClippedInverseMetric hd0 hd t0)
    (Real.exp 8) (2*Real.exp 8) (logPoleClippedInverseMetric_bound hd0 hd t0)
    (by positivity) (fun x y => by
      simpa only [Real.dist_eq] using logPoleClippedInverseMetric_lipschitz hd0 hd t0 x y)

def logPolePhysicalInverseMetricSource {d k : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) : Source ℂ α :=
  lipschitzSourcePullback (logPolePhysicalHeight t0 k) (logPolePhysicalHeight_lipschitz t0 hk)
    (logPoleInverseMetricProfileSource hd0 hd hα1 t0)

theorem logPolePhysicalInverseMetricSource_values {d k : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) (z : ℂ)
    (hz : |z.re/k| ≤ 4) :
    values (logPolePhysicalInverseMetricSource hd0 hd hα1 t0 hk) z =
      filledDoublingCentreInverseMetricProfile d t0 (t0+z.re/k) := by
  change filledDoublingCentreInverseMetricProfile d t0
    (logPoleMetricHeightClamp t0 (t0+z.re/k)) = _
  rw [logPoleMetricHeightClamp_eq (by simpa only [add_sub_cancel_left] using hz)]

end Steklov.Realization.Analytic
