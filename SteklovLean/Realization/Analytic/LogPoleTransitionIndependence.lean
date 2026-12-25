module

public import SteklovLean.Realization.Analytic.Holder.ScaledSourceNormElementary
public import SteklovLean.Realization.Analytic.LogPoleJointRadialSources

@[expose] public section

/-! Cutoff derivatives vanish on the inner disk. Therefore the flat
logarithmic residual and its transition derivative term do not depend on R.
This exact source identity prevents spurious extra powers of the hole radius. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem logPoleJointFlatResidualSource_eq_unit {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    logPoleJointFlatResidualSource hα1 hR hR1 =
      logPoleJointFlatResidualSource hα1 (by norm_num : (0 : ℝ) < 1) le_rfl := by
  apply source_ext
  intro z
  by_cases hz : 1 ≤ ‖z‖
  · exact (logPoleJointRadialSources_values hα1 hR hR1 (hR1.trans hz)).2.2.trans
      (logPoleJointRadialSources_values hα1 (by norm_num : (0 : ℝ) < 1) le_rfl hz).2.2.symm
  · have hn : |‖z‖| < 1 := by rw [abs_of_nonneg (norm_nonneg z)]; exact lt_of_not_ge hz
    have h1 := filledRadialCutoffDerivative_zero_inside hn 1 (by norm_num)
    have h2 := filledRadialCutoffDerivative_zero_inside hn 2 (by norm_num)
    have hr := (logPoleJointRadialSources_reading hα1 hR hR1 z).2.2
    have hu := (logPoleJointRadialSources_reading hα1 (by norm_num : (0 : ℝ) < 1) le_rfl z).2.2
    rw [h1,h2,zero_div,zero_add,zero_mul,mul_zero,zero_div,add_zero] at hr hu
    exact hr.trans hu.symm

theorem logPoleTransitionSource_eq_unit {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceProduct (logPoleJointCutoffSource hα1 1) (logPoleClippedLogSource hα1 hR hR1) =
      sourceProduct (logPoleJointCutoffSource hα1 1)
        (logPoleClippedLogSource hα1 (by norm_num : (0 : ℝ) < 1) le_rfl) := by
  apply source_ext
  intro z
  simp only [sourceProduct_values,logPoleJointCutoffSource_values,logPoleClippedLogSource_values]
  by_cases hz : 1 ≤ ‖z‖
  · have hc : logPoleClippedRadius R z = logPoleClippedRadius 1 z := by
      unfold logPoleClippedRadius
      have hmin : (1 : ℝ) ≤ min 2 ‖z‖ := le_min (by norm_num) hz
      rw [max_eq_right (hR1.trans hmin),max_eq_right hmin]
    rw [hc]
  · have hn : |‖z‖| < 1 := by rw [abs_of_nonneg (norm_nonneg z)]; exact lt_of_not_ge hz
    rw [filledRadialCutoffDerivative_zero_inside hn 1 (by norm_num),zero_mul,zero_mul]

theorem scaledNorm_logPoleJointFlatResidualSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPoleJointFlatResidualSource hα1 hR hR1) ≤
      2*‖logPoleJointFlatResidualSource hα1 (by norm_num : (0 : ℝ) < 1) le_rfl‖ := by
  rw [logPoleJointFlatResidualSource_eq_unit hα1 hR hR1]
  exact sourceScaledHolderNorm_le_two_norm hR.le hR1 _

end Steklov.Realization.Analytic
