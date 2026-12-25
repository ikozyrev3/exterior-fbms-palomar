module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefectIntegral

@[expose] public section

/-! Explicit integrable weighted singular-kernel majorant. The strict
upper bound delta<1 is retained in the far-tail integrability theorem. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory

def weightedPoissonDefectMajorant (α : ℝ≥0) (δ d : ℝ) : ℝ :=
  (Ioc (0 : ℝ) (Real.log 2)).indicator (fun x => 32*x^((α : ℝ)-1)) d+
    640*Real.exp (-(1-δ)*d)

theorem weightedPoissonDefectMajorant_nonneg (α : ℝ≥0) (δ d : ℝ) :
    0≤weightedPoissonDefectMajorant α δ d := by
  unfold weightedPoissonDefectMajorant
  apply add_nonneg
  · apply indicator_nonneg
    intro x hx
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _)
  · positivity

theorem weightedPoissonDefectMajorant_dominates (α : ℝ≥0) {δ d : ℝ}
    (hδ1 : δ≤1) (hd : 0<d) :
    4*Real.exp (δ*d)*globalPoissonDefectMajorant α d≤weightedPoissonDefectMajorant α δ d := by
  have hexp : Real.exp (δ*d)*Real.exp (-d)=Real.exp (-(1-δ)*d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold globalPoissonDefectMajorant weightedPoissonDefectMajorant
  by_cases hnear : d ∈ Ioc (0 : ℝ) (Real.log 2)
  · rw [indicator_of_mem hnear,indicator_of_mem hnear,← hexp]
    have harg : δ*d≤Real.log 2 := (mul_le_of_le_one_left hd.le hδ1).trans hnear.2
    have he : Real.exp (δ*d)≤2 := by
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (by norm_num : (0 : ℝ)<2))
    nlinarith only [mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hd.le ((α : ℝ)-1))]
  · rw [indicator_of_notMem hnear,indicator_of_notMem hnear,zero_add,zero_add,← hexp]
    ring_nf
    exact le_rfl

theorem integrableOn_weightedPoissonDefectMajorant {α : ℝ≥0} (hα : 0<(α : ℝ))
    {δ : ℝ} (hδ1 : δ<1) : IntegrableOn (weightedPoissonDefectMajorant α δ) (Ioi 0) volume := by
  have hη : 0≤Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  have hn : IntegrableOn (fun d : ℝ => 32*d^((α : ℝ)-1)) (Ioc 0 (Real.log 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hη).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<(α : ℝ)-1)).const_mul 32)
  exact (hn.integrable_indicator measurableSet_Ioc).integrableOn.add
    ((integrableOn_exp_mul_Ioi (by linarith : -(1-δ)<0) 0).const_mul 640)

def weightedPoissonDefectBound (α : ℝ≥0) (δ : ℝ) : ℝ :=
  ∫ d in Ioi (0 : ℝ), weightedPoissonDefectMajorant α δ d

theorem weightedPoissonDefectBound_nonneg (α : ℝ≥0) (δ : ℝ) : 0≤weightedPoissonDefectBound α δ :=
  integral_nonneg (fun d => weightedPoissonDefectMajorant_nonneg α δ d)


end Steklov.Realization.Analytic
