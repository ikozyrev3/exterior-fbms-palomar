module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefectIntegral
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedContinuity

@[expose] public section

/-! Absolute integrability and continuity of the genuine whole-line mixed-source integral. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_79597a01_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_globalPoissonMixedDefect_le_majorant {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) (θ : AddCircle (2 * Real.pi)) :
    |globalPoissonMixedDefect q s d θ| ≤ ‖q‖ * globalPoissonDefectMajorant α d := by
  have he : Real.exp (-(Real.log 2)) = (1 : ℝ)/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  by_cases hnear : d ≤ Real.log 2
  · have hr : (1 : ℝ)/2 ≤ Real.exp (-d) := by rw [← he]; exact Real.exp_le_exp.mpr (by linarith)
    have h := abs_globalPoissonMixedDefect_near_le q s hd hr θ
    unfold globalPoissonDefectMajorant
    rw [indicator_of_mem (show d ∈ Ioc (0 : ℝ) (Real.log 2) from ⟨hd,hnear⟩)]
    nlinarith only [h,mul_nonneg (norm_nonneg q) (Real.exp_pos (-d)).le,
      mul_nonneg (norm_nonneg q) (Real.rpow_nonneg hd.le ((α : ℝ)-1))]
  · have hr : Real.exp (-d) ≤ (1 : ℝ)/2 := by rw [← he]; exact Real.exp_le_exp.mpr (by linarith)
    have h := abs_globalPoissonMixedDefect_far_le q s hr θ
    unfold globalPoissonDefectMajorant
    rw [indicator_of_notMem (show d ∉ Ioc (0 : ℝ) (Real.log 2) from fun hm => hnear hm.2),zero_add]
    nlinarith only [h,mul_nonneg (norm_nonneg q) (Real.exp_pos (-d)).le]

theorem integrableOn_globalPoissonMixedDefect {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    IntegrableOn (fun d => globalPoissonMixedDefect q s d θ) (Ioi 0) volume := by
  apply ((integrableOn_globalPoissonDefectMajorant hα0).const_mul ‖q‖).mono'
    ((continuousOn_globalPoissonMixedDefect_increment q s θ).aestronglyMeasurable (μ := volume) measurableSet_Ioi)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => by
    change |globalPoissonMixedDefect q s d θ| ≤ _
    exact abs_globalPoissonMixedDefect_le_majorant q s hd θ

def globalPoissonMixedDefectIntegral {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ := ∫ d in Ioi (0 : ℝ), globalPoissonMixedDefect q s d θ

theorem abs_globalPoissonMixedDefectIntegral_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    |globalPoissonMixedDefectIntegral q s θ| ≤ globalPoissonDefectBound α * ‖q‖ := by
  have hb : ∀ᵐ d ∂volume.restrict (Ioi 0), ‖globalPoissonMixedDefect q s d θ‖ ≤ ‖q‖ * globalPoissonDefectMajorant α d := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall fun d hd => by
      change |globalPoissonMixedDefect q s d θ| ≤ _
      exact abs_globalPoissonMixedDefect_le_majorant q s hd θ
  have h := norm_integral_le_of_norm_le ((integrableOn_globalPoissonDefectMajorant hα0).const_mul ‖q‖) hb
  simpa only [globalPoissonMixedDefectIntegral,globalPoissonDefectBound,Real.norm_eq_abs,
    integral_const_mul,integral_mul_const,mul_comm] using! h

theorem continuous_globalPoissonMixedDefectIntegral {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : GlobalAngularCylinder => globalPoissonMixedDefectIntegral q p.1 p.2) := by
  have hm (p : GlobalAngularCylinder) := (integrableOn_globalPoissonMixedDefect hα0 q p.1 p.2).aestronglyMeasurable
  have hb (p : GlobalAngularCylinder) : ∀ᵐ d ∂volume.restrict (Ioi 0),
      ‖globalPoissonMixedDefect q p.1 d p.2‖ ≤ ‖q‖ * globalPoissonDefectMajorant α d := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall fun d hd => by
      change |globalPoissonMixedDefect q p.1 d p.2| ≤ _
      exact abs_globalPoissonMixedDefect_le_majorant q p.1 hd p.2
  have hc : ∀ᵐ d ∂volume.restrict (Ioi 0), Continuous
      (fun p : GlobalAngularCylinder => globalPoissonMixedDefect q p.1 d p.2) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply Filter.Eventually.of_forall
    intro d hd
    have h := (continuous_globalPoissonMixedDefect q).comp
      (show Continuous (fun p : GlobalAngularCylinder => ((⟨d,hd⟩ : Ioi (0 : ℝ)),p)) from continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def] using! h
  exact continuous_of_dominated hm hb ((integrableOn_globalPoissonDefectMajorant hα0).const_mul ‖q‖) hc

end Steklov.Realization.Analytic.Neck
