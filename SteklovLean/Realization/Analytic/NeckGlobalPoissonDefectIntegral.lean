module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefect

@[expose] public section

/-! Genuine whole-half-line radial-defect integral with source-uniform domination. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_335e2994_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonDefectMajorant (α : ℝ≥0) (d : ℝ) : ℝ :=
  (Ioc (0 : ℝ) (Real.log 2)).indicator (fun x => 4 * x^((α : ℝ)-1)) d + 160 * Real.exp (-d)

theorem globalPoissonDefectMajorant_nonneg (α : ℝ≥0) (d : ℝ) : 0 ≤ globalPoissonDefectMajorant α d := by
  unfold globalPoissonDefectMajorant
  apply add_nonneg
  · apply indicator_nonneg
    intro x hx
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _)
  · positivity

theorem integrableOn_globalPoissonDefectMajorant {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) :
    IntegrableOn (globalPoissonDefectMajorant α) (Ioi 0) volume := by
  have hη : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hn : IntegrableOn (fun d : ℝ => 4 * d^((α : ℝ)-1)) (Ioc 0 (Real.log 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hη).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (α : ℝ)-1)).const_mul 4)
  exact (hn.integrable_indicator measurableSet_Ioc).integrableOn.add
    ((integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul 160)

theorem abs_globalPoissonRadialDefect_le_majorant {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) (θ : AddCircle (2 * Real.pi)) :
    |globalPoissonRadialDefect q s d θ| ≤ ‖q‖ * globalPoissonDefectMajorant α d := by
  have he : Real.exp (-(Real.log 2)) = (1 : ℝ)/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  by_cases hnear : d ≤ Real.log 2
  · have hr : (1 : ℝ)/2 ≤ Real.exp (-d) := by rw [← he]; exact Real.exp_le_exp.mpr (by linarith)
    have h := abs_globalPoissonRadialDefect_near_le q s hd hr θ
    unfold globalPoissonDefectMajorant
    rw [indicator_of_mem (show d ∈ Ioc (0 : ℝ) (Real.log 2) from ⟨hd,hnear⟩)]
    nlinarith only [h,mul_nonneg (norm_nonneg q) (Real.exp_pos (-d)).le]
  · have hr : Real.exp (-d) ≤ (1 : ℝ)/2 := by rw [← he]; exact Real.exp_le_exp.mpr (by linarith)
    have h := abs_globalPoissonRadialDefect_far_le q s hr θ
    unfold globalPoissonDefectMajorant
    rw [indicator_of_notMem (show d ∉ Ioc (0 : ℝ) (Real.log 2) from fun hm => hnear hm.2),zero_add]
    exact h.trans_eq (by ring)

theorem continuousOn_globalPoissonRadialDefect_increment {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    ContinuousOn (fun d => globalPoissonRadialDefect q s d θ) (Ioi (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_globalPoissonRadialDefect q).comp
    (show Continuous (fun d : Ioi (0 : ℝ) => (d,(s,θ))) from continuous_id.prodMk continuous_const)

theorem integrableOn_globalPoissonRadialDefect {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    IntegrableOn (fun d => globalPoissonRadialDefect q s d θ) (Ioi 0) volume := by
  apply ((integrableOn_globalPoissonDefectMajorant hα0).const_mul ‖q‖).mono'
    ((continuousOn_globalPoissonRadialDefect_increment q s θ).aestronglyMeasurable (μ := volume) measurableSet_Ioi)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => by
    change |globalPoissonRadialDefect q s d θ| ≤ _
    exact abs_globalPoissonRadialDefect_le_majorant q s hd θ

def globalPoissonDefectBound (α : ℝ≥0) : ℝ := ∫ d in Ioi (0 : ℝ), globalPoissonDefectMajorant α d

theorem globalPoissonDefectBound_nonneg (α : ℝ≥0) : 0 ≤ globalPoissonDefectBound α :=
  integral_nonneg (fun d => globalPoissonDefectMajorant_nonneg α d)


def globalPoissonRadialDefectIntegral {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ := ∫ d in Ioi (0 : ℝ), globalPoissonRadialDefect q s d θ

theorem abs_globalPoissonRadialDefectIntegral_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    |globalPoissonRadialDefectIntegral q s θ| ≤ globalPoissonDefectBound α * ‖q‖ := by
  have hb : ∀ᵐ d ∂volume.restrict (Ioi 0), ‖globalPoissonRadialDefect q s d θ‖ ≤ ‖q‖ * globalPoissonDefectMajorant α d := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall fun d hd => by
      change |globalPoissonRadialDefect q s d θ| ≤ _
      exact abs_globalPoissonRadialDefect_le_majorant q s hd θ
  have h := norm_integral_le_of_norm_le ((integrableOn_globalPoissonDefectMajorant hα0).const_mul ‖q‖) hb
  simpa only [globalPoissonRadialDefectIntegral,globalPoissonDefectBound,Real.norm_eq_abs,
    integral_const_mul,integral_mul_const,mul_comm] using! h

theorem continuous_globalPoissonRadialDefectIntegral {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : GlobalAngularCylinder => globalPoissonRadialDefectIntegral q p.1 p.2) := by
  have hm (p : GlobalAngularCylinder) := (integrableOn_globalPoissonRadialDefect hα0 q p.1 p.2).aestronglyMeasurable
  have hb (p : GlobalAngularCylinder) : ∀ᵐ d ∂volume.restrict (Ioi 0),
      ‖globalPoissonRadialDefect q p.1 d p.2‖ ≤ ‖q‖ * globalPoissonDefectMajorant α d := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall fun d hd => by
      change |globalPoissonRadialDefect q p.1 d p.2| ≤ _
      exact abs_globalPoissonRadialDefect_le_majorant q p.1 hd p.2
  have hc : ∀ᵐ d ∂volume.restrict (Ioi 0), Continuous
      (fun p : GlobalAngularCylinder => globalPoissonRadialDefect q p.1 d p.2) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall fun d hd => (continuous_globalPoissonRadialDefect q).comp
      (show Continuous (fun p : GlobalAngularCylinder => ((⟨d,hd⟩ : Ioi (0 : ℝ)),p)) from continuous_const.prodMk continuous_id)
  exact continuous_of_dominated hm hb ((integrableOn_globalPoissonDefectMajorant hα0).const_mul ‖q‖) hc

end Steklov.Realization.Analytic.Neck
