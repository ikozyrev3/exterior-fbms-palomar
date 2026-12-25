module

public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedIntegral

@[expose] public section

/-! Genuine continuous-circle Bochner integral of the whole mixed-source contribution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_7bdbe534_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonMixedDefectCircle {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s d : ℝ) :
    C(AddCircle (2 * Real.pi),ℝ) :=
  if hd : 0 < d then ⟨globalPoissonMixedDefect q s d,by
    have h := (continuous_globalPoissonMixedDefect q).comp
      (show Continuous (fun θ : AddCircle (2 * Real.pi) => ((⟨d,hd⟩ : Ioi (0 : ℝ)),(s,θ))) by fun_prop)
    simpa only [Function.comp_def] using! h⟩ else 0

@[simp] theorem globalPoissonMixedDefectCircle_value {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) (θ : AddCircle (2 * Real.pi)) :
    globalPoissonMixedDefectCircle q s d θ = globalPoissonMixedDefect q s d θ := by
  simp only [globalPoissonMixedDefectCircle,dite_eq_left hd,ContinuousMap.coe_mk]

theorem norm_globalPoissonMixedDefectCircle_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) :
    ‖globalPoissonMixedDefectCircle q s d‖ ≤ ‖q‖ * globalPoissonDefectMajorant α d := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg q) (globalPoissonDefectMajorant_nonneg α d))).mpr
  intro θ
  simpa only [Real.norm_eq_abs,globalPoissonMixedDefectCircle_value q s hd] using
    abs_globalPoissonMixedDefect_le_majorant q s hd θ

theorem continuousOn_globalPoissonMixedDefectCircle {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) :
    ContinuousOn (globalPoissonMixedDefectCircle q s) (Ioi (0 : ℝ)) := by
  let F : C(Ioi (0 : ℝ) × AddCircle (2 * Real.pi),ℝ) :=
    ⟨fun p => globalPoissonMixedDefect q s p.1.val p.2,by
      have h := (continuous_globalPoissonMixedDefect q).comp
        (show Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) => (p.1,(s,p.2))) by fun_prop)
      simpa only [Function.comp_def] using! h⟩
  rw [continuousOn_iff_continuous_domRestrict]
  apply F.curry.continuous.congr
  intro d
  ext θ
  exact (globalPoissonMixedDefectCircle_value q s d.property θ).symm

theorem integrableOn_globalPoissonMixedDefectCircle {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) :
    IntegrableOn (globalPoissonMixedDefectCircle q s) (Ioi 0) volume := by
  apply ((integrableOn_globalPoissonDefectMajorant hα0).const_mul ‖q‖).mono'
    ((continuousOn_globalPoissonMixedDefectCircle q s).aestronglyMeasurable (μ := volume) measurableSet_Ioi)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => norm_globalPoissonMixedDefectCircle_le q s hd

def globalPoissonMixedDefectBochner {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) :
    C(AddCircle (2 * Real.pi),ℝ) := ∫ d in Ioi (0 : ℝ), globalPoissonMixedDefectCircle q s d

theorem globalPoissonMixedDefectBochner_value {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    globalPoissonMixedDefectBochner q s θ = globalPoissonMixedDefectIntegral q s θ := by
  have h := (ContinuousMap.evalCLM (R := ℝ) θ).integral_comp_comm
    (integrableOn_globalPoissonMixedDefectCircle hα0 q s)
  change (∫ d in Ioi (0 : ℝ), globalPoissonMixedDefectCircle q s d) θ = _
  apply h.symm.trans
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => globalPoissonMixedDefectCircle_value q s hd θ

theorem norm_globalPoissonMixedDefectBochner_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) :
    ‖globalPoissonMixedDefectBochner q s‖ ≤ globalPoissonDefectBound α * ‖q‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (globalPoissonDefectBound_nonneg α) (norm_nonneg q))).mpr
  intro θ
  rw [Real.norm_eq_abs,globalPoissonMixedDefectBochner_value hα0 q s θ]
  exact abs_globalPoissonMixedDefectIntegral_le hα0 q s θ

theorem globalPoissonMixedDefectBochner_moment_comm {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℤ) :
    continuousAngularMomentCLM sine n (globalPoissonMixedDefectBochner q s) =
      ∫ d in Ioi (0 : ℝ), continuousAngularMomentCLM sine n (globalPoissonMixedDefectCircle q s d) :=
  ((continuousAngularMomentCLM sine n).integral_comp_comm
    (integrableOn_globalPoissonMixedDefectCircle hα0 q s)).symm

end Steklov.Realization.Analytic.Neck
