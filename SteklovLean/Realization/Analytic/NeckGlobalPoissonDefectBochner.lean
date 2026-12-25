module

public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefectIntegral

@[expose] public section

/-! Genuine continuous-circle Bochner integral of the whole radial defect. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_4b15a8f7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonRadialDefectCircle {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s d : ℝ) :
    C(AddCircle (2 * Real.pi),ℝ) :=
  if hd : 0 < d then ⟨globalPoissonRadialDefect q s d,
    (continuous_globalPoissonRadialDefect q).comp
      (show Continuous (fun θ : AddCircle (2 * Real.pi) => ((⟨d,hd⟩ : Ioi (0 : ℝ)),(s,θ))) by fun_prop)⟩ else 0

@[simp] theorem globalPoissonRadialDefectCircle_value {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) (θ : AddCircle (2 * Real.pi)) :
    globalPoissonRadialDefectCircle q s d θ = globalPoissonRadialDefect q s d θ := by
  simp only [globalPoissonRadialDefectCircle,dite_eq_left hd,ContinuousMap.coe_mk]

theorem norm_globalPoissonRadialDefectCircle_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) :
    ‖globalPoissonRadialDefectCircle q s d‖ ≤ ‖q‖ * globalPoissonDefectMajorant α d := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg q) (globalPoissonDefectMajorant_nonneg α d))).mpr
  intro θ
  simpa only [Real.norm_eq_abs,globalPoissonRadialDefectCircle_value q s hd] using
    abs_globalPoissonRadialDefect_le_majorant q s hd θ

theorem continuousOn_globalPoissonRadialDefectCircle {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) :
    ContinuousOn (globalPoissonRadialDefectCircle q s) (Ioi (0 : ℝ)) := by
  let F : C(Ioi (0 : ℝ) × AddCircle (2 * Real.pi),ℝ) :=
    ⟨fun p => globalPoissonRadialDefect q s p.1.val p.2,
      (continuous_globalPoissonRadialDefect q).comp
        (show Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) => (p.1,(s,p.2))) by fun_prop)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  apply F.curry.continuous.congr
  intro d
  ext θ
  exact (globalPoissonRadialDefectCircle_value q s d.property θ).symm

theorem integrableOn_globalPoissonRadialDefectCircle {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) :
    IntegrableOn (globalPoissonRadialDefectCircle q s) (Ioi 0) volume := by
  apply ((integrableOn_globalPoissonDefectMajorant hα0).const_mul ‖q‖).mono'
    ((continuousOn_globalPoissonRadialDefectCircle q s).aestronglyMeasurable (μ := volume) measurableSet_Ioi)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => norm_globalPoissonRadialDefectCircle_le q s hd

def globalPoissonRadialDefectBochner {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) :
    C(AddCircle (2 * Real.pi),ℝ) := ∫ d in Ioi (0 : ℝ), globalPoissonRadialDefectCircle q s d

theorem globalPoissonRadialDefectBochner_value {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    globalPoissonRadialDefectBochner q s θ = globalPoissonRadialDefectIntegral q s θ := by
  have h := (ContinuousMap.evalCLM (R := ℝ) θ).integral_comp_comm
    (integrableOn_globalPoissonRadialDefectCircle hα0 q s)
  change (∫ d in Ioi (0 : ℝ), globalPoissonRadialDefectCircle q s d) θ = _
  apply h.symm.trans
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => globalPoissonRadialDefectCircle_value q s hd θ

theorem norm_globalPoissonRadialDefectBochner_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) :
    ‖globalPoissonRadialDefectBochner q s‖ ≤ globalPoissonDefectBound α * ‖q‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (globalPoissonDefectBound_nonneg α) (norm_nonneg q))).mpr
  intro θ
  rw [Real.norm_eq_abs,globalPoissonRadialDefectBochner_value hα0 q s θ]
  exact abs_globalPoissonRadialDefectIntegral_le hα0 q s θ

theorem globalPoissonRadialDefectBochner_moment_comm {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℤ) :
    continuousAngularMomentCLM sine n (globalPoissonRadialDefectBochner q s) =
      ∫ d in Ioi (0 : ℝ), continuousAngularMomentCLM sine n (globalPoissonRadialDefectCircle q s d) :=
  ((continuousAngularMomentCLM sine n).integral_comp_comm
    (integrableOn_globalPoissonRadialDefectCircle hα0 q s)).symm

end Steklov.Realization.Analytic.Neck
