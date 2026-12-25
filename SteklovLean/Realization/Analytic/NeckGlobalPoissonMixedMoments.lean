module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularMoments
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonBoundaryKernelBounds
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedBochner

@[expose] public section

/-! Actual moments of the genuine mixed-source integral, including the signed sine/cosine exchange. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_3923d04a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalPoissonMixedDefectCircle_moment {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (globalPoissonMixedDefectCircle q s d) =
      (if sine then -(n : ℝ) else (n : ℝ))*Real.exp (-d)^n*
        (continuousAngularMomentCLM (!sine) (n : ℤ) (globalSourceAngularSlice q (s-d))-
          continuousAngularMomentCLM (!sine) (n : ℤ) (globalSourceAngularSlice q (s+d)))/2 := by
  let r := Real.exp (-d)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let F := globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)
  let L : C(AddCircle (2*Real.pi),ℝ) := ⟨circlePoissonAngularKernel r,continuous_circlePoissonAngularKernel hr0 hr1⟩
  let G := circleKernelConvolutionMap L F
  have he : globalPoissonMixedDefectCircle q s d = (1/2 : ℝ) • G := by
    ext θ
    rw [globalPoissonMixedDefectCircle_value q s hd]
    change circlePoissonAngularValue r F θ/2 = (1/2 : ℝ)*circlePoissonAngularValue r F θ
    ring
  rw [he,map_smul]
  change (1/2 : ℝ)*angularMoment (2*Real.pi) (fun θ => circlePoissonAngularValue r F θ) sine (n : ℤ) = _
  rw [angularMoment_circlePoissonAngularValue hr0 hr1]
  have hm := (continuousAngularMomentCLM (!sine) (n : ℤ)).map_sub
    (globalSourceAngularSlice q (s-d)) (globalSourceAngularSlice q (s+d))
  change angularMoment (2*Real.pi) F (!sine) (n : ℤ) = _ at hm
  rw [hm]
  ring

theorem globalPoissonMixedDefectBochner_moment {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (globalPoissonMixedDefectBochner q s) =
      ∫ d in Ioi (0 : ℝ), (if sine then -(n : ℝ) else (n : ℝ))*Real.exp (-d)^n*
        (continuousAngularMomentCLM (!sine) (n : ℤ) (globalSourceAngularSlice q (s-d))-
          continuousAngularMomentCLM (!sine) (n : ℤ) (globalSourceAngularSlice q (s+d)))/2 := by
  rw [globalPoissonMixedDefectBochner_moment_comm hα0 q s sine (n : ℤ)]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => globalPoissonMixedDefectCircle_moment q s hd sine n


theorem globalPoissonMixedDefectBochner_zero_mode {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) :
    continuousAngularMomentCLM sine 0 (globalPoissonMixedDefectBochner q s) = 0 := by
  have h := globalPoissonMixedDefectBochner_moment hα0 q s sine 0
  cases sine <;> simpa using h

theorem globalPoissonMixedDefectBochner_zero_of_source {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℕ)
    (hq : ∀ t, continuousAngularMomentCLM (!sine) (n : ℤ) (globalSourceAngularSlice q t) = 0) :
    continuousAngularMomentCLM sine (n : ℤ) (globalPoissonMixedDefectBochner q s) = 0 := by
  rw [globalPoissonMixedDefectBochner_moment hα0]
  simp only [hq,sub_self,mul_zero,zero_div,integral_zero]

end Steklov.Realization.Analytic.Neck
