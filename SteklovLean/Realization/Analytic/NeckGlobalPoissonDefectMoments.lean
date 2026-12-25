module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBounds
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialModeResponse
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefectBochner

@[expose] public section

/-! Actual Fourier moments of the full radial integral from genuine differentiated convolution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_f63f8267_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalPoissonRadialDefectCircle_moment {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (globalPoissonRadialDefectCircle q s d) =
      (n : ℝ) * (Real.exp (-d))^n *
        (continuousAngularMomentCLM sine (n : ℤ) (globalSourceAngularSlice q s) -
          continuousAngularMomentCLM sine (n : ℤ) (globalSourceAngularSlice q (s+d))) := by
  let r := Real.exp (-d)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let F := globalSourceAngularSlice q s - globalSourceAngularSlice q (s+d)
  let R : C(AddCircle (2 * Real.pi),ℝ) := ⟨circlePoissonRadialValue r F,
    (continuous_circlePoissonRadialValue F).comp
      (show Continuous (fun θ : AddCircle (2 * Real.pi) => ((⟨r,hr0,hr1⟩ : Ioo (0 : ℝ) 1),θ)) by fun_prop)⟩
  have he : globalPoissonRadialDefectCircle q s d = r • R := by
    ext θ
    rw [globalPoissonRadialDefectCircle_value q s hd]
    rfl
  rw [he,map_smul]
  change r * angularMoment (2 * Real.pi) (fun θ => circlePoissonRadialValue r F θ) sine (n : ℤ) = _
  rw [angularMoment_circlePoissonRadialValue hr0 hr1 F n sine]
  have hm := (continuousAngularMomentCLM sine (n : ℤ)).map_sub
    (globalSourceAngularSlice q s) (globalSourceAngularSlice q (s+d))
  change angularMoment (2 * Real.pi) F sine (n : ℤ) = _ at hm
  rw [hm]
  have hp : r * ((n : ℝ) * r^(n-1)) = (n : ℝ) * r^n := by
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one,pow_succ]; ring
  rw [← mul_assoc,hp]

theorem globalPoissonRadialDefectBochner_moment {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (globalPoissonRadialDefectBochner q s) =
      ∫ d in Ioi (0 : ℝ), (n : ℝ) * (Real.exp (-d))^n *
        (continuousAngularMomentCLM sine (n : ℤ) (globalSourceAngularSlice q s) -
          continuousAngularMomentCLM sine (n : ℤ) (globalSourceAngularSlice q (s+d))) := by
  rw [globalPoissonRadialDefectBochner_moment_comm hα0 q s sine (n : ℤ)]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => globalPoissonRadialDefectCircle_moment q s hd sine n

theorem angularMoment_globalPoissonRadialDefectIntegral {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℕ) :
    angularMoment (2 * Real.pi) (globalPoissonRadialDefectIntegral q s) sine (n : ℤ) =
      ∫ d in Ioi (0 : ℝ), (n : ℝ) * (Real.exp (-d))^n *
        (continuousAngularMomentCLM sine (n : ℤ) (globalSourceAngularSlice q s) -
          continuousAngularMomentCLM sine (n : ℤ) (globalSourceAngularSlice q (s+d))) := by
  have he : (globalPoissonRadialDefectBochner q s : AddCircle (2 * Real.pi) → ℝ) =
      globalPoissonRadialDefectIntegral q s := funext (globalPoissonRadialDefectBochner_value hα0 q s)
  rw [← he]
  exact globalPoissonRadialDefectBochner_moment hα0 q s sine n

theorem angularMoment_globalPoissonRadialDefectIntegral_zero_mode {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) :
    angularMoment (2 * Real.pi) (globalPoissonRadialDefectIntegral q s) sine 0 = 0 := by
  have h := angularMoment_globalPoissonRadialDefectIntegral hα0 q s sine 0
  simpa only [Nat.cast_zero,zero_mul,integral_zero] using h

theorem angularMoment_globalPoissonRadialDefectIntegral_zero_of_source {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℕ)
    (hzero : ∀ t : ℝ, continuousAngularMomentCLM sine (n : ℤ) (globalSourceAngularSlice q t) = 0) :
    angularMoment (2 * Real.pi) (globalPoissonRadialDefectIntegral q s) sine (n : ℤ) = 0 := by
  rw [angularMoment_globalPoissonRadialDefectIntegral hα0 q s sine n]
  simp only [hzero,sub_self,mul_zero,integral_zero]

end Steklov.Realization.Analytic.Neck
