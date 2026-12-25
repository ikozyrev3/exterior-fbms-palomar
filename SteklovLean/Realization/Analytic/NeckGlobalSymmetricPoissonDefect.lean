module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonGreenMoments

@[expose] public section

/-! A genuine bounded continuous symmetric contribution with identified Green moments. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_e30a5e1c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalSymmetricPoissonDefect {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) :
    C(AddCircle (2 * Real.pi),ℝ) :=
  (1/2 : ℝ) • (globalPoissonRadialDefectBochner q s +
    globalPoissonRadialDefectBochner (globalReflectionSource q) (-s))

theorem globalSymmetricPoissonDefect_value {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    globalSymmetricPoissonDefect q s θ =
      (globalPoissonRadialDefectIntegral q s θ +
        globalPoissonRadialDefectIntegral (globalReflectionSource q) (-s) θ)/2 := by
  change (1/2 : ℝ) * (globalPoissonRadialDefectBochner q s θ +
    globalPoissonRadialDefectBochner (globalReflectionSource q) (-s) θ) = _
  rw [globalPoissonRadialDefectBochner_value hα0,globalPoissonRadialDefectBochner_value hα0]
  ring

theorem norm_globalSymmetricPoissonDefect_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) :
    ‖globalSymmetricPoissonDefect q s‖ ≤ globalPoissonDefectBound α * ‖q‖ := by
  have h0 := norm_globalPoissonRadialDefectBochner_le hα0 q s
  have h1 := (norm_globalPoissonRadialDefectBochner_le hα0 (globalReflectionSource q) (-s)).trans
    (mul_le_mul_of_nonneg_left (norm_globalReflectionSource_le q) (globalPoissonDefectBound_nonneg α))
  unfold globalSymmetricPoissonDefect
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h0 h1))
    (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq (by ring)

theorem continuous_globalSymmetricPoissonDefect {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : GlobalAngularCylinder => globalSymmetricPoissonDefect q p.1 p.2) := by
  have he : (fun p : GlobalAngularCylinder => globalSymmetricPoissonDefect q p.1 p.2) =
      fun p => (globalPoissonRadialDefectIntegral q p.1 p.2 +
        globalPoissonRadialDefectIntegral (globalReflectionSource q) (-p.1) p.2)/2 :=
    funext fun p => globalSymmetricPoissonDefect_value hα0 q p.1 p.2
  rw [he]
  exact ((continuous_globalPoissonRadialDefectIntegral hα0 q).add
    ((continuous_globalPoissonRadialDefectIntegral hα0 (globalReflectionSource q)).comp
      (show Continuous (fun p : GlobalAngularCylinder => (-p.1,p.2)) by fun_prop))).div_const 2

theorem globalPoissonRadialDefectBochner_moment_eq_original {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℤ) :
    continuousAngularMomentCLM sine n (globalPoissonRadialDefectBochner q s) =
      angularMoment (2 * Real.pi) (globalPoissonRadialDefectIntegral q s) sine n := by
  have he : (globalPoissonRadialDefectBochner q s : AddCircle (2 * Real.pi) → ℝ) =
      globalPoissonRadialDefectIntegral q s := funext (globalPoissonRadialDefectBochner_value hα0 q s)
  change angularMoment (2 * Real.pi) (globalPoissonRadialDefectBochner q s) sine n = _
  rw [he]

theorem globalSymmetricPoissonDefect_moment_eq_second_deriv {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α)
    (s : ℝ) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    continuousAngularMomentCLM sine (n : ℤ) (globalSymmetricPoissonDefect q s) =
      deriv (deriv (wholeLineFlatGreen (n : ℝ) (globalSourceMomentBounded q sine (n : ℤ)))) s := by
  unfold globalSymmetricPoissonDefect
  rw [map_smul,map_add]
  change (1/2 : ℝ) * (_ + _) = _
  rw [globalPoissonRadialDefectBochner_moment_eq_original hα0,
    globalPoissonRadialDefectBochner_moment_eq_original hα0]
  have h := globalPoissonDefect_symmetric_moment_eq_second_deriv hα0 q s sine hn
  convert h using 1
  ring

theorem globalSymmetricPoissonDefect_zero_mode {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) :
    continuousAngularMomentCLM sine 0 (globalSymmetricPoissonDefect q s) = 0 := by
  unfold globalSymmetricPoissonDefect
  rw [map_smul,map_add]
  change (1/2 : ℝ) * (_ + _) = 0
  rw [globalPoissonRadialDefectBochner_moment_eq_original hα0,
    globalPoissonRadialDefectBochner_moment_eq_original hα0,
    angularMoment_globalPoissonRadialDefectIntegral_zero_mode hα0,
    angularMoment_globalPoissonRadialDefectIntegral_zero_mode hα0]
  ring

end Steklov.Realization.Analytic.Neck
