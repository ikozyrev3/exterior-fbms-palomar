module

public import SteklovLean.Realization.Analytic.NeckFlatGreenDefectIdentity
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefectMoments
public import SteklovLean.Realization.Analytic.NeckGlobalSourceReflection

@[expose] public section

/-! Actual Poisson-defect moments identify the scalar Green Hessian coefficients. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_8e250840_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalPoissonDefect_moment_eq_flatRightDefect {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℕ) :
    angularMoment (2 * Real.pi) (globalPoissonRadialDefectIntegral q s) sine (n : ℤ) =
      flatRightDefect (n : ℝ) (globalSourceMomentBounded q sine (n : ℤ)) s := by
  rw [angularMoment_globalPoissonRadialDefectIntegral hα0 q s sine n]
  unfold flatRightDefect
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  dsimp only
  rw [← Real.exp_nat_mul]
  simp only [globalSourceMomentBounded_value]
  congr 3
  ring


theorem globalPoissonDefect_reflected_moment_eq_flatLeftDefect {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : ℕ) :
    angularMoment (2 * Real.pi) (globalPoissonRadialDefectIntegral (globalReflectionSource q) (-s))
      sine (n : ℤ) = flatLeftDefect (n : ℝ) (globalSourceMomentBounded q sine (n : ℤ)) s := by
  rw [globalPoissonDefect_moment_eq_flatRightDefect hα0]
  unfold flatRightDefect flatLeftDefect
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  dsimp only
  simp only [globalSourceMomentBounded_reflection,neg_neg]
  rw [show -(-s+d) = s-d by ring]

theorem globalPoissonDefect_symmetric_moment_eq_second_deriv {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α)
    (s : ℝ) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    (angularMoment (2 * Real.pi) (globalPoissonRadialDefectIntegral q s) sine (n : ℤ) +
      angularMoment (2 * Real.pi) (globalPoissonRadialDefectIntegral (globalReflectionSource q) (-s))
        sine (n : ℤ))/2 =
      deriv (deriv (wholeLineFlatGreen (n : ℝ) (globalSourceMomentBounded q sine (n : ℤ)))) s := by
  rw [globalPoissonDefect_moment_eq_flatRightDefect hα0,
    globalPoissonDefect_reflected_moment_eq_flatLeftDefect hα0,
    second_deriv_wholeLineFlatGreen_eq_defects (by exact_mod_cast hn)]

end Steklov.Realization.Analytic.Neck
