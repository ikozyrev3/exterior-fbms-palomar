module

public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefect
public import SteklovLean.Realization.Analytic.NeckWholeLineFlatGreenBounds

@[expose] public section

/-! Actual normalized source moments feed the proved whole-line scalar inverse. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_f34470b3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem continuous_globalSourceAngularSlice (α : ℝ≥0) (q : Source GlobalAngularCylinder α) :
    Continuous (globalSourceAngularSlice q) := by
  let F : C(GlobalAngularCylinder,ℝ) := ⟨values q,(values q).continuous⟩
  exact F.curry.continuous

theorem abs_globalSourceMoment_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (sine : Bool) (n : ℤ) (s : ℝ) :
    |continuousAngularMomentCLM sine n (globalSourceAngularSlice q s)| ≤ ‖q‖ :=
  (norm_continuous_angularMoment_le (globalSourceAngularSlice q s) sine n).trans (norm_globalSourceAngularSlice_le q s)

def globalSourceMomentBounded {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (sine : Bool) (n : ℤ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    (⟨fun s => continuousAngularMomentCLM sine n (globalSourceAngularSlice q s),
      (continuousAngularMomentCLM sine n).continuous.comp (continuous_globalSourceAngularSlice α q)⟩ : C(ℝ,ℝ))
    (2 * ‖q‖) (fun s t => by
      rw [Real.dist_eq]
      change |continuousAngularMomentCLM sine n (globalSourceAngularSlice q s) -
        continuousAngularMomentCLM sine n (globalSourceAngularSlice q t)| ≤ 2 * ‖q‖
      exact (abs_sub _ _).trans ((add_le_add (abs_globalSourceMoment_le q sine n s)
        (abs_globalSourceMoment_le q sine n t)).trans_eq (by ring)))

@[simp] theorem globalSourceMomentBounded_value {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (sine : Bool) (n : ℤ) (s : ℝ) :
    globalSourceMomentBounded q sine n s = continuousAngularMomentCLM sine n (globalSourceAngularSlice q s) := rfl

theorem norm_globalSourceMomentBounded_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (sine : Bool) (n : ℤ) : ‖globalSourceMomentBounded q sine n‖ ≤ ‖q‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr (abs_globalSourceMoment_le q sine n)


theorem abs_globalMoment_wholeLineFlatGreen_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (sine : Bool) (n : ℤ) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    |wholeLineFlatGreen k (globalSourceMomentBounded q sine n) s| ≤ ‖q‖ / k^2 :=
  (abs_wholeLineFlatGreen_le hk _ s).trans
    (div_le_div_of_nonneg_right (norm_globalSourceMomentBounded_le q sine n) (sq_nonneg k))

end Steklov.Realization.Analytic.Neck
