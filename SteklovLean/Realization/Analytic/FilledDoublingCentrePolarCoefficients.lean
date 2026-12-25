module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.HigherCircleHolder
public import SteklovLean.Realization.Analytic.HoleDyadicPoissonCoordinates

@[expose] public section

/-! Actual centre drift rotated into polar components, with joint physical bounds. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_01916ff3_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeDyadicAngularProjection : C(HoleDyadicCylinder,AddCircle (2*Real.pi)) :=
  ⟨Prod.snd,continuous_snd⟩

theorem holeDyadicAngularProjection_lipschitz : LipschitzWith 1 holeDyadicAngularProjection := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  exact (show dist p.2 q.2≤dist p q from le_max_right _ _).trans_eq (by simp)

def holeDyadicAngularModeSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (sine : Bool) : Source HoleDyadicCylinder α :=
  nonexpandingSourcePullback holeDyadicAngularProjection holeDyadicAngularProjection_lipschitz
    (realAngularModeSource sine 1 α hα1)

theorem norm_holeDyadicAngularModeSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (sine : Bool) :
    ‖holeDyadicAngularModeSource hα1 sine‖≤2 := by
  exact (norm_nonexpandingSourcePullback_le _ _ _).trans (by
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using norm_realAngularModeSource_le sine (by norm_num : 1≤(1 : ℕ)) α hα1)


end Steklov.Realization.Analytic
