module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledCylinderSource

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! Actual exponential weight of the compact periodized residual. These
are cylinder norms; the conformal density factor is not inserted here. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledCylinderRadialHeight (a : ℝ) : C(FilledCylinder a,ℝ) :=
  ⟨fun p ↦ p.1.val,continuous_subtype_val.comp continuous_fst⟩

theorem filledCylinderRadialHeight_lipschitz (a : ℝ) :
    LipschitzWith 1 (filledCylinderRadialHeight a) := by
  apply LipschitzWith.of_dist_le_mul
  intro p r
  simp only [NNReal.coe_one,one_mul,Prod.dist_eq]
  exact le_max_left _ _


end Steklov.Realization.Analytic
