module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.AnnulusNormalCurvature

@[expose] public section

/-! Explicit normal differential identities for the actual annulus normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.Realization.Finite
open MazetMendesParametrization (Ambient)


def annulusNormalAngleVector (t θ : ℝ) : Ambient := WithLp.toLp 2
  ![(Real.cosh t)⁻¹ * Real.sin θ, -(Real.cosh t)⁻¹ * Real.cos θ, 0]


theorem annulusNormal_angle_derivative (t θ : ℝ) :
    HasDerivAt (annulusNormal t) (annulusNormalAngleVector t θ) θ := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [annulusNormal, annulusNormalAngleVector]
  · convert (Real.hasDerivAt_cos θ).const_mul (-(Real.cosh t)⁻¹) using 1 <;> first | rfl | ring
  · exact (Real.hasDerivAt_sin θ).const_mul (-(Real.cosh t)⁻¹)
  · exact hasDerivAt_const θ _


end SteklovLean.Realization.Finite


