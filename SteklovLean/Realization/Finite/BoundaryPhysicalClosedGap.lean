module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.Realization.Finite.BoundaryPoleHalfTailNeumannRemainder
public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- On the physical edge the exact continuation of the source half-tail
is determined by the unsigned tangential distance. -/
theorem boundaryPoleNativeHalfTail_edge (c y : ℝ) :
    boundaryPoleNativeHalfTail c (0,y) = -c*|y| *(Real.pi/2) := by
  exact ArticleHalfCorrectionBoundary.edgeCorrection_value c y


/-- Polar angle of the closed right half-plane. On the two boundary rays
it takes the actual limiting values ±π/2. -/
def physicalHalfAngle (x : ℝ × ℝ) : ℝ :=
  if 0 < x.1 then Real.arctan (x.2/x.1)
  else if 0 < x.2 then Real.pi/2 else -(Real.pi/2)

/-- The explicit edge continuation is exactly the article's polar
correction on the closed half-plane away from the centre. -/
theorem boundaryPoleNativeHalfTail_eq_closed_polar (x : ℝ × ℝ)
    (hx : 0 ≤ x.1) (hne : x ≠ (0,0)) :
    boundaryPoleNativeHalfTail 1 x = articleBridgeHalfTailCorrection 1
      (physicalRadiusFlatDisplacement x) (physicalHalfAngle x) := by
  by_cases hp : 0 < x.1
  · rw [boundaryPoleNativeHalfTail_eq_article 1 x hp]
    simp [physicalHalfAngle,hp,physicalRadiusFlatDisplacement]
  · have hx0 : x.1 = 0 := le_antisymm (le_of_not_gt hp) hx
    have hy : x.2 ≠ 0 := by
      intro h
      apply hne
      ext <;> simp [hx0,h]
    have he : x = (0,x.2) := by ext <;> simp [hx0]
    rw [he,boundaryPoleNativeHalfTail_edge]
    by_cases hypos : 0 < x.2
    · simp [physicalHalfAngle,articleBridgeHalfTailCorrection,articleBridgeHalfA,
        physicalRadiusFlatDisplacement,Real.sqrt_sq_eq_abs,hypos]
    · have hyneg : x.2 < 0 := lt_of_le_of_ne (le_of_not_gt hypos) hy
      simp [physicalHalfAngle,articleBridgeHalfTailCorrection,articleBridgeHalfA,
        physicalRadiusFlatDisplacement,Real.sqrt_sq_eq_abs,hypos]

namespace BridgeScale


end BridgeScale

end SteklovLean.Realization.Finite


