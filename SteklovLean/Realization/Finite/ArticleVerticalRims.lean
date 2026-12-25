module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.AnnulusCylinder
public import SteklovLean.Realization.Finite.ExteriorTarget
public import SteklovLean.Realization.Finite.PhysicalRadiusProjection

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CompactComplementEnds
end SteklovLean.CompactComplementEnds

@[expose] public section

/-! Vertical seam tests for the doubling, where the two opposite
heights give zero middle displacement. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds
variable {c : ℝ}

def fullHorizontalRadius (p : HalfCylinder (Real.artanh c)) (Z : ExteriorAmbient) :=
  ‖physicalRadiusProjection c p.1 (Real.Angle.toReal (p.2 : Real.Angle))
    (Z - annulusCylinderPosition c p)‖

theorem fullHorizontalRadius_lipschitz (p : HalfCylinder (Real.artanh c))
    (Z W : ExteriorAmbient) :
    fullHorizontalRadius p Z - fullHorizontalRadius p W ≤ ‖Z-W‖ := by
  let L := physicalRadiusProjection c p.1 (Real.Angle.toReal (p.2 : Real.Angle))
  have hL : ‖L‖ ≤ 1 := Submodule.starProjection_norm_le _
  unfold fullHorizontalRadius
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← map_sub,sub_sub_sub_cancel_right]
  exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)


variable {U V : Type}


variable [Fintype U] [Fintype V]


end SteklovLean.Realization.Finite.BridgeScale
