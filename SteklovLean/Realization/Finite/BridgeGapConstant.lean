module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.PhysicalRadiusProjection
public import SteklovLean.Realization.Finite.PoleFieldRegularPart

@[expose] public section

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
set_option maxHeartbeats 1300000

def projectedRadius {c : ℝ} (p q : HalfCylinder (Real.artanh c)) :=
  annulusPhysicalPoleRadius c p.1 (Real.Angle.toReal p.2) (cylinderPoleCoordinates p q)


