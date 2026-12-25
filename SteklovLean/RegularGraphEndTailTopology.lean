module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Topology.MetricSpace.Contracting
public import SteklovLean.RegularEndArticleCarrier
public import SteklovLean.RegularEndSmoothParametrization

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.RegularEndArticleSheetSeparation
end SteklovLean.RegularEndArticleSheetSeparation
namespace SteklovLean.RegularEndCartesianRestriction
end SteklovLean.RegularEndCartesianRestriction
namespace SteklovLean.RegularGraphEndRestriction
end SteklovLean.RegularGraphEndRestriction

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Manifold
namespace SteklovLean.RegularGraphEndTailTopology
open ImmersionCoordinates RegularEndArticleCarrier RegularEndGraph
open RegularEndSmoothParametrization RegularEndCartesianRestriction
open RegularGraphEndRestriction RegularEndArticleSheetSeparation
open HuberOssermanGraphCarrier RegularEndCoordinateGrowth

theorem positiveExteriorBase_connectedSpace {R : ℝ} (hR : 0 < R) :
    ConnectedSpace (positiveExteriorBase R) := by
  letI : ConnectedSpace (Ioi (max (Real.log R) 0)) :=
    isConnected_iff_connectedSpace.mp isConnected_Ioi
  let f : (Ioi (max (Real.log R) 0) × AddCircle (2 * Real.pi)) → positiveExteriorCylinderDomain R := fun q ↦
    ⟨(⟨q.1.1, by
      change Real.log R < q.1.1
      exact (le_max_left (Real.log R) 0).trans_lt q.1.2⟩, q.2),
      (le_max_right (Real.log R) 0).trans_lt q.1.2⟩
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hs : Function.Surjective f := by
    rintro ⟨⟨t, θ⟩, ht⟩
    exact ⟨(⟨t.1, max_lt t.2 ht⟩, θ), rfl⟩
  letI : ConnectedSpace (positiveExteriorCylinderDomain R) := hs.connectedSpace hf
  exact (positiveExteriorBaseHomeomorph hR).surjective.connectedSpace
    (positiveExteriorBaseHomeomorph hR).continuous

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ RegularEndArticleCarrier.GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}


end SteklovLean.RegularGraphEndTailTopology


