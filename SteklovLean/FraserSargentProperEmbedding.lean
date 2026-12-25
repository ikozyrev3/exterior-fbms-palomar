module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.Ext
public import Mathlib.Topology.MetricSpace.Contracting
public import SteklovLean.RegularEndGraph

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FraserSargentParametrization
end SteklovLean.FraserSargentParametrization
namespace SteklovLean.FraserSargentPunctureParametrization
end SteklovLean.FraserSargentPunctureParametrization

@[expose] public section

/-! # The entire Fraser–Sargent exterior half-cylinder is properly embedded

Compact preimages are proved from the actual ambient radius, rather than
supplied as geometric hypotheses. The initial circle is retained in the domain.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology
open scoped RealInnerProductSpace
namespace SteklovLean.FraserSargentProperEmbedding
open FraserSargentParametrization FraserSargentPunctureParametrization


abbrev HalfCylinder (T : ℝ) := Set.Ici T × AddCircle (2*Real.pi)


/-- All bounded time segments of the quotient half-cylinder are compact. -/
theorem isCompact_time_truncation (T U : ℝ) :
    IsCompact {q : HalfCylinder T | (q.1 : ℝ) ≤ U} := by
  have he : IsClosedEmbedding
      (fun q : HalfCylinder T ↦ ((q.1 : ℝ), q.2)) :=
    (isClosed_Ici.isClosedEmbedding_subtypeVal).prodMap
      (Homeomorph.refl (AddCircle (2*Real.pi))).isClosedEmbedding
  have hc := he.isProperMap.isCompact_preimage
    ((isCompact_Icc (a := T) (b := U)).prod (isCompact_univ :
      IsCompact (Set.univ : Set (AddCircle (2*Real.pi)))))
  convert hc using 1
  ext q
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  exact ⟨fun h ↦ ⟨q.1.2, h⟩, fun h ↦ h.2⟩


end SteklovLean.FraserSargentProperEmbedding


