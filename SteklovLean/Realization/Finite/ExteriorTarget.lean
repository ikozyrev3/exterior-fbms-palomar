module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section

/-! The article's exterior includes the unit sphere. Properness is independent
of whether the immersion is viewed in this closed exterior or in ambient space. -/
noncomputable section
open Set
namespace SteklovLean.Realization.Finite

abbrev ExteriorAmbient := EuclideanSpace ℝ (Fin 3)

def closedUnitExterior : Set ExteriorAmbient := {z | 1 ≤ ‖z‖}

abbrev ArticleExterior := ↥closedUnitExterior

theorem closedUnitExterior_isClosed : IsClosed closedUnitExterior :=
  isClosed_le continuous_const continuous_norm


def exteriorCorestriction {M : Type*} (f : M → ExteriorAmbient)
    (hf : ∀ p, 1 ≤ ‖f p‖) : M → ArticleExterior := fun p ↦ ⟨f p, hf p⟩

theorem exteriorCorestriction_proper_iff {M : Type*} [TopologicalSpace M]
    (f : M → ExteriorAmbient) (hf : ∀ p, 1 ≤ ‖f p‖)
    (hcont : Continuous f) :
    IsProperMap (exteriorCorestriction f hf) ↔ IsProperMap f := by
  constructor
  · intro h
    exact closedUnitExterior_isClosed.isProperMap_subtypeVal.comp h
  · intro h
    exact isProperMap_of_comp_of_inj (hcont.subtype_mk hf)
      continuous_subtype_val h Subtype.val_injective


end SteklovLean.Realization.Finite


