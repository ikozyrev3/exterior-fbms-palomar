module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.HigherCodimensionStandardExteriorFBMS
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! Literal geometric core of Definition efbms, on an actual smooth immersed
surface with boundary. Orientability and the scalar curvature/Jacobi conventions
are separate: this structure does not contain them. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionChartConormal
open HigherCodimensionImmersionMinimalCoordinates
open HigherCodimensionStandardExteriorFBMS (standardBasis)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Geometric data used by the exact normal tube and its projection. This
package has no minimality assumption: properness has the literal closed
exterior as target, and all boundary geometry belongs to the actual immersion. -/
structure ArticleExteriorProjectionCore
    (F : C2Immersion 3 (M := M) (𝓡∂ 2)) : Prop where
  smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ExteriorAmbient) ∞ F.toFun
  exterior : ∀ p, 1 ≤ ‖F.toFun p‖
  proper : IsProperMap (exteriorCorestriction F.toFun exterior)
  sphere_preimage : ∀ p, ‖F.toFun p‖ = 1 ↔ p ∈ (𝓡∂ 2).boundary M
  conormal_eq : ∀ p ∈ (𝓡∂ 2).boundary M,
    ambientDifferential F p (conormal F standardBasis p p) = -F.toFun p

/-- Defining conditions only. Every differential and conormal belongs to the
induced metric of F. -/
structure ArticleExteriorMinimalCore
    (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    extends ArticleExteriorProjectionCore F : Prop where
  minimal : IsMinimalImmersion F (by simp)

instance (F : C2Immersion 3 (M := M) (𝓡∂ 2)) :
    Coe (ArticleExteriorMinimalCore F) (ArticleExteriorProjectionCore F) :=
  ⟨fun G => G.toArticleExteriorProjectionCore⟩

variable {F : C2Immersion 3 (M := M) (𝓡∂ 2)}

/-- The sign in the article follows from genuine boundary geometry, including
an inward chart ray staying in the exterior; it is not an assumed sign. -/
theorem exteriorFBMS_conormal_eq
    (G : HigherCodimensionStandardExteriorFBMS.ExteriorFBMS F)
    (p : M) (hp : p ∈ (𝓡∂ 2).boundary M) :
    ambientDifferential F p (conormal F standardBasis p p) = -F.toFun p := by
  simpa only [G.boundaryPointData_outwardConormal] using
    (G.boundaryPointData p hp).ambientDifferential_outwardConormal_eq_neg_position

theorem exteriorFBMS_articleCore
    (G : HigherCodimensionStandardExteriorFBMS.ExteriorFBMS F) :
    ArticleExteriorMinimalCore F where
  toArticleExteriorProjectionCore := {
    smooth := G.smooth
    exterior := G.exterior
    proper := (exteriorCorestriction_proper_iff F.toFun G.exterior
      G.smooth.continuous).mpr G.proper
    sphere_preimage := G.sphere_preimage
    conormal_eq := exteriorFBMS_conormal_eq G
  }
  minimal := G.minimal


theorem exteriorFBMS_boundary_nonempty [Nonempty M]
    (G : HigherCodimensionStandardExteriorFBMS.ExteriorFBMS F) :
    ((𝓡∂ 2).boundary M).Nonempty := by
  obtain ⟨q, _, hq⟩ := G.boundary_on_component (Classical.arbitrary M)
  exact ⟨q, hq⟩


end SteklovLean.Realization.Finite


