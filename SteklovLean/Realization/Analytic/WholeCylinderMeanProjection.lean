module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.LocallyUniformLimit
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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen
public import SteklovLean.Realization.Analytic.NeckHigherHeightLipschitz

@[expose] public section

/-! Actual normalized angular mean on the noncompact whole cylinder.
The mean is constructed in the complete Holder carrier on R; compactness
of the radial domain is neither available nor assumed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_b7fe8b39_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem wholeCylinderMean_holder_bound {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s t : ℝ) :
    |globalSourceMomentBounded q false 0 s-globalSourceMomentBounded q false 0 t| ≤
      ‖q‖*dist s t^(α : ℝ) := by
  have he : globalSourceMomentBounded q false 0 s-globalSourceMomentBounded q false 0 t =
      continuousAngularMomentCLM false 0 (globalSourceAngularSlice q s-globalSourceAngularSlice q t) := by
    rw [map_sub]
    rfl
  rw [he,Real.dist_eq]
  exact (norm_continuous_angularMoment_le _ false 0).trans (norm_globalSourceAngularSlice_sub_le q s t)

def wholeCylinderMeanSource {α : ℝ≥0} (q : Source GlobalAngularCylinder α) : Source ℝ α :=
  ofBounded (globalSourceMomentBounded q false 0) ‖q‖ (wholeCylinderMean_holder_bound q)

@[simp] theorem wholeCylinderMeanSource_values {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (t : ℝ) :
    values (wholeCylinderMeanSource q) t=globalSourceMomentBounded q false 0 t := rfl

theorem norm_wholeCylinderMeanSource_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    ‖wholeCylinderMeanSource q‖ ≤ ‖q‖ :=
  (norm_ofBounded_le _ (norm_nonneg q) _).trans
    (max_le (norm_globalSourceMomentBounded_le q false 0) le_rfl)

def wholeCylinderMeanSourceLinear (α : ℝ≥0) : Source GlobalAngularCylinder α →ₗ[ℝ] Source ℝ α where
  toFun := wholeCylinderMeanSource
  map_add' q r := by
    apply source_ext
    intro t
    change continuousAngularMomentCLM false 0 (globalSourceAngularSlice q t+globalSourceAngularSlice r t) = _
    exact map_add _ _ _
  map_smul' c q := by
    apply source_ext
    intro t
    change continuousAngularMomentCLM false 0 (c • globalSourceAngularSlice q t) = _
    exact map_smul _ _ _

def wholeCylinderMeanSourceCLM (α : ℝ≥0) : Source GlobalAngularCylinder α →L[ℝ] Source ℝ α :=
  (wholeCylinderMeanSourceLinear α).mkContinuous 1 (fun q => by
    simpa only [one_mul] using! norm_wholeCylinderMeanSource_le q)

def wholeCylinderRadialProjection : C(GlobalAngularCylinder,ℝ) := ⟨Prod.fst,continuous_fst⟩

theorem wholeCylinderRadialProjection_lipschitz : LipschitzWith 1 wholeCylinderRadialProjection := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change |p.1-q.1| ≤ (1 : ℝ)*max |p.1-q.1| (dist p.2 q.2)
  simpa only [one_mul] using le_max_left |p.1-q.1| (dist p.2 q.2)

def wholeCylinderMeanProjectionCLM (α : ℝ≥0) :
    Source GlobalAngularCylinder α →L[ℝ] Source GlobalAngularCylinder α :=
  (nonexpandingSourcePullbackCLM α wholeCylinderRadialProjection wholeCylinderRadialProjection_lipschitz).comp
    (wholeCylinderMeanSourceCLM α)

@[simp] theorem wholeCylinderMeanProjectionCLM_values {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (p : GlobalAngularCylinder) :
    values (wholeCylinderMeanProjectionCLM α q) p=globalSourceMomentBounded q false 0 p.1 := rfl

theorem norm_wholeCylinderMeanProjectionCLM_apply_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    ‖wholeCylinderMeanProjectionCLM α q‖ ≤ ‖q‖ :=
  (norm_nonexpandingSourcePullback_le wholeCylinderRadialProjection wholeCylinderRadialProjection_lipschitz
    (wholeCylinderMeanSource q)).trans (norm_wholeCylinderMeanSource_le q)


theorem wholeCylinderSource_sine_zero_moment {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (t : ℝ) :
    globalSourceMomentBounded q true 0 t=0 := by
  change angularMoment (2*Real.pi) (fun θ => values q (t,θ)) true 0=0
  simp [angularMoment,realAngularMode,circleSine]

theorem wholeCylinderMeanProjectionCLM_idempotent {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    wholeCylinderMeanProjectionCLM α (wholeCylinderMeanProjectionCLM α q)=wholeCylinderMeanProjectionCLM α q := by
  apply source_ext
  intro p
  rw [wholeCylinderMeanProjectionCLM_values,wholeCylinderMeanProjectionCLM_values]
  change angularMoment (2*Real.pi) (fun θ => values (wholeCylinderMeanProjectionCLM α q) (p.1,θ)) false 0 = _
  simp only [wholeCylinderMeanProjectionCLM_values]
  simp [angularMoment,realAngularMode,circleCosine]

def wholeCylinderMeanZeroPartCLM (α : ℝ≥0) :
    Source GlobalAngularCylinder α →L[ℝ] Source GlobalAngularCylinder α :=
  ContinuousLinearMap.id ℝ _-wholeCylinderMeanProjectionCLM α

theorem norm_wholeCylinderMeanZeroPartCLM_apply_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    ‖wholeCylinderMeanZeroPartCLM α q‖ ≤ 2*‖q‖ := by
  change ‖q-wholeCylinderMeanProjectionCLM α q‖ ≤ 2*‖q‖
  exact (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_wholeCylinderMeanProjectionCLM_apply_le q)).trans_eq (by ring))

theorem wholeCylinderMeanZeroPartCLM_zero_moments {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (sine : Bool) (t : ℝ) :
    globalSourceMomentBounded (wholeCylinderMeanZeroPartCLM α q) sine 0 t=0 := by
  cases sine
  · have he := congrArg (fun r : Source GlobalAngularCylinder α => values r (t,(0 : AddCircle (2*Real.pi))))
      (wholeCylinderMeanProjectionCLM_idempotent q)
    simp only [wholeCylinderMeanProjectionCLM_values] at he
    change values (wholeCylinderMeanSourceCLM α (q-wholeCylinderMeanProjectionCLM α q)) t=0
    rw [map_sub]
    change globalSourceMomentBounded q false 0 t-globalSourceMomentBounded (wholeCylinderMeanProjectionCLM α q) false 0 t=0
    exact sub_eq_zero.mpr he.symm
  · exact wholeCylinderSource_sine_zero_moment _ t

end Steklov.Realization.Analytic
