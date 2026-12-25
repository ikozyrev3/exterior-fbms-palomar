module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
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
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.HalfExteriorRetraction
public import SteklovLean.Realization.Analytic.Holder.LipschitzSourcePullback

@[expose] public section

/-! A genuine bounded LINEAR extension on the closed half-plane exterior.
Sup norm is nonincreasing; the full scaled Holder norm costs at most four
for exponents <=1, uniformly in the hole radius and the norm scale. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def halfExteriorSourceExtensionCLM {R : ℝ} (hR : 0<R) (α : ℝ≥0) :
    Source (halfClosedExterior R) α →L[ℝ] Source ℂ α :=
  lipschitzSourcePullbackCLM α 4 (halfExteriorRetractionMap hR) (halfExteriorRetractionMap_lipschitz hR)

theorem halfExteriorSourceExtension_values {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (q : Source (halfClosedExterior R) α) (z : ℂ) :
    values (halfExteriorSourceExtensionCLM hR α q) z=values q (halfExteriorRetractionMap hR z) := rfl

theorem halfExteriorSourceExtension_on_exterior {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (q : Source (halfClosedExterior R) α) (z : halfClosedExterior R) :
    values (halfExteriorSourceExtensionCLM hR α q) z.val=values q z := by
  rw [halfExteriorSourceExtension_values,halfExteriorRetractionMap_on_exterior]

theorem norm_values_halfExteriorSourceExtension_le {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (q : Source (halfClosedExterior R) α) :
    ‖values (halfExteriorSourceExtensionCLM hR α q)‖≤‖values q‖ :=
  norm_values_lipschitzSourcePullback_le (halfExteriorRetractionMap hR) (halfExteriorRetractionMap_lipschitz hR) q


theorem scaledNorm_halfExteriorSourceExtension_le_four {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (q : Source (halfClosedExterior R) α) {s : ℝ} (hs : 0≤s) :
    sourceScaledHolderNorm s (halfExteriorSourceExtensionCLM hR α q)≤4*sourceScaledHolderNorm s q := by
  have hv := norm_values_halfExteriorSourceExtension_le hR q
  have hq := norm_quotient_lipschitzSourcePullback_le
    (halfExteriorRetractionMap hR) (halfExteriorRetractionMap_lipschitz hR) q
  have hpow : (4 : ℝ)^(α : ℝ)≤4 := Real.rpow_le_self_of_one_le (by norm_num) hα1
  have hq4 : ‖quotient (halfExteriorSourceExtensionCLM hR α q)‖≤4*‖quotient q‖ :=
    hq.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  rw [sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq]
  calc
    _ ≤ ‖values q‖+s^(α : ℝ)*(4*‖quotient q‖) :=
      add_le_add hv (mul_le_mul_of_nonneg_left hq4 (Real.rpow_nonneg hs _))
    _ ≤ 4*‖values q‖+s^(α : ℝ)*(4*‖quotient q‖) :=
      add_le_add (by nlinarith only [norm_nonneg (values q)]) le_rfl
    _ = _ := by ring

theorem halfExteriorSourceExtension_zero_far {R r : ℝ} (hR : 0<R) (hRr : R≤r) {α : ℝ≥0}
    (q : Source (halfClosedExterior R) α)
    (hq : ∀ z : halfClosedExterior R, r≤‖z.val‖ → values q z=0) :
    ∀ z : ℂ, r≤‖z‖ → values (halfExteriorSourceExtensionCLM hR α q) z=0 := by
  intro z hz
  rw [halfExteriorSourceExtension_values]
  apply hq
  change r≤‖halfExteriorRetraction R z‖
  rw [halfExteriorRetraction_eq_fold hR (hRr.trans hz),halfExteriorFold_norm]
  exact hz

theorem halfExteriorSourceExtension_hasCompactSupport {R r : ℝ} (hR : 0<R) (hRr : R≤r) {α : ℝ≥0}
    (q : Source (halfClosedExterior R) α)
    (hq : ∀ z : halfClosedExterior R, r≤‖z.val‖ → values q z=0) :
    HasCompactSupport (fun z : ℂ => values (halfExteriorSourceExtensionCLM hR α q) z) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r)
  intro z hz
  apply halfExteriorSourceExtension_zero_far hR hRr q hq
  exact le_of_lt (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hz)

end Steklov.Realization.Analytic
