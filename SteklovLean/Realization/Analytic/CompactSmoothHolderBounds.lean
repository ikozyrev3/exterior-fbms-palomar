module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed

@[expose] public section

/-! A compactly supported C1 field has global bounded and Holder control,
with one constant valid for every exponent in [0,1]. -/
noncomputable section
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Analytic
open Set

theorem compact_continuous_norm_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (ℝ×ℝ)→G} (hc : Continuous F) (hs : HasCompactSupport F) :
    ∃ B : ℝ, 0≤B ∧ ∀ p, ‖F p‖≤B := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro p
  by_cases hp : p∈tsupport F
  · exact (hB p hp).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hp,norm_zero]
    exact le_max_left _ _

theorem compact_c1_global_holder_bounds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (ℝ×ℝ)→G} (hc : ContDiff ℝ 1 F) (hs : HasCompactSupport F) :
    ∃ B : ℝ, 0≤B ∧ (∀ p, ‖F p‖≤B) ∧
      ∀ (α : ℝ≥0), (α : ℝ)≤1 → ∀ p q,
        ‖F p-F q‖≤2*B*dist p q^(α : ℝ) := by
  obtain ⟨B0,hB0,h0⟩ := compact_continuous_norm_bound hc.continuous hs
  obtain ⟨B1,hB1,h1⟩ := compact_continuous_norm_bound
    (hc.continuous_fderiv (by norm_num)) (hs.fderiv (𝕜 := ℝ))
  let B := max B0 B1
  have hB : 0≤B := hB0.trans (le_max_left _ _)
  have hB0' : B0≤B := le_max_left _ _
  have hB1' : B1≤B := le_max_right _ _
  have hb (p : ℝ×ℝ) : ‖F p‖≤B := (h0 p).trans hB0'
  have hl (p q : ℝ×ℝ) : ‖F p-F q‖≤B*dist p q := by
    exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hc.differentiable (by norm_num) x)
      (fun x _ => (h1 x).trans hB1') (mem_univ q) (mem_univ p))
  refine ⟨B,hB,hb,?_⟩
  intro α hα1 p q
  by_cases hd : dist p q≤1
  · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
    have h := (hl p q).trans (mul_le_mul_of_nonneg_left hp hB)
    exact h.trans (by nlinarith [Real.rpow_nonneg (dist_nonneg : 0≤dist p q) (α : ℝ)])
  · have hd1 : 1≤dist p q := le_of_not_ge hd
    have hp := Real.one_le_rpow hd1 α.coe_nonneg
    have hn := (norm_sub_le (F p) (F q)).trans (add_le_add (hb p) (hb q))
    nlinarith

end Steklov.Realization.Analytic
