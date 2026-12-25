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
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.SourceHolderNorm

@[expose] public section

/-! All-scale annular bounds imply one global Holder source, without a
constant growing with the number of annuli. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Set

theorem radial_local_global_holder_bound {S : Set ℂ} {R L M K : ℝ}
    (hR : 0<R) (hRL : R≤L) (hM : 0≤M) (hK : 0≤K)
    {α : ℝ≥0} (F : ℂ → ℝ)
    (hv : ∀ x∈S, R≤‖x‖ → ‖x‖≤2*L → |F x|≤M)
    (hl : ∀ s, R≤s → s≤L → ∀ x∈S, s≤‖x‖ → ‖x‖≤2*s →
      ∀ y∈S, s≤‖y‖ → ‖y‖≤2*s → |F x-F y|≤K*dist x y^(α : ℝ))
    {x y : ℂ} (hx : x∈S) (hx0 : R≤‖x‖) (hx1 : ‖x‖≤2*L)
    (hy : y∈S) (hy0 : R≤‖y‖) (hy1 : ‖y‖≤2*L) :
    |F x-F y|≤max K (2*M/R^(α : ℝ))*dist x y^(α : ℝ) := by
  have ordered : ∀ u∈S, R≤‖u‖ → ‖u‖≤2*L → ∀ v∈S, R≤‖v‖ → ‖v‖≤2*L →
      ‖u‖≤‖v‖ → |F u-F v|≤max K (2*M/R^(α : ℝ))*dist u v^(α : ℝ) := by
    intro u hu hu0 hu1 v hvS hv0 hv1 huv
    by_cases hnear : ‖v‖≤2*‖u‖
    · let s := max R (‖v‖/2)
      have hs0 : R≤s := le_max_left _ _
      have hs1 : s≤L := max_le hRL (by linarith)
      have hsu : s≤‖u‖ := max_le hu0 (by linarith)
      have hsv : s≤‖v‖ := hsu.trans huv
      have hv2 : ‖v‖≤2*s := by have h := le_max_right R (‖v‖/2); dsimp [s]; linarith
      exact (hl s hs0 hs1 u hu hsu (huv.trans hv2) v hvS hsv hv2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · have hd : R≤dist u v := by
        have hn := norm_sub_norm_le v u
        rw [dist_eq_norm, norm_sub_rev] at ⊢
        linarith
      have hp : 0<R^(α : ℝ) := Real.rpow_pos_of_pos hR _
      have hdp := Real.rpow_le_rpow hR.le hd α.property
      have hb : |F u-F v|≤2*M := (abs_sub _ _).trans (by linarith [hv u hu hu0 hu1,hv v hvS hv0 hv1])
      calc
        _ ≤ 2*M := hb
        _ = (2*M/R^(α : ℝ))*R^(α : ℝ) := by field_simp
        _ ≤ (2*M/R^(α : ℝ))*dist u v^(α : ℝ) :=
          mul_le_mul_of_nonneg_left hdp (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  by_cases hxy : ‖x‖≤‖y‖
  · exact ordered x hx hx0 hx1 y hy hy0 hy1 hxy
  · simpa only [abs_sub_comm,dist_comm] using ordered y hy hy0 hy1 x hx hx0 hx1 (le_of_not_ge hxy)

theorem exists_radial_local_global_source {S : Set ℂ} {R L M K : ℝ}
    (hR : 0<R) (hRL : R≤L) (hM : 0≤M) (hK : 0≤K)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (F : ℂ → ℝ)
    (hv : ∀ x∈S, R≤‖x‖ → ‖x‖≤2*L → |F x|≤M)
    (hl : ∀ s, R≤s → s≤L → ∀ x∈S, s≤‖x‖ → ‖x‖≤2*s →
      ∀ y∈S, s≤‖y‖ → ‖y‖≤2*s → |F x-F y|≤K*dist x y^(α : ℝ)) :
    ∃ q : Source {x : ℂ // x∈S ∧ R≤‖x‖ ∧ ‖x‖≤2*L} α,
      (∀ x, values q x=F x.val) ∧ ‖q‖≤max M (max K (2*M/R^(α : ℝ))) := by
  let C := max K (2*M/R^(α : ℝ))
  have hC : 0≤C := hK.trans (le_max_left _ _)
  let D := {x : ℂ // x∈S ∧ R≤‖x‖ ∧ ‖x‖≤2*L}
  let f : D → ℝ := fun x => F x.val
  have hb : ∀ x y : D, |f x-f y|≤C*dist x y^(α : ℝ) := by
    intro x y
    exact radial_local_global_holder_bound hR hRL hM hK F hv hl
      x.property.1 x.property.2.1 x.property.2.2 y.property.1 y.property.2.1 y.property.2.2
  have hh : HolderWith ⟨C,hC⟩ α f := holderWith_of_real_bound f hb
  let fb : D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f
    (hh.continuous (by exact_mod_cast hα)) M
    (fun x => by simpa only [Real.norm_eq_abs] using hv x.val x.property.1 x.property.2.1 x.property.2.2)
  refine ⟨ofBounded fb C hb,fun _ => rfl,?_⟩
  exact (norm_ofBounded_le fb hC hb).trans
    (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)

end Steklov.Realization.Analytic
