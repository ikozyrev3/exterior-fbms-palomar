module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual radial partial derivative of a two-variable scalar function. -/
def radialPartial (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ f x (1, 0)

theorem radialPartial_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialPartial f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem radialPartial_hasDerivAt {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    HasDerivAt (fun r => f (r, θ)) (radialPartial f (t, θ)) t := by
  have hline : HasDerivAt (fun r : ℝ => (r, θ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
  exact ((hf.differentiable (by simp) (t, θ)).hasFDerivAt.comp_hasDerivAt t hline)

/-- Differentiating a genuinely smooth angular integral: the derivative
bound is DERIVED on a compact parameter rectangle, not supplied by caller. -/
theorem smoothAngularIntegral_hasDerivAt {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a b t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ θ in Icc a b, f (t, θ))
      (∫ θ in Icc a b, radialPartial f (t₀, θ)) t₀ := by
  have hd := (radialPartial_contDiff hf).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hd.norm.continuousOn : ContinuousOn (fun x => ‖radialPartial f x‖) (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc a b))
  have hFint : Integrable (fun θ : ℝ => f (t₀, θ)) (volume.restrict (Icc a b)) :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have hDmeas : AEStronglyMeasurable (fun θ : ℝ => radialPartial f (t₀, θ)) (volume.restrict (Icc a b)) :=
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ θ : ℝ ∂volume.restrict (Icc a b), ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
      ‖radialPartial f (t, θ)‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    intro t ht
    exact hB (mem_image_of_mem _ ⟨ht, hθ⟩)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t θ => f (t, θ)) (F' := fun t θ => radialPartial f (t, θ))
    (bound := fun _ => B) (Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1))
    (Filter.Eventually.of_forall (fun t =>
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    hFint hDmeas hbound (integrable_const B)
    (Filter.Eventually.of_forall (fun θ t _ => radialPartial_hasDerivAt hf t θ))
  exact h.2

/-- Angular integration over a compact interval preserves FULL smoothness,
proved to every order by actual differentiation under the integral. -/
theorem smoothAngularIntegral_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ θ in Icc a b, f (t, θ)) := by
  have hnat : ∀ n : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
      ContDiff ℝ n (fun t : ℝ => ∫ θ in Icc a b, g (t, θ)) := by
    intro n
    induction n with
    | zero =>
      intro g hg
      apply contDiff_zero.mpr
      exact (show Differentiable ℝ (fun t : ℝ => ∫ θ in Icc a b, g (t, θ)) from
        fun t => (smoothAngularIntegral_hasDerivAt hg a b t).differentiableAt).continuous
    | succ n ih =>
      intro g hg
      have he : deriv (fun t : ℝ => ∫ θ in Icc a b, g (t, θ)) =
          fun t : ℝ => ∫ θ in Icc a b, radialPartial g (t, θ) := by
        funext t
        exact (smoothAngularIntegral_hasDerivAt hg a b t).deriv
      have hnext := ih (radialPartial g) (radialPartial_contDiff hg)
      have hd : Differentiable ℝ (fun t : ℝ => ∫ θ in Icc a b, g (t, θ)) :=
        fun t => (smoothAngularIntegral_hasDerivAt hg a b t).differentiableAt
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨hd, ?_, ?_⟩
      · intro hω
        simp at hω
      · rw [he]
        exact hnext
  exact contDiff_infty.mpr (fun n => hnat n f hf)

end SteklovLean.Realization.Finite


