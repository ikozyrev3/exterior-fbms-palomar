module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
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
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1200000

def forceMass (χ : ℝ → ℝ) : ℝ := ∫ x, χ x / Real.cosh x ^ 2

def forceSource (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ x / Real.cosh x / (Real.pi * forceMass χ)

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (primitive_deriv hf.continuous x).differentiableAt,?_⟩
  rw [show deriv (primitive f) = f from funext fun x => (primitive_deriv hf.continuous x).deriv]
  exact hf

theorem primitive_reflect (f : ℝ → ℝ) (x : ℝ) :
    primitive f (-x) = -primitive (fun t => f (-t)) x := by
  unfold primitive
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]

theorem force_mass_pos {χ : ℝ → ℝ} (hc : Continuous χ) (hn : ∀ x, 0 ≤ χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hx : ∃ x, χ x ≠ 0) : 0 < forceMass χ := by
  let f := fun x => χ x / Real.cosh x ^ 2
  have hf : Continuous f := hc.div (Real.continuous_cosh.pow 2)
    (fun x => pow_ne_zero _ (Real.cosh_pos x).ne')
  have hk : HasCompactSupport f := by
    apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport f)
      (s := Icc (-1:ℝ) 1)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have h : χ x ≠ 0 := fun h => hx (by simp [f,h])
    exact Ioo_subset_Icc_self (hs (subset_tsupport χ h))
  obtain ⟨x,hx⟩ := hx
  exact hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hk
    (fun y => div_nonneg (hn y) (sq_nonneg _))
    (show f x ≠ 0 from div_ne_zero hx (pow_ne_zero _ (Real.cosh_pos x).ne'))

def forceFlux (χ : ℝ → ℝ) :=
  primitive (fun x => forceSource χ x / Real.cosh x)

theorem force_flux_tail {χ : ℝ → ℝ} (hc : Continuous χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ)
    {s : ℝ} (hs' : 1 ≤ s) : forceFlux χ s = 1/(2*Real.pi) := by
  let f := fun x => χ x / Real.cosh x ^ 2
  have hf : Continuous f := hc.div (Real.continuous_cosh.pow 2)
    (fun x => pow_ne_zero _ (Real.cosh_pos x).ne')
  have hneg : (∫ x in -s..(0:ℝ), f x) = ∫ x in (0:ℝ)..s, f x := by
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := s) (f := f)
    simp only [neg_zero,show (fun t => f (-t)) = f by funext t; simp [f,he]] at h
    exact h.symm
  have ht : (∫ x in -s..s, f x) = forceMass χ := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have h : χ x ≠ 0 := fun h => hx (by simp [f,h])
    have hh := hs (subset_tsupport χ h)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-s) 0)
    (hf.intervalIntegrable 0 s),hneg] at ht
  have hfun : (fun x => forceSource χ x / Real.cosh x) =
      fun x => (Real.pi * forceMass χ)⁻¹ * f x := by
    funext x
    unfold f forceSource
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  unfold forceFlux primitive
  rw [hfun,intervalIntegral.integral_const_mul,
    show (∫ x in (0:ℝ)..s, f x) = forceMass χ / 2 by linarith]
  field_simp

end SteklovLean.Realization.Finite.BridgeScale


