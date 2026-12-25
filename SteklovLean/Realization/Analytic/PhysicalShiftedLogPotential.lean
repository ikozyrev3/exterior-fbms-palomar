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
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.PhysicalGlobalLogPotential

@[expose] public section

/-! Quantitative potentials at the three genuine neighboring angular lifts. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem norm_physical_neighbor_shift_le {L : ℝ} (hL : 0≤L) (x : ℂ)
    (hx : ‖x‖≤2) (n : ℤ) (hn : n∈Finset.Icc (-1 : ℤ) 1) :
    ‖x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖≤2+L := by
  have hn1 : |(n : ℝ)|≤1 := by
    have h := Finset.mem_Icc.mp hn
    exact_mod_cast (abs_le.mpr h : |n|≤(1 : ℤ))
  have h := norm_add_le x ((((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hL] at h
  nlinarith [mul_le_mul_of_nonneg_right hn1 hL]

theorem physical_neighbor_log_source_potential_bound {α : ℝ≥0} (q : Source ℂ α)
    (hint : Integrable (fun z : ℂ => |values q z|) volume)
    {S : Set ℂ} (hS : MeasurableSet S) {R C N M L : ℝ}
    (hR : 0<R) (hC : 0≤C) (hN : 0≤N) (hL : 0≤L)
    (hq : ∀ z, |values q z|≤(C/R)*N)
    (hzero : ∀ z∈S, 2≤‖z‖ → values q z=0)
    (hmass : (∫ z in S, |values q z| ∂volume)≤M)
    (x : ℂ) (hx : ‖x‖≤2) (n : ℤ) (hn : n∈Finset.Icc (-1 : ℤ) 1) :
    let y := x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I
    IntegrableOn (fun z => (1+|Real.log ‖y-z‖|)*|values q z|) S volume ∧
      (∫ z in S, (1+|Real.log ‖y-z‖|)*|values q z| ∂volume)≤
        Real.pi*C*R*(3+|Real.log R|)*N+(1+|Real.log R|+Real.log (4+L))*M := by
  let y := x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I
  obtain ⟨hi,hb⟩ := physical_log_source_potential_bound_global q hint hS hR hC hN hq hzero hmass y
  have hM : 0≤M := (integral_nonneg (fun z => abs_nonneg (values q z))).trans hmass
  have hy : ‖y‖+2≤4+L := by linarith [norm_physical_neighbor_shift_le hL x hx n hn]
  have hlog := Real.log_le_log (by linarith [norm_nonneg y] : 0<‖y‖+2) hy
  refine ⟨hi,hb.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hlog hM]

end Steklov.Realization.Analytic
