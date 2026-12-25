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
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed

@[expose] public section

/-! An explicit overlap point for adjacent annuli in a convex physical
coordinate domain containing the centre. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

theorem exists_radial_annular_bridge {S : Set ℂ} (hS : Convex ℝ S) (h0 : (0 : ℂ)∈S)
    {r : ℝ} (hr : 0<r) {x y : ℂ} (hxS : x∈S) (hyS : y∈S)
    (hx : ‖x‖≤r) (hy : r≤‖y‖) :
    ∃ z : ℂ, z∈S ∧ ‖z‖=r ∧ dist x z≤2*dist x y ∧ dist z y≤dist x y := by
  have hy0 : 0<‖y‖ := hr.trans_le hy
  let c := r/‖y‖
  have hc0 : 0≤c := div_nonneg hr.le hy0.le
  have hc1 : c≤1 := (div_le_one hy0).mpr hy
  let z : ℂ := c • y
  have hzS : z∈S := by
    have h := hS h0 hyS (sub_nonneg.mpr hc1) hc0 (show (1-c)+c=1 by ring)
    simpa only [smul_zero,zero_add] using h
  have hznorm : ‖z‖=r := by
    rw [show z=c • y from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc0]
    exact div_mul_cancel₀ r hy0.ne'
  have hzy : dist z y=‖y‖-r := by
    have he : z-y=(c-1) • y := by simp only [z,sub_smul,one_smul]
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hc1)]
    dsimp [c]
    field_simp [hy0.ne']
    <;> ring
  have hdist : dist z y≤dist x y := by
    rw [hzy]
    have hnorm := (le_abs_self (‖y‖-‖x‖)).trans (abs_norm_sub_norm_le y x)
    rw [← dist_eq_norm y x] at hnorm
    rw [dist_comm y x] at hnorm
    linarith
  refine ⟨z,hzS,hznorm,?_,hdist⟩
  have h := dist_triangle x y z
  rw [dist_comm y z] at h
  linarith

end Steklov.Realization.Analytic
