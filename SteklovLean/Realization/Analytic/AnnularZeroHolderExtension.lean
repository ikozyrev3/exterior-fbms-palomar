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

/-! Normed-valued annular Holder control extends by its actual zero values
outside the outer circle, with no loss in the Holder constant. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic

theorem outer_circle_projection_distance (p q : ℂ) (hp1 : 1≤‖p‖) (hp2 : ‖p‖≤2) (hq : 2≤‖q‖) :
    ∃ w : ℂ, ‖w‖=2 ∧ dist p w≤dist p q := by
  have hpos : 0<‖p‖ := by linarith
  let c : ℝ := 2/‖p‖
  let w : ℂ := c • p
  have hc : 1≤c := (one_le_div hpos).mpr hp2
  have hn : ‖w‖=2 := by
    dsimp only [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by dsimp only [c]; positivity)]
    dsimp only [c]
    field_simp
  have hd : dist p w=2-‖p‖ := by
    rw [dist_eq_norm,show p-w=(1-c) • p by dsimp only [w]; module,
      norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    dsimp only [c]
    field_simp
    ring
  refine ⟨w,hn,?_⟩
  rw [hd]
  have ht := norm_sub_norm_le q p
  rw [← dist_eq_norm,dist_comm] at ht
  linarith

theorem annular_zero_holder_extension {G : Type*} [NormedAddCommGroup G]
    (F : ℂ→G) {α : ℝ≥0} {C : ℝ} (hC : 0≤C)
    (hzero : ∀ z, 2≤‖z‖ → F z=0)
    (hh : ∀ p q, 1≤‖p‖ → ‖p‖≤2 → 1≤‖q‖ → ‖q‖≤2 →
      ‖F p-F q‖≤C*dist p q^(α : ℝ)) :
    ∀ p q, 1≤‖p‖ → 1≤‖q‖ → ‖F p-F q‖≤C*dist p q^(α : ℝ) := by
  have cross (p q : ℂ) (hp1 : 1≤‖p‖) (hp2 : ‖p‖≤2) (hq : 2≤‖q‖) :
      ‖F p-F q‖≤C*dist p q^(α : ℝ) := by
    obtain ⟨w,hw,hd⟩ := outer_circle_projection_distance p q hp1 hp2 hq
    have hb := hh p w hp1 hp2 (by rw [hw]; norm_num) hw.le
    rw [hzero w hw.ge,sub_zero] at hb
    rw [hzero q hq,sub_zero]
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd α.coe_nonneg) hC)
  intro p q hp1 hq1
  by_cases hp2 : ‖p‖≤2
  · by_cases hq2 : ‖q‖≤2
    · exact hh p q hp1 hp2 hq1 hq2
    · exact cross p q hp1 hp2 (le_of_not_ge hq2)
  · by_cases hq2 : ‖q‖≤2
    · simpa only [norm_sub_rev,dist_comm] using cross q p hq1 hq2 (le_of_not_ge hp2)
    · rw [hzero p (le_of_not_ge hp2),hzero q (le_of_not_ge hq2),sub_self,norm_zero]
      positivity

end Steklov.Realization.Analytic
