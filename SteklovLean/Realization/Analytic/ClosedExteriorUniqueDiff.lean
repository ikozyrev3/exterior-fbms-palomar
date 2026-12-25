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

/-! The actual closed Euclidean exterior of a positive circle is a set
of unique differentiability, proved by an exterior tangent closed ball. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

def closedPhysicalCircleExterior (R : ℝ) : Set (ℝ×ℝ) :=
  {z | R≤‖Complex.equivRealProdCLM.symm z‖}

theorem uniqueDiffOn_closedPhysicalCircleExterior {R : ℝ} (hR : 0<R) :
    UniqueDiffOn ℝ (closedPhysicalCircleExterior R) := by
  intro p hp
  let e := Complex.equivRealProdCLM.symm
  let c := (2 : ℝ) • e p
  let T : Set (ℝ×ℝ) := {q | ‖e q-c‖≤‖e p‖}
  let O : Set (ℝ×ℝ) := {q | ‖e q-c‖<‖e p‖}
  have hpos : 0<‖e p‖ := hR.trans_le hp
  have hconv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    have hx' : e x∈Metric.closedBall c ‖e p‖ := by
      change ‖e x-c‖≤‖e p‖ at hx
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have hy' : e y∈Metric.closedBall c ‖e p‖ := by
      change ‖e y-c‖≤‖e p‖ at hy
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    have h := (convex_closedBall c ‖e p‖) hx' hy' ha hb hab
    change ‖e (a • x+b • y)-c‖≤‖e p‖
    rw [map_add,map_smul,map_smul]
    simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  have hopen : IsOpen O := isOpen_lt ((e.continuous.sub continuous_const).norm) continuous_const
  have hcenter : (2 : ℝ) • p∈O := by
    change ‖e ((2 : ℝ) • p)-(2 : ℝ) • e p‖<‖e p‖
    rw [map_smul,sub_self,norm_zero]
    exact hpos
  have hOT : O⊆T := by
    intro q hq
    exact (show ‖e q-c‖<‖e p‖ from hq).le
  have hint : (interior T).Nonempty := by
    refine ⟨(2 : ℝ) • p,?_⟩
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds hcenter) hOT)
  have hpT : p∈T := by
    change ‖e p-(2 : ℝ) • e p‖≤‖e p‖
    rw [show e p-(2 : ℝ) • e p= -e p by module,norm_neg]
  have hTS : T⊆closedPhysicalCircleExterior R := by
    intro q hq
    have ht := norm_add_le (c-e q) (e q)
    rw [sub_add_cancel,norm_sub_rev] at ht
    have hc : ‖c‖=2*‖e p‖ := by
      dsimp only [c]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    rw [hc] at ht
    change ‖e q-c‖≤‖e p‖ at hq
    change R≤‖e q‖
    have hp' : R≤‖e p‖ := hp
    linarith
  exact (uniqueDiffWithinAt_convex hconv hint (subset_closure hpT)).mono hTS

end Steklov.Realization.Analytic
