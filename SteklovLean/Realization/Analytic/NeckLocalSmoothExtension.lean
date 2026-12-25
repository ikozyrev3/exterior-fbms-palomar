module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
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
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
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
public import Mathlib.Topology.Order.IsLocallyClosed

@[expose] public section

/-! Exact C² extensions near a covering-coordinate point. No estimates for
these auxiliary cutoffs enter the uniform neck bounds. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Steklov.Realization.Analytic.Neck

theorem exists_globalC2_eventuallyEq {f : (ℝ × ℝ) → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    ∃ g : (ℝ × ℝ) → ℝ, ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 p] f := by
  have h : ContDiffWithinAt ℝ 2 f Set.univ p := hf.contDiffWithinAt
  obtain ⟨U,hU,hd⟩ := (contDiffWithinAt_iff_contDiffOn_nhds (by norm_num)).mp h
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),nhdsWithin_univ] at hU
  obtain ⟨V,hVU,hV,hpV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨r,hr,hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hpV)
  let B : ContDiffBump p :=
    { rIn := r/2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  have hBV : tsupport B ⊆ V := by simpa only [B.tsupport_eq] using hrV
  refine ⟨fun q => B q*f q, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ V
    · exact B.contDiffAt.mul ((hd q (hVU hq)).contDiffAt (mem_of_superset (hV.mem_nhds hq) hVU))
    · have hn : (tsupport B)ᶜ ∈ 𝓝 q := (isClosed_closure : IsClosed (tsupport B)).isOpen_compl.mem_nhds (fun h => hq (hBV h))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hn] with z hz
      have hb : B z=0 := by
        by_contra hb
        exact hz (subset_closure hb)
      simp [hb]
  · filter_upwards [B.eventuallyEq_one] with q hq
    simp only [Pi.one_apply] at hq
    rw [hq,one_mul]

end Steklov.Realization.Analytic.Neck
