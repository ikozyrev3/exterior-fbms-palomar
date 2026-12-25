module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.PlanarFluxReflection

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.BoundaryFluxPlanarTransport
end SteklovLean.BoundaryFluxPlanarTransport
namespace SteklovLean.PlanarFluxOneSided
end SteklovLean.PlanarFluxOneSided

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite.BoundaryIntrinsicFlux
open PlanarFluxReflection PlanarFluxOneSided


/-- A transverse coordinate vanishing along the edge detects both sides
of the edge, even on the extended part of the chart. -/
theorem preserves_side {p : Plane} (hp : p.1 = 0) {w : Plane → ℝ}
    (sm : ContDiffAt ℝ 2 w p) (dw : 0 < fderiv ℝ w p (1,0))
    (zero : ∀ᶠ z in 𝓝 p, z.1 = 0 → w z = 0) :
    ∀ᶠ z in 𝓝 p, (0 ≤ w z ↔ 0 ≤ z.1) := by
  have dc : ContinuousAt (fun z => fderiv ℝ w z (1,0)) p :=
    ((sm.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const)
  have good : ∀ᶠ z in 𝓝 p, (z.1 = 0 → w z = 0) ∧ DifferentiableAt ℝ w z ∧
      0 < fderiv ℝ w z (1,0) :=
    zero.and ((sm.eventually (by norm_num)).mono
      (fun _ h => h.differentiableAt (by norm_num)) |>.and (dc.eventually (lt_mem_nhds dw)))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp good
  filter_upwards [ball_mem_nhds p hr] with z hz
  have pair (t : ℝ) (ht : t ∈ ball (0:ℝ) r) : (t,z.2) ∈ ball p r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz ⊢
    exact ⟨by rw [hp]; exact ht,hz.2⟩
  have line (t : ℝ) (ht : t ∈ ball (0:ℝ) r) :
      HasDerivAt (fun a => w (a,z.2)) (fderiv ℝ w (t,z.2) (1,0)) t :=
    (sub (pair t ht)).2.1.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z.2))
  have mono : StrictMonoOn (fun a => w (a,z.2)) (ball (0:ℝ) r) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _) (fun t ht =>
      (line t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(line t (interior_subset ht)).deriv]
    exact (sub (pair t (interior_subset ht))).2.2
  have h0 := mem_ball_self (x := (0:ℝ)) hr
  have h1 : z.1 ∈ ball (0:ℝ) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,hp] at hz
    exact hz.1
  have eq := mono.le_iff_le h0 h1
  simpa only [(sub (pair 0 h0)).1 rfl] using eq


open Manifold Bundle
open scoped Manifold
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => (𝓡∂ 2)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
open Module PlanarFluxReflection PlanarFluxOneSided BoundaryFluxPlanarTransport
variable [RiemannianBundle (fun p : M => TangentSpace J p)]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace J p)]
  (c : M) (u : M → ℝ)
variable [IsContMDiffRiemannianBundle J 1 E (fun p : M => TangentSpace J p)]
  [IsContMDiffRiemannianBundle J ∞ E (fun p : M => TangentSpace J p)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]


end SteklovLean.Realization.Finite.BoundaryIntrinsicFlux


