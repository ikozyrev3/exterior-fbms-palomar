module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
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
public import Mathlib.Analysis.ODE.ExistUnique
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

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ClosableManifold
end SteklovLean.ClosableManifold

@[expose] public section

/-! A single local flow on a common initial-data/time neighborhood, with
joint continuity and a uniform Lipschitz bound in initial data. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldLocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Unlike separately chosen integral curves, this gives one jointly
continuous family on a common neighborhood, remaining in the prescribed
open domain. The initial-data Lipschitz constant is uniform in time. -/
theorem exists_continuous_local_flow {f : E → E} {x₀ : E} {U : Set E}
    (hf : ContDiffAt ℝ 1 f x₀) (hU : IsOpen U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (α : E × ℝ → E) (L : ℝ≥0), 0 < δ ∧
      ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, α (x, 0) = x) ∧
      (∀ t ∈ ball (0 : ℝ) δ, LipschitzOnWith L (fun x => α (x, t)) (ball x₀ δ)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t := by
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨β, hβ, C, hLip⟩ :=
    (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  let α : E × ℝ → E := uncurry β
  have hc : ContinuousOn α (closedBall x₀ r ×ˢ Icc (0-ε) (0+ε)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ C _ hLip
    exact fun x hx => HasDerivWithinAt.continuousOn (hβ x hx).2
  have hr' : (0 : ℝ) < r := hr
  have ht0 : (0 : ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith, by linarith⟩
  have hnh : closedBall x₀ (r : ℝ) ×ˢ Icc (0-ε) (0+ε) ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds x₀ hr') (Icc_mem_nhds ht0.1 ht0.2)
  have hc0 : ContinuousAt α (x₀, (0 : ℝ)) := hc.continuousAt hnh
  have hinit : α (x₀, 0) = x₀ := (hβ x₀ (mem_closedBall_self hr'.le)).1
  have hpre : α ⁻¹' U ∈ 𝓝 (x₀, (0 : ℝ)) := by
    apply hc0.preimage_mem_nhds
    rw [hinit]
    exact hU.mem_nhds hx
  have hopen : ball x₀ (r : ℝ) ×ˢ Ioo (0-ε) (0+ε) ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds x₀ hr') (Ioo_mem_nhds ht0.1 ht0.2)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hopen hpre)
  have hsub : ball x₀ δ ×ˢ ball (0 : ℝ) δ ⊆
      (ball x₀ (r : ℝ) ×ˢ Ioo (0-ε) (0+ε)) ∩ α ⁻¹' U := by
    rw [ball_prod_same]
    exact hδsub
  have hb : ball x₀ δ ⊆ closedBall x₀ (r : ℝ) := by
    intro x hx
    exact ball_subset_closedBall (hsub (a := (x, 0)) ⟨hx, mem_ball_self hδ⟩).1.1
  refine ⟨δ, α, C, hδ, hc.mono ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨ball_subset_closedBall (hsub hp).1.1, Ioo_subset_Icc_self (hsub hp).1.2⟩
  · exact fun x hx => (hβ x (hb hx)).1
  · intro t ht
    exact (hLip t (Ioo_subset_Icc_self (hsub (a := (x₀, t)) ⟨mem_ball_self hδ, ht⟩).1.2)).mono hb
  · intro x hx t ht
    have hs := hsub (a := (x, t)) ⟨hx, ht⟩
    exact ⟨hs.2, ((hβ x (hb hx)).2 t (Ioo_subset_Icc_self hs.1.2)).hasDerivAt
      (Icc_mem_nhds hs.1.2.1 hs.1.2.2)⟩
end SteklovLean.SmoothFieldLocalFlow

namespace SteklovLean.RiemannianSmoothChristoffel
open Bundle Manifold Module ClosableManifold
open scoped Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

end SteklovLean.RiemannianSmoothChristoffel


