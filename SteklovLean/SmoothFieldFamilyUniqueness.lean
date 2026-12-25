module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Partial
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

@[expose] public section

/-! Uniform local identification of solution families, rather than a
separate time germ for each initial point. This permits regularity transfer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldFamilyUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two continuous local solution families with the same nearby initial
data agree on one product neighborhood of the initial point and time. -/
theorem eventuallyEq_families {P : Type*} [PseudoMetricSpace P]
    {f : E → E} {x₀ : P} {z₀ : E} {α β : P × ℝ → E}
    (hf : ContDiffAt ℝ 1 f z₀)
    (hα : ContinuousAt α (x₀, (0 : ℝ))) (hβ : ContinuousAt β (x₀, (0 : ℝ)))
    (hα0 : α (x₀, 0) = z₀) (hβ0 : β (x₀, 0) = z₀)
    (hinit : ∀ᶠ x in 𝓝 x₀, α (x, 0) = β (x, 0))
    (hdα : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)),
      HasDerivAt (fun t => α (p.1, t)) (f (α p)) p.2)
    (hdβ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)),
      HasDerivAt (fun t => β (p.1, t)) (f (β p)) p.2) :
    α =ᶠ[𝓝 (x₀, (0 : ℝ))] β := by
  obtain ⟨K, S, hS, hLip⟩ := hf.exists_lipschitzOnWith
  have hmemα : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), α p ∈ S := by
    apply hα.preimage_mem_nhds
    rwa [hα0]
  have hmemβ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), β p ∈ S := by
    apply hβ.preimage_mem_nhds
    rwa [hβ0]
  have hi : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), α (p.1, 0) = β (p.1, 0) :=
    (continuous_fst.continuousAt (x := (x₀, (0 : ℝ)))).tendsto.eventually hinit
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hdα.and (hdβ.and (hmemα.and (hmemβ.and hi))))
  have hprod : ∀ x ∈ ball x₀ r, ∀ t ∈ ball (0 : ℝ) r,
      HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t ∧
      HasDerivAt (fun s => β (x, s)) (f (β (x, t))) t ∧
      α (x, t) ∈ S ∧ β (x, t) ∈ S ∧ α (x, 0) = β (x, 0) := by
    intro x hx t ht
    apply hball (a := (x, t))
    rw [← ball_prod_same]
    exact ⟨hx, ht⟩
  filter_upwards [ball_mem_nhds (x₀, (0 : ℝ)) hr] with p hp
  have hp' : p.1 ∈ ball x₀ r ∧ p.2 ∈ ball (0 : ℝ) r := by
    simpa only [← ball_prod_same, mem_prod] using hp
  have ht : ∀ t ∈ Ioo (-r) r, t ∈ ball (0 : ℝ) r := by
    intro t ht
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using ht
  have heq := ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hLip) (show (0 : ℝ) ∈ Ioo (-r) r by constructor <;> linarith)
    (fun t h => ⟨(hprod p.1 hp'.1 t (ht t h)).1, (hprod p.1 hp'.1 t (ht t h)).2.2.1⟩)
    (fun t h => ⟨(hprod p.1 hp'.1 t (ht t h)).2.1, (hprod p.1 hp'.1 t (ht t h)).2.2.2.1⟩)
    (hprod p.1 hp'.1 0 (mem_ball_self hr)).2.2.2.2
  apply heq
  simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hp'.2


end SteklovLean.SmoothFieldFamilyUniqueness


