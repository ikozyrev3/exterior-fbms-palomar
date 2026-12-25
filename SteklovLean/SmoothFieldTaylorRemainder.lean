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

@[expose] public section

/-! Quadratic Taylor control for smooth ODE fields on a source-derived
neighborhood. This is the forcing estimate for the variational defect. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldTaylorRemainder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quadratic_remainder {f : E → E} {U : Set E} {K : ℝ≥0}
    (hconv : Convex ℝ U) (hd : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hLip : LipschitzOnWith K (fderiv ℝ f) U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ (K : ℝ) * ‖y - x‖ ^ 2 := by
  have hseg : segment ℝ x y ⊆ U := hconv.segment_subset hx hy
  have hball : segment ℝ x y ⊆ closedBall x ‖y - x‖ := by
    apply (convex_closedBall x ‖y - x‖).segment_subset
    · exact mem_closedBall_self (norm_nonneg _)
    · simp only [mem_closedBall, dist_eq_norm, le_refl]
  have hb : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (K : ℝ) * ‖y - x‖ := by
    intro z hz
    calc
      _ ≤ (K : ℝ) * ‖z - x‖ := hLip.norm_sub_le (hseg hz) hx
      _ ≤ (K : ℝ) * ‖y - x‖ := mul_le_mul_of_nonneg_left
        (by simpa only [mem_closedBall, dist_eq_norm] using hball hz) K.coe_nonneg
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hd z (hseg hz)) hb (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [pow_two, mul_assoc] using h

/-- Smoothness supplies the derivative Lipschitz bound; it is not a new
analytic assumption on the original geometric field. -/
theorem exists_local_quadratic_remainder {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (K : ℝ≥0), 0 < δ ∧ ball x₀ δ ⊆ U ∧
      LipschitzOnWith K (fderiv ℝ f) (ball x₀ δ) ∧
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ,
        ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ (K : ℝ) * ‖y - x‖ ^ 2 := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  obtain ⟨K, S, hS, hlip⟩ :=
    ((hd.contDiffAt (hU.mem_nhds hx)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hS)
  have hu : ball x₀ δ ⊆ U := fun x hx => (hsub hx).1
  have hl : LipschitzOnWith K (fderiv ℝ f) (ball x₀ δ) := hlip.mono (fun x hx => (hsub hx).2)
  refine ⟨δ, K, hδ, hu, hl, ?_⟩
  intro x hx y hy
  exact quadratic_remainder (convex_ball x₀ δ)
    (fun z hz => (hf.contDiffAt (hU.mem_nhds (hu hz))).differentiableAt (by simp)) hl hx hy


/-- Combining a spatial quadratic Taylor bound with a linear trajectory
separation estimate gives a quadratic forcing term for Gronwall. -/
theorem quadratic_forcing {f : E → E} {U : Set E} {D : ℝ≥0}
    (hconv : Convex ℝ U) (hd : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hLip : LipschitzOnWith D (fderiv ℝ f) U) {x y h : E} {L : ℝ}
    (hx : x ∈ U) (hy : y ∈ U) (hsep : ‖y - x‖ ≤ L * ‖h‖) :
    ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ ((D : ℝ) * L ^ 2) * ‖h‖ ^ 2 := by
  calc
    _ ≤ (D : ℝ) * ‖y - x‖ ^ 2 := quadratic_remainder hconv hd hLip hx hy
    _ ≤ (D : ℝ) * (L * ‖h‖) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hsep 2) D.coe_nonneg
    _ = _ := by ring


/-- Quadratic control of a proposed linearization implies the actual
Frechet derivative, with no differentiability assumption on the map. -/
theorem hasFDerivAt_of_quadratic_error {g : E → E} {x : E} {A : E →L[ℝ] E} {C : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖g y - g x - A (y - x)‖ ≤ C * ‖y - x‖ ^ 2) :
    HasFDerivAt g A x := by
  rw [hasFDerivAt_iff_isLittleO]
  have hb : (fun y => g y - g x - A (y - x)) =O[𝓝 x] (fun y => ‖y - x‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound C (by simpa using h)
  exact hb.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub x (show 1 < 2 by decide))

end SteklovLean.SmoothFieldTaylorRemainder


