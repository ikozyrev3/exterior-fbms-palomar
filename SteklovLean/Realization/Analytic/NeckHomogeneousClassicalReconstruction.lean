module

public import SteklovLean.Realization.Analytic.NeckClassicalJacobiAdd
public import SteklovLean.Realization.Analytic.NeckHomogeneousBoundarySeries
public import SteklovLean.Realization.Analytic.NeckHomogeneousClassicalEquation

@[expose] public section

/-! # The full higher reconstruction satisfies the classical interior equation
The sine/cosine families are combined using actual derivative existence.
Boundary C²,α regularity and the normal trace still require separate proofs.
-/
open scoped NNReal Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem homogeneousHigherSumAll_jacobi {S t : ℝ} (hS : 0 < S)
    (ht : t ∈ Set.Ioo (-S) S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (θ : ℝ) :
    cylinderJacobi (fun p : ℝ × ℝ => continuedCylinderMap hS.le (homogeneousHigherSumAll S f g)
      p.1 (p.2 : AddCircle (2 * Real.pi))) (t, θ) = 0 := by
  obtain ⟨δ, hδ, htδ⟩ := exists_strict_neck_margin ht
  have htcc : t ∈ Set.Icc (-S + δ) (S - δ) := ⟨htδ.1.le, htδ.2.le⟩
  let F : ℝ × ℝ → ℝ := fun p => continuedCylinderMap hS.le (homogeneousHigherSum S f g false)
    p.1 (p.2 : AddCircle (2 * Real.pi))
  let G : ℝ × ℝ → ℝ := fun p => continuedCylinderMap hS.le (homogeneousHigherSum S f g true)
    p.1 (p.2 : AddCircle (2 * Real.pi))
  change cylinderJacobi (fun p => F p + G p) (t, θ) = 0
  have he : cylinderJacobi (fun p => F p + G p) (t, θ) =
      cylinderJacobi F (t, θ) + cylinderJacobi G (t, θ) := by
    apply cylinderJacobi_add_of_pure_derivatives
    · filter_upwards [Ioo_mem_nhds htδ.1 htδ.2] with x hx
      exact (hasDerivAt_continued_homogeneousHigherSum hS hδ hα f g false
        (θ : AddCircle (2 * Real.pi)) hx).differentiableAt
    · filter_upwards [Ioo_mem_nhds htδ.1 htδ.2] with x hx
      exact (hasDerivAt_continued_homogeneousHigherSum hS hδ hα f g true
        (θ : AddCircle (2 * Real.pi)) hx).differentiableAt
    · exact (hasDerivAt_deriv_continued_homogeneousHigherSum hS hδ hα f g false
        (θ : AddCircle (2 * Real.pi)) htδ).differentiableAt
    · exact (hasDerivAt_deriv_continued_homogeneousHigherSum hS hδ hα f g true
        (θ : AddCircle (2 * Real.pi)) htδ).differentiableAt
    · exact Filter.Eventually.of_forall fun x =>
        (hasDerivAt_angular_continued_homogeneousHigherSum hS hδ htcc hα f g false x).differentiableAt
    · exact Filter.Eventually.of_forall fun x =>
        (hasDerivAt_angular_continued_homogeneousHigherSum hS hδ htcc hα f g true x).differentiableAt
    · exact (hasDerivAt_deriv_angular_continued_homogeneousHigherSum hS hδ htcc hα f g false θ).differentiableAt
    · exact (hasDerivAt_deriv_angular_continued_homogeneousHigherSum hS hδ htcc hα f g true θ).differentiableAt
  rw [he, homogeneousHigherSum_jacobi hS ht hα f g false θ,
    homogeneousHigherSum_jacobi hS ht hα f g true θ, add_zero]


end Steklov.Realization.Analytic.Neck
