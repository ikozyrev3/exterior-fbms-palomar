module

public import SteklovLean.Realization.Analytic.NeckHomogeneousClassicalReconstruction
public import SteklovLean.Realization.Analytic.NeckHomogeneousPairDifferentiation
public import SteklovLean.Realization.Analytic.NeckNonconstantNormalTrace

@[expose] public section

/-! # The actual combined height solves the first-source Jacobi equation
Locality removes the constant continuation before applying actual derivative
additivity. No PDE conclusion is an input field.
-/
open scoped NNReal Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

theorem cylinderJacobi_congr_on_strip {a b t θ : ℝ} (ht : t ∈ Set.Ioo a b)
    {F G : ℝ × ℝ → ℝ} (h : ∀ x ∈ Set.Ioo a b, ∀ y : ℝ, F (x, y) = G (x, y)) :
    cylinderJacobi F (t, θ) = cylinderJacobi G (t, θ) := by
  have hr : (fun x => F (x, θ)) =ᶠ[𝓝 t] (fun x => G (x, θ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact h x hx θ
  have ha : (fun y => F (t, y)) = (fun y => G (t, y)) := funext fun y => h t ht y
  have ha2 := congrArg (fun q : ℝ → ℝ => deriv (deriv q) θ) ha
  unfold cylinderJacobi
  change deriv (deriv (fun x => F (x, θ))) t + deriv (deriv (fun y => F (t, y))) θ + 2 * neckPotential t * F (t, θ) = _
  rw [hr.deriv.deriv_eq, ha2, h t ht θ]

theorem classical_add_higher_jacobi {S t : ℝ} (hS : 0 < S) (ht : t ∈ Set.Ioo (-S) S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (A : ClassicalCylinderField) (f g : CircleC2Jet α) (θ : ℝ) :
    cylinderJacobi (fun p : ℝ × ℝ => A.value (p.1, (p.2 : AddCircle (2 * Real.pi))) +
      continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) p.1 (p.2 : AddCircle (2 * Real.pi))) (t, θ) =
      classicalCylinderJacobiSlice A t (θ : AddCircle (2 * Real.pi)) := by
  obtain ⟨δ, hδ, htδ⟩ := exists_strict_neck_margin ht
  have htcc : t ∈ Set.Icc (-S + δ) (S - δ) := ⟨htδ.1.le, htδ.2.le⟩
  have he := cylinderJacobi_add_of_pure_derivatives
    (fun p : ℝ × ℝ => A.value (p.1, (p.2 : AddCircle (2 * Real.pi))))
    (fun p : ℝ × ℝ => continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) p.1 (p.2 : AddCircle (2 * Real.pi))) t θ
  have hsum : cylinderJacobi (fun p : ℝ × ℝ => A.value (p.1, (p.2 : AddCircle (2 * Real.pi))) +
      continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) p.1 (p.2 : AddCircle (2 * Real.pi))) (t, θ) =
      cylinderJacobi (fun p : ℝ × ℝ => A.value (p.1, (p.2 : AddCircle (2 * Real.pi)))) (t, θ) +
      cylinderJacobi (fun p : ℝ × ℝ => continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) p.1 (p.2 : AddCircle (2 * Real.pi))) (t, θ) := by
    apply he
    · exact Filter.Eventually.of_forall fun x => (A.radial_deriv (θ : AddCircle (2 * Real.pi)) x).differentiableAt
    · filter_upwards [Ioo_mem_nhds htδ.1 htδ.2] with x hx
      exact (hasDerivAt_radial_homogeneousHigherSumAll hS hδ hx hα f g _).differentiableAt
    · have hr : deriv (fun x : ℝ => A.value (x, (θ : AddCircle (2 * Real.pi)))) =
          fun x => A.radial (x, (θ : AddCircle (2 * Real.pi))) := funext fun x => (A.radial_deriv _ x).deriv
      rw [hr]
      exact (A.radial2_deriv _ t).differentiableAt
    · exact (hasDerivAt_radial_deriv_homogeneousHigherSumAll hS hδ htδ hα f g (θ : AddCircle (2 * Real.pi))).differentiableAt
    · exact Filter.Eventually.of_forall fun x => (A.angular_deriv t x).differentiableAt
    · exact Filter.Eventually.of_forall fun x => (hasDerivAt_angular_homogeneousHigherSumAll hS hδ htcc hα f g x).differentiableAt
    · have ha : deriv (fun x : ℝ => A.value (t, (x : AddCircle (2 * Real.pi)))) =
          fun x : ℝ => A.angular (t, (x : AddCircle (2 * Real.pi))) := funext fun x => (A.angular_deriv t x).deriv
      rw [ha]
      exact (A.angular2_deriv t θ).differentiableAt
    · exact (hasDerivAt_angular_deriv_homogeneousHigherSumAll hS hδ htcc hα f g θ).differentiableAt
  rw [hsum, homogeneousHigherSumAll_jacobi hS ht hα f g θ, add_zero]
  exact (classicalCylinderJacobiSlice_lift A t θ).symm

theorem nonconstantDirichletHeight_jacobi (χ : ForceProfileCutoff) {S t : ℝ} (hS : 0 < S)
    (ht : t ∈ Set.Ioo (-S) S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (θ : ℝ) :
    cylinderJacobi (fun p : ℝ × ℝ => continuedCylinderMap hS.le (nonconstantDirichletHeight χ S f g)
      p.1 (p.2 : AddCircle (2 * Real.pi))) (t, θ) =
      fullCoreSource χ t * realCirclePair (2 * Real.pi) 1
        (firstEndCoefficient χ S (circleC2RealCoefficient f false 1) (circleC2RealCoefficient g false 1))
        (firstEndCoefficient χ S (circleC2RealCoefficient f true 1) (circleC2RealCoefficient g true 1))
        (θ : AddCircle (2 * Real.pi)) := by
  calc
    _ = cylinderJacobi (fun p : ℝ × ℝ => (firstDirichletClassicalField χ S f g).value (p.1, (p.2 : AddCircle (2 * Real.pi))) +
        continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) p.1 (p.2 : AddCircle (2 * Real.pi))) (t, θ) := by
      apply cylinderJacobi_congr_on_strip ht
      intro x hx y
      simp only [continuedCylinderMap, nonconstantDirichletHeight, ContinuousMap.add_apply,
        restrictRealCylinder, ContinuousMap.coe_mk, Set.projIcc_of_mem _ ⟨hx.1.le, hx.2.le⟩]

    _ = classicalCylinderJacobiSlice (firstDirichletClassicalField χ S f g) t
        (θ : AddCircle (2 * Real.pi)) := classical_add_higher_jacobi hS ht hα _ f g θ
    _ = _ := firstAngularClassicalPair_jacobi χ S _ _ _ _ t _

end Steklov.Realization.Analytic.Neck
