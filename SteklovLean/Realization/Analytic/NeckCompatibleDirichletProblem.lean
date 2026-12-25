module

public import SteklovLean.Realization.Analytic.NeckCompatibleCanonicalUniqueness
public import SteklovLean.Realization.Analytic.NeckCompatibleWaistExistence

@[expose] public section

/-! The actual interior projected Dirichlet problem, with full waist gauges. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

/-- A predicate on an arbitrary genuine compatible jet, using ordinary
interior Jacobi derivatives, exact ends and all four real waist gauges. -/
def CompatibleProjectedDirichletProblem (χ : ForceProfileCutoff) {S : ℝ}
    {hS0 : 0 ≤ S} (hS : 0 < S) {α : ℝ≥0} (f g : CircleC2Jet α)
    (U : NeckC2HolderJet hS0 α) (a b : ℝ) : Prop :=
  (∀ t ∈ Ioo (-S) S, ∀ θ : ℝ,
    cylinderJacobi (fun p : ℝ × ℝ => neckRadialExtension hS0 U.val.1
      (p.2 : AddCircle (2 * Real.pi)) p.1) (t,θ) =
      fullCoreSource χ t * realCirclePair (2 * Real.pi) 1 a b (θ : AddCircle (2 * Real.pi))) ∧
  neckMomentContinuation hS0 U.val.1 false 0 0 = 0 ∧
  neckMomentContinuation hS0 U.val.2.1 false 0 0 = 0 ∧
  (∀ sine : Bool, neckMomentContinuation hS0 U.val.1 sine 1 0 = 0) ∧
  (∀ θ, values U.val.1 (cylinderEndpoint hS false,θ) = f.val.1 θ) ∧
  (∀ θ, values U.val.1 (cylinderEndpoint hS true,θ) = g.val.1 θ)

theorem compatibleProjectedDirichletProblem_coordinate {χ : ForceProfileCutoff} {S : ℝ}
    {hS0 : 0 ≤ S} {hS : 0 < S} {α : ℝ≥0} {f g : CircleC2Jet α}
    {U : NeckC2HolderJet hS0 α} {a b : ℝ}
    (h : CompatibleProjectedDirichletProblem χ hS f g U a b) :
    ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ θ,
      neckCompatibleJacobiSlice U t θ = fullCoreSource χ t.val * realCirclePair (2 * Real.pi) 1 a b θ := by
  intro t ht θ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [neckCompatibleJacobiSlice_lift U ht x]
  exact h.1 t.val ht x

set_option maxHeartbeats 800000 in
theorem nonconstantCompatibleCLM_solves_dirichlet_problem (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f g : CircleC2Jet α) (hf : circleMean (2 * Real.pi) f.val.1 = 0)
    (hg : circleMean (2 * Real.pi) g.val.1 = 0) :
    CompatibleProjectedDirichletProblem χ (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS))
      f g (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g))
      (nonconstantFirstSourceCoefficient χ S f g false)
      (nonconstantFirstSourceCoefficient χ S f g true) := by
  refine ⟨?_, (nonconstantCompatibleCLM_zero_waist_gauges χ hS hα0 hα1 f g).1,
    (nonconstantCompatibleCLM_zero_waist_gauges χ hS hα0 hα1 f g).2,
    nonconstantCompatibleCLM_moment_waist_gauge χ hS hα0 hα1 f g, ?_, ?_⟩
  · intro t ht θ
    rw [← neckCompatibleJacobiSlice_lift _ ht θ]
    exact nonconstantCompatibleCLM_coordinate_equation χ hS hα0 hα1 f g _ ht _
  · intro θ
    exact nonconstantCompatibleCLM_endpoint_of_zero_mean χ hS hα0 hα1 f g hf hg false θ
  · intro θ
    exact nonconstantCompatibleCLM_endpoint_of_zero_mean χ hS hα0 hα1 f g hf hg true θ


end Steklov.Realization.Analytic.Neck
