module

public import SteklovLean.Realization.Analytic.NeckHolderPairCompatibility

@[expose] public section

/-! # Interior differentiation and closed continuity imply genuine radial compatibility -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_a1b1acd9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Actual continuous global representatives need differentiability only
in the open neck. The integral identities, hence endpoint within derivatives,
are consequences of FTC rather than endpoint differentiability assumptions. -/
theorem neckRadialCompatible_of_interior {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α)
    (h : ∀ θ : AddCircle (2 * Real.pi), ∃ F G : C(ℝ,ℝ),
      (∀ x : Icc (-S) S, values u (x,θ) = F x.val) ∧
      (∀ x : Icc (-S) S, values v (x,θ) = G x.val) ∧
      (∀ x : ℝ, x ∈ Ioo (-S) S → HasDerivAt F (G x) x)) :
    (u,v) ∈ neckRadialCompatibleSubmodule hS α := by
  apply (mem_neckRadialCompatibleSubmodule_iff hS _).mpr
  intro θ x y
  obtain ⟨F,G,hF,hG,hd⟩ := h θ
  have he : neckSourceHeightSliceCLM S α θ v = restrictContinuous (-S) S G G.continuous := by
    ext t
    exact hG t
  rw [hF y,hF x,he,intervalIntegral_restrictContinuous]
  have hFTC (a b : Icc (-S) S) (hab : a.val ≤ b.val) :
      (∫ t in a.val..b.val, G t) = F b.val-F a.val := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab F.continuous.continuousOn
    · intro t ht
      exact hd t ⟨lt_of_le_of_lt a.property.1 ht.1, lt_of_lt_of_le ht.2 b.property.2⟩
    · exact G.continuous.intervalIntegrable a.val b.val
  by_cases hxy : x.val ≤ y.val
  · exact (hFTC x y hxy).symm
  · rw [intervalIntegral.integral_symm]
    rw [hFTC y x (le_of_not_ge hxy)]
    ring

end Steklov.Realization.Analytic.Neck
