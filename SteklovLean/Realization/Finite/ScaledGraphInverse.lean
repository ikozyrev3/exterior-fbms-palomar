module

public import SteklovLean.Realization.Finite.ScaledForwardJets

@[expose] public section

/-! Scaled inverse norm for an actual small horizontal displacement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite


/-- Uniform version for families of actual horizontal displacements. -/
theorem uniform_scaled_graph_inverse
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) {a M D q : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hq : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S U : Set E} (_ : IsOpen S) (_ : IsOpen U) (_ : Convex ℝ U)
      (d g : E → E) {r : ℝ}, 0 < r →
      ScaledHolder.MemScaledHolder S (k+1) a r d →
      ScaledHolder.scaledHolderNorm S (k+1) a r d ≤ M*r →
      (∀ x ∈ S, ‖fderiv ℝ d x‖ ≤ q) →
      (∀ x ∈ U, ContDiffAt ℝ (k+1) g x) → MapsTo g U S →
      (∀ x ∈ U, g x + d (g x) = x) → (∀ x ∈ U, ‖g x‖ ≤ D*r) →
      (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder U k a r g ∧
      ScaledHolder.scaledHolderNorm U k a r g ≤
        (((k:ℝ)+1) + (2:ℝ)^(1-a)) * (r*C) := by
  have hB : 1 ≤ (1-q)⁻¹ := (one_le_inv₀ (sub_pos.mpr hq1)).mpr (by linarith)
  obtain ⟨C,hC,hbound⟩ := uniform_scaled_displacement_inverse (E := E) k ha ha1
    (show 1 ≤ D+1+M by linarith) hB (show 1 ≤ D+1 by linarith)
  refine ⟨C,hC,?_⟩
  intro S U hs ho hc d g r hr hd hdN hd1 hg hm he hz hdiam
  have hf := normalized_displacement_jets hs hd
    (show r⁻¹ * ScaledHolder.scaledHolderNorm S (k+1) a r d ≤ M from by
      apply (inv_mul_le_iff₀ hr).mpr
      simpa only [mul_comm] using hdN) hq1 hd1
  apply hbound ho hc (fun x => x+d x) g hr hdiam
  · intro x hx
    exact hf.1 _ (hm hx)
  · exact hg
  · exact he
  · intro x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hh := (inv_mul_le_iff₀ hr).mpr (show ‖g x‖ ≤ r*D by
      simpa only [mul_comm] using hz x hx)
    linarith
  · intro i hi x hx
    apply (hf.2.1 i hi _ (hm hx)).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hh := (inv_mul_le_iff₀ hr).mpr (show ‖g x‖ ≤ r*D by
      simpa only [mul_comm] using hz x hx)
    linarith
  · intro x hx
    exact hf.2.2 _ (hm hx)

end SteklovLean.Realization.Finite


