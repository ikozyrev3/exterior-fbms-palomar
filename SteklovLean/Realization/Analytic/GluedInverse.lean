module

public import SteklovLean.Realization.Analytic.GluedOperator

@[expose] public section

/-! **The inverse of a glued operator.** If `𝒜₀` is an isomorphism with `‖𝒜₀⁻¹‖ ≤ b` and the pieces differ from the reference pieces by at most `ε`, `4 b ε ≤ 1`, the glued operator is an
isomorphism of the same broken spaces with inverse of norm at most `2 b`. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_be995a8b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

/-- A small bounded perturbation of an isomorphism given by a relation. -/
theorem exists_perturbed_equiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {P : X → Y → Prop} (e : X ≃L[ℝ] Y) (he : ∀ x y, P x y ↔ e x = y) {b : ℝ} (hb : 0 ≤ b) (hinv : ∀ y, ‖e.symm y‖ ≤ b * ‖y‖) {f : X → Y}
    {L : X →L[ℝ] Y} (hL : ∀ x, L x = f x) {ε : ℝ} (nL : ‖L‖ ≤ 2 * ε) (hs : 4 * b * ε ≤ 1) :
    ∃ E : X ≃L[ℝ] Y, (∀ x y, P x (y - f x) ↔ E x = y) ∧ (∀ x, E x = e x + L x) ∧ ∀ y, ‖E.symm y‖ ≤ 2 * b * ‖y‖ := by
  haveI : CompleteSpace X := (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).mpr inferInstance
  have bL : b * ‖L‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left nL hb).trans (by linarith)
  have small : ‖e.symm.toContinuousLinearMap.comp L‖ < 1 :=
    lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => (hinv (L x)).trans (by
      calc b * ‖L x‖ ≤ b * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) hb
        _ = b * ‖L‖ * ‖x‖ := by ring
        _ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right bL (norm_nonneg x))) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨smallPerturbationEquiv e L small, fun x y => ?_, smallPerturbationEquiv_apply e L small, norm_smallPerturbationEquiv_symm_apply_le e L b hb hinv small bL⟩
  rw [he, smallPerturbationEquiv_apply, hL]
  exact eq_sub_iff_add_eq
section complete
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] (SF : EF → ℝ) (SH : EH → ℝ) (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ)
  (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)

theorem completeSpace_mixV {κF κH : Type} : ∀ j, CompleteSpace (MixV κF κH α j)
  | .inl _ => inferInstanceAs (CompleteSpace (CircleC2Jet α))
  | .inr _ => inferInstanceAs (CompleteSpace (HalfNeumannC2Jet α))
theorem completeSpace_mixT {κF κH : Type} : ∀ j, CompleteSpace (MixT κF κH α j)
  | .inl _ => inferInstanceAs (CompleteSpace (CircleC1Jet α))
  | .inr _ => inferInstanceAs (CompleteSpace (HalfNeumannC1Jet α))
theorem completeSpace_neckData : CompleteSpace (NeckData SF SH α) := by
  have h1 : ∀ e, CompleteSpace (AngularSource (SF e) α) := fun e => inferInstance
  have h2 : ∀ e, CompleteSpace (HalfAngularSource (SH e) α) := fun e => inferInstance
  infer_instance

/-- The data space of def:broken is complete. -/
theorem completeSpace_brokenData : CompleteSpace (BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) := by
  haveI h1 := completeSpace_neckData SF SH α
  haveI h2 : ∀ j, CompleteSpace (MixV (EF × Bool) (EH × Bool) α j) := completeSpace_mixV α
  haveI h3 : ∀ j, CompleteSpace (MixT (EF × Bool) (EH × Bool) α j) := completeSpace_mixT α
  haveI h4 : CompleteSpace (∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space) := inferInstance
  haveI h5 : CompleteSpace (∀ j, MixV (EF × Bool) (EH × Bool) α j) := inferInstance
  haveI h6 : CompleteSpace (∀ j, MixT (EF × Bool) (EH × Bool) α j) := inferInstance
  exact @CompleteSpace.prod _ _ _ _ h1 (@CompleteSpace.prod _ _ _ _ h4 (@CompleteSpace.prod _ _ _ _ h5 h6))
end complete

section
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)

variable {hF hH T hR α δ c0 𝔯 h𝔯}
variable (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)

/-- **The glued operator and its inverse.** If `𝒜₀` is an isomorphism with `‖𝒜₀⁻¹‖ ≤ b` and the pieces differ by at most `ε` with `4 b ε ≤ 1`, then the glued operator is an isomorphism
of the same broken spaces, `‖𝒜_M - 𝒜₀‖ ≤ 2 ε` and `‖𝒜_M⁻¹‖ ≤ 2 b`. -/
theorem PieceDifferences.exists_glued_equiv (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) {ε b : ℝ} (hε : 0 ≤ ε) (h : D.Small ε) (hb : 0 ≤ b) (hs : 4 * b * ε ≤ 1)
    {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} (e : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH)
    (he : ∀ x y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ↔ e x = y) (hinv : ∀ y, ‖e.symm y‖ ≤ b * ‖y‖) :
    ∃ (E : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) (L : BrokenHeights hF hH T hR α δ →L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH), (∀ x y, D.IsGluedImage eF eH χ hα1 x y ↔ E x = y) ∧
      (∀ x, E x = e x + L x) ∧ ‖L‖ ≤ 2 * ε ∧ ∀ y, ‖E.symm y‖ ≤ 2 * b * ‖y‖ :=
  haveI := completeSpace_brokenData SF SH T hR α δ c0 𝔯 h𝔯
  (D.exists_map eF eH hε h).elim fun L hL => (exists_perturbed_equiv e he hb hinv hL.1 hL.2 hs).elim fun E hE => ⟨E, L, hE.1, hE.2.1, hL.2, hE.2.2⟩
end


end Steklov.Realization.Analytic
