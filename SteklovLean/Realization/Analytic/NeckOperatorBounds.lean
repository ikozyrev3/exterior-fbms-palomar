module

public import SteklovLean.Realization.Analytic.NeckOperatorRelation

@[expose] public section

/-! The bounds of the neck operator and of the traces. They do not depend on the lengths of the necks. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface MeasureTheory
local instance localInstance_f81ded53_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section family
variable {EF EH : Type} [Fintype EF] [Fintype EH] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  {α : ℝ≥0} (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1)

theorem norm_neckValueAt_le (x : NeckHeights hF hH α) : ‖fun j => neckValueAt hF hH j x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun
    | .inl p => ?_
    | .inr p => ?_
  · exact norm_endSign_smul_le (X := CircleC2Jet α) p.2 ((norm_neckC2HeightTraceCLM_apply_le _ α _ _).trans ((norm_le_pi_norm x.1 p.1).trans (norm_fst_le x)))
  · exact norm_endSign_smul_le (X := HalfNeumannC2Jet α) p.2 ((norm_neckHalfC2HeightTraceCLM_apply_le _ α _ _).trans
      ((norm_le_pi_norm x.2.2.1 p.1).trans ((norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))))
theorem norm_neckNormalAt_le (x : NeckHeights hF hH α) : ‖fun j => neckNormalAt hF hH j x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun
    | .inl p => ?_
    | .inr p => ?_
  · exact norm_endSign_smul_le (X := CircleC1Jet α) p.2 ((norm_neckC2NormalTraceCLM_apply_le _ α _ _).trans ((norm_le_pi_norm x.1 p.1).trans (norm_fst_le x)))
  · exact norm_endSign_smul_le (X := HalfNeumannC1Jet α) p.2 ((norm_neckHalfC1NormalTraceCLM_apply_le _ α _ _).trans
      ((norm_le_pi_norm x.2.2.1 p.1).trans ((norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))))

/-- The bound of the neck operator; it depends only on the cutoff `χ`. -/
def neckOperatorConstant (χ : ForceProfileCutoff) : ℝ := 10 + 6 * max (2 * coreValueBound χ) (coreDerivativeBound χ)

theorem neckOperatorConstant_nonneg : 0 ≤ neckOperatorConstant χ := by
  have : 0 ≤ max (2 * coreValueBound χ) (coreDerivativeBound χ) := le_max_of_le_left (mul_nonneg zero_le_two (coreValueBound_nonneg χ))
  unfold neckOperatorConstant
  positivity

theorem norm_neckOperator_le (x : NeckHeights hF hH α) : ‖neckOperator hF hH χ hα1 x‖ ≤ neckOperatorConstant χ * ‖x‖ := by
  have hm : 0 ≤ max (2 * coreValueBound χ) (coreDerivativeBound χ) := le_max_of_le_left (mul_nonneg zero_le_two (coreValueBound_nonneg χ))
  have hx := norm_nonneg x
  have n1 (e) : ‖x.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm x.1 e).trans (norm_fst_le x)
  have n2 (e) : ‖x.2.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm x.2.1 e).trans ((norm_fst_le x.2).trans (norm_snd_le x))
  have n3 (e) : ‖x.2.2.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm x.2.2.1 e).trans ((norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))
  have n4 (e) : ‖x.2.2.2 e‖ ≤ ‖x‖ := (norm_le_pi_norm x.2.2.2 e).trans ((norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))
  have hB : 0 ≤ neckOperatorConstant χ * ‖x‖ := mul_nonneg (neckOperatorConstant_nonneg χ) hx
  have h2 : 2 * ‖x‖ ≤ neckOperatorConstant χ * ‖x‖ := mul_le_mul_of_nonneg_right (by unfold neckOperatorConstant; linarith) hx
  have hJ {S : ℝ} (hS : 0 < S) (U : NeckC2HolderJet hS.le α) (hU : ‖U‖ ≤ ‖x‖) : ‖neckClosedC2JacobiCLM hS.le hα1 U‖ ≤ 10 * ‖x‖ :=
    ((neckClosedC2JacobiCLM hS.le hα1).le_of_opNorm_le (norm_neckClosedC2JacobiCLM_le hS.le hα1) U).trans (mul_le_mul_of_nonneg_left hU (by norm_num))
  have e : neckOperatorConstant χ * ‖x‖ = 10 * ‖x‖ + 6 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * ‖x‖ := by unfold neckOperatorConstant; ring
  refine max_le ((pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_) (max_le ((pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_) ((pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_)))
  · rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hJ (neckDN_pos (hF j)) _ (n1 j)) ((norm_articleBrokenFullCoreProfileCLM_apply_le χ α hα1 _).trans
      (mul_le_mul_of_nonneg_left (n2 j) (by positivity))))
  · exact ((norm_fullGaugeCLM_le _ _).trans (mul_le_mul_of_nonneg_left (n1 j) zero_le_two)).trans h2
  · rw [e]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_halfNeckSourceRestriction_apply_le _ α _).trans (hJ (neckDN_pos (hH j)) (x.2.2.1 j).val (n3 j)))
      ((norm_articleBrokenHalfCoreProfileCLM_apply_le χ α hα1 _).trans (mul_le_mul_of_nonneg_left (n4 j) (by positivity))))
  · exact ((abs_halfNeckGauge_le (neckDN_pos (hH j)) (x.2.2.1 j).val).trans (mul_le_mul_of_nonneg_left (n3 j) zero_le_two)).trans h2
end family


end Steklov.Realization.Analytic
