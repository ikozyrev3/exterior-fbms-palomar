module

public import SteklovLean.Realization.Finite.BoundarySeparatedPrincipalJets
public import SteklovLean.Realization.Finite.StackingForceFormula
public import SteklovLean.Realization.Finite.StackingLocalSources

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local notation "cₛ" => (4/5 : ℝ)

/-- The linear term is controlled by the absolute mass on the three
interfaces, also at the distinguished bridge with dependent force. -/
theorem stackingGap_slope_le_mass {l b : ℝ} (hl : 0 < l) (hb : b < 2*Real.pi) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ell : ℕ) (n : ℕ → ℕ) (angle : (k : ℕ) → Fin (n k) → Real.Angle)
      (waist : (k : ℕ) → Fin (n k) → ℝ) (alpha : ℕ → ℝ) (i : ℕ) (j : Fin (n i)),
    0 < i ∧ i < ell → 0 < waist i j →
    ∀ ψ : StackingOtherSources ell n i j → ℝ,
    (∀ k, stackingOtherAngle ell n angle i j k+(ψ k : Real.Angle) = angle i j) →
    (∀ k, ψ k ∈ Icc l b) →
    |waist i j*stackingForce ell n angle waist alpha i j/cₛ| ≤
      K * ∑ k, |stackingOtherWeight ell n waist i j k| := by
  let F := boundaryArticleKernel cₛ
  have hc : ContinuousOn (deriv F) (Icc l b) := by
    intro x hx
    have h : ContDiffAt ℝ ∞ F x := boundaryArticleKernel_contDiffAt
      (by norm_num) (by norm_num) ⟨hl.trans_le hx.1,hx.2.trans_lt hb⟩
    exact (h.derivWithin (m := 1) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨(|C|+1)/cₛ,by positivity,?_⟩
  intro ell n angle waist alpha i j hi ha ψ hψ hψ'
  let v := stackingOtherAngle ell n angle i j
  let w := stackingOtherWeight ell n waist i j
  let G := fun t : Real.Angle => deriv F ((angle i j).toReal-t.toReal)
  have hn (k) : angle i j ≠ v k := by
    intro he
    apply separatedAngle_nonzero hl hb (hψ' k)
    exact add_left_cancel (((hψ k).trans he).trans (add_zero _).symm)
  have hid : ∑ k, w k * G (v k) = waist i j*stackingForce ell n angle waist alpha i j := by
    unfold w v
    rw [stackingOtherSources_sum,stackingForce_eq_kernel ell n angle waist alpha i j hi
      (fun k h => hn (.inl ⟨k,h⟩)) (fun h k => hn (.inr (.inl ⟨k,h⟩)))
      (fun h k => hn (.inr (.inr ⟨k,h⟩))),mul_div_cancel₀ _ ha.ne']
  rw [← hid,abs_div,abs_of_pos (by norm_num : 0 < cₛ),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  have he : G (v k) = deriv F (ψ k) := by
    apply boundaryArticleKernel_deriv_eq_of_coe_eq
    rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
    exact sub_eq_iff_eq_add.mpr ((hψ k).symm.trans (add_comm _ _))
  rw [abs_mul,he,mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hC _ (hψ' k)).trans
    (by linarith [le_abs_self C])) (abs_nonneg _)

end SteklovLean.Realization.Finite
