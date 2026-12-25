module

public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift

@[expose] public section

/-! Same-exponent quotient-circle control from bounded values and local
positive real increments; all constants are explicit. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_8bc53cfa_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circle_holder_of_local_positive_increments {α : ℝ≥0} (hα : 0<(α : ℝ))
    {L M K : ℝ} (hL : 0<L) (hM : 0≤M) (hK : 0≤K)
    (F : AddCircle (2*Real.pi)→ℝ) (hb : ∀ θ, |F θ|≤M)
    (hi : ∀ x h : ℝ, 0<h → h≤L →
      |F ((x+h) : AddCircle (2*Real.pi))-F (x : AddCircle (2*Real.pi))|≤K*h^(α : ℝ))
    (θ φ : AddCircle (2*Real.pi)) :
    |F θ-F φ|≤(K+2*M/L^(α : ℝ))*(dist θ φ)^(α : ℝ) := by
  have hpow : 0<L^(α : ℝ) := Real.rpow_pos_of_pos hL _
  have hfull (x h : ℝ) (hh : 0<h) :
      |F ((x+h) : AddCircle (2*Real.pi))-F (x : AddCircle (2*Real.pi))|≤
        (K+2*M/L^(α : ℝ))*h^(α : ℝ) := by
    by_cases hs : h≤L
    · exact (hi x h hh hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
    · have hp : L^(α : ℝ)≤h^(α : ℝ) := Real.rpow_le_rpow hL.le (le_of_not_ge hs) α.property
      have hr : (1 : ℝ)≤h^(α : ℝ)/L^(α : ℝ) := (le_div_iff₀ hpow).mpr (by simpa using hp)
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ 2*M := by linarith [hb ((x+h) : AddCircle (2*Real.pi)),hb (x : AddCircle (2*Real.pi))]
        _ ≤ (2*M)*(h^(α : ℝ)/L^(α : ℝ)) := le_mul_of_one_le_right (by positivity) hr
        _ = (2*M/L^(α : ℝ))*h^(α : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (by positivity)
  have hreal (x y : ℝ) : |F (x : AddCircle (2*Real.pi))-F (y : AddCircle (2*Real.pi))|≤
      (K+2*M/L^(α : ℝ))*|x-y|^(α : ℝ) := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have h := hfull x (y-x) (sub_pos.mpr hxy)
      have he : (x : AddCircle (2*Real.pi))+((y-x : ℝ) : AddCircle (2*Real.pi))=(y : AddCircle (2*Real.pi)) := by
        change ((x+(y-x) : ℝ) : AddCircle (2*Real.pi))=_
        congr 1
        ring
      rw [he,abs_sub_comm] at h
      simpa only [abs_of_neg (sub_neg.mpr hxy),neg_sub] using h
    · simp only [sub_self,abs_zero,Real.zero_rpow (ne_of_gt hα),mul_zero,le_refl]
    · have h := hfull y (x-y) (sub_pos.mpr hyx)
      have he : (y : AddCircle (2*Real.pi))+((x-y : ℝ) : AddCircle (2*Real.pi))=(x : AddCircle (2*Real.pi)) := by
        change ((y+(x-y) : ℝ) : AddCircle (2*Real.pi))=_
        congr 1
        ring
      rw [he] at h
      simpa only [abs_of_pos (sub_pos.mpr hyx)] using h
  obtain ⟨h,hh,hdist⟩ := exists_circle_difference_lift θ φ
  let x := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) φ).val
  have hx : (x : AddCircle (2*Real.pi))=φ := AddCircle.coe_equivIoc (p := 2*Real.pi) (a := -Real.pi) (y := φ)
  have hθ : ((x+h : ℝ) : AddCircle (2*Real.pi))=θ := by
    change (x : AddCircle (2*Real.pi))+(h : AddCircle (2*Real.pi))=θ
    rw [hx]
    exact (sub_eq_iff_eq_add.mp hh).symm
  have hb := hreal (x+h) x
  rw [hθ,hx,show x+h-x=h by ring,hdist] at hb
  exact hb

end Steklov.Realization.Analytic.Holder
