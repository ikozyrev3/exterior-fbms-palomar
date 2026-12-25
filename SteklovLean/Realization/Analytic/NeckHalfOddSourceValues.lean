module

public import SteklovLean.Realization.Analytic.NeckHalfCircleOrbit
public import SteklovLean.Realization.Analytic.NeckHalfCrossDistance
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection

@[expose] public section

/-! Actual odd extension values of half Holder data vanishing at both endpoints. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def halfCircleOddExtensionValue {α : ℝ≥0} (q : Source NeckHalfAngle α) (θ : AddCircle (2*Real.pi)) : ℝ :=
  if 0 ≤ circleCosine (2*Real.pi) 1 θ then values q (halfCircleFold θ) else -(values q (halfCircleFold θ))

theorem halfCircleOddExtensionValue_on_interval {α : ℝ≥0} (q : Source NeckHalfAngle α) (x : NeckHalfAngle) :
    halfCircleOddExtensionValue q (x.val : AddCircle (2*Real.pi)) = values q x := by
  unfold halfCircleOddExtensionValue
  rw [circleFirstCosine_real,ite_eq_left (Real.cos_nonneg_of_mem_Icc x.property),halfCircleFold_on_interval]

theorem halfCircleOddExtensionValue_on_reflection {α : ℝ≥0} (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) (x : NeckHalfAngle) :
    halfCircleOddExtensionValue q ((Real.pi : AddCircle (2*Real.pi))-(x.val : AddCircle (2*Real.pi))) = -(values q x) := by
  by_cases hx : x = halfAngleEndpoint false ∨ x = halfAngleEndpoint true
  · have hz : values q x = 0 := by rcases hx with h|h <;> rw [h]; exact hq false; exact hq true
    unfold halfCircleOddExtensionValue
    rw [halfCircleFold_reflection,halfCircleFold_on_interval,hz]
    simp only [neg_zero,ite_self]
  · have hi : x.val ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
      have hl : x.val ≠ -(Real.pi/2) := by
        intro he
        exact hx (Or.inl (Subtype.ext he))
      have hr : x.val ≠ Real.pi/2 := by
        intro he
        exact hx (Or.inr (Subtype.ext he))
      exact ⟨lt_of_le_of_ne x.property.1 (Ne.symm hl),lt_of_le_of_ne x.property.2 hr⟩
    have hc := Real.cos_pos_of_mem_Ioo hi
    unfold halfCircleOddExtensionValue
    rw [circleFirstCosine_reflection,circleFirstCosine_real,
      ite_eq_right (by linarith : ¬ (0 : ℝ) ≤ -(Real.cos x.val)),halfCircleFold_reflection,halfCircleFold_on_interval]

theorem abs_halfCircleOddExtensionValue_le {α : ℝ≥0} (q : Source NeckHalfAngle α) (θ : AddCircle (2*Real.pi)) :
    |halfCircleOddExtensionValue q θ| ≤ ‖q‖ := by
  unfold halfCircleOddExtensionValue
  split_ifs <;> simpa only [abs_neg] using abs_values_le_norm q (halfCircleFold θ)

theorem abs_half_source_sum_cross_le {α : ℝ≥0} (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) (x y : NeckHalfAngle) :
    |values q x+values q y| ≤ (2*‖q‖)*
      dist (x.val : AddCircle (2*Real.pi)) ((Real.pi : AddCircle (2*Real.pi))-(y.val : AddCircle (2*Real.pi)))^(α : ℝ) := by
  obtain ⟨right,hx,hy⟩ := exists_half_common_endpoint_distance_le x y
  have hb (z : NeckHalfAngle) (hz : dist z (halfAngleEndpoint right) ≤
      dist (x.val : AddCircle (2*Real.pi)) ((Real.pi : AddCircle (2*Real.pi))-(y.val : AddCircle (2*Real.pi)))) :
      |values q z| ≤ ‖q‖*dist (x.val : AddCircle (2*Real.pi))
        ((Real.pi : AddCircle (2*Real.pi))-(y.val : AddCircle (2*Real.pi)))^(α : ℝ) := by
    have h := values_holder_bound q z (halfAngleEndpoint right)
    rw [hq right,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hz α.property) (norm_nonneg q))
  have h := abs_add_le (values q x) (values q y)
  nlinarith only [h,hb x hx,hb y hy]

theorem halfCircleOddExtensionValue_holder {α : ℝ≥0} (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) (θ φ : AddCircle (2*Real.pi)) :
    |halfCircleOddExtensionValue q θ-halfCircleOddExtensionValue q φ| ≤ (2*‖q‖)*dist θ φ^(α : ℝ) := by
  have hh (x y : NeckHalfAngle) : |values q x-values q y| ≤ (2*‖q‖)*
      dist (x.val : AddCircle (2*Real.pi)) (y.val : AddCircle (2*Real.pi))^(α : ℝ) := by
    rw [halfCircleInterval_isometry.dist_eq]
    have h := values_holder_bound q x y
    nlinarith [norm_nonneg q,Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ)]
  obtain ⟨x,hx|hx⟩ := exists_halfAngle_or_reflection θ
  · obtain ⟨y,hy|hy⟩ := exists_halfAngle_or_reflection φ
    · rw [← hx,← hy,halfCircleOddExtensionValue_on_interval,halfCircleOddExtensionValue_on_interval]
      exact hh x y
    · rw [← hx,← hy,halfCircleOddExtensionValue_on_interval,halfCircleOddExtensionValue_on_reflection q hq,sub_neg_eq_add]
      exact abs_half_source_sum_cross_le q hq x y
  · obtain ⟨y,hy|hy⟩ := exists_halfAngle_or_reflection φ
    · rw [← hx,← hy,halfCircleOddExtensionValue_on_reflection q hq,halfCircleOddExtensionValue_on_interval]
      have h := abs_half_source_sum_cross_le q hq y x
      rw [dist_comm] at h
      calc
        _ = |values q y+values q x| := by rw [show -(values q x)-values q y = -(values q y+values q x) by ring,abs_neg]
        _ ≤ _ := h
    · rw [← hx,← hy,halfCircleOddExtensionValue_on_reflection q hq,halfCircleOddExtensionValue_on_reflection q hq,
        halfCircle_reflection_dist,neg_sub_neg,abs_sub_comm]
      exact hh x y

end Steklov.Realization.Analytic.Neck
