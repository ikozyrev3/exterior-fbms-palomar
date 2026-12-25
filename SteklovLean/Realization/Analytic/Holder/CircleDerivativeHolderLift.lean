module

public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! # Actual circle differentiation gives a bounded Hölder lift -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_876b81f3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleCMap_lipschitz_of_hasDerivAt (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) (θ φ : AddCircle (2 * Real.pi)) :
    |F θ - F φ| ≤ ‖G‖ * dist θ φ := by
  obtain ⟨h, he, hdist⟩ := exists_circle_difference_lift θ φ
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hD (t : ℝ) : HasDerivAt (fun x : ℝ => F ((a-x : ℝ) : AddCircle (2 * Real.pi)))
      (-G ((a-t : ℝ) : AddCircle (2 * Real.pi))) t := by
    convert! (hd (a-t)).comp t ((hasDerivAt_const t a).sub (hasDerivAt_id t)) using 1
    simp
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ (univ : Set ℝ)) => (hD t).hasDerivWithinAt)
    (fun t (_ : t ∈ (univ : Set ℝ)) => by
      simpa only [norm_neg] using (G.norm_coe_le_norm ((a-t : ℝ) : AddCircle (2 * Real.pi))))
    convex_univ (mem_univ (0 : ℝ)) (mem_univ h)
  have he' : ((a-h : ℝ) : AddCircle (2 * Real.pi)) = φ := by
    rw [AddCircle.coe_sub]
    exact he
  simpa only [he', sub_zero, Real.norm_eq_abs, hdist, abs_sub_comm] using! hb

theorem circleCMap_holder_of_hasDerivAt {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) (θ φ : AddCircle (2 * Real.pi)) :
    |F θ - F φ| ≤ (Real.pi ^ (1-(α : ℝ)) * ‖G‖) * dist θ φ ^ (α : ℝ) := by
  have hdiam : dist θ φ ≤ Real.pi := by
    rw [dist_eq_norm]
    simpa only [abs_of_pos (show 0 < 2*Real.pi by positivity), mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using
      AddCircle.norm_le_half_period (2 * Real.pi) (x := θ-φ) (show 2*Real.pi ≠ 0 by positivity)
  have hp : dist θ φ ≤ Real.pi ^ (1-(α : ℝ)) * dist θ φ ^ (α : ℝ) := by
    by_cases he : dist θ φ = 0
    · rw [he]
      positivity
    · have hpos : 0 < dist θ φ := lt_of_le_of_ne dist_nonneg (Ne.symm he)
      have hpow := Real.rpow_le_rpow dist_nonneg hdiam (sub_nonneg.mpr hα)
      calc
        _ = dist θ φ ^ (α : ℝ) * dist θ φ ^ (1-(α : ℝ)) := by
          rw [← Real.rpow_add hpos, show (α : ℝ)+(1-(α : ℝ)) = 1 by ring, Real.rpow_one]
        _ ≤ dist θ φ ^ (α : ℝ) * Real.pi ^ (1-(α : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := mul_comm _ _
  exact (circleCMap_lipschitz_of_hasDerivAt F G hd θ φ).trans
    ((mul_le_mul_of_nonneg_left hp (norm_nonneg G)).trans_eq (by ring))

def circleDerivativeHolderSource {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) : Source (AddCircle (2 * Real.pi)) α :=
  ofBounded (BoundedContinuousFunction.mkOfCompact F) (Real.pi ^ (1-(α : ℝ)) * ‖G‖)
    (circleCMap_holder_of_hasDerivAt hα F G hd)

@[simp] theorem circleDerivativeHolderSource_values {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) (θ : AddCircle (2 * Real.pi)) :
    values (circleDerivativeHolderSource hα F G hd) θ = F θ := rfl

theorem norm_circleDerivativeHolderSource_le {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) :
    ‖circleDerivativeHolderSource hα F G hd‖ ≤ max ‖F‖ (Real.pi ^ (1-(α : ℝ)) * ‖G‖) :=
  norm_ofBounded_le _ (by positivity) _

end Steklov.Realization.Analytic.Holder
