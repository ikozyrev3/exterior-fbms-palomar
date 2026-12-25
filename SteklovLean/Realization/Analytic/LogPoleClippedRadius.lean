module

public import SteklovLean.Realization.Analytic.Holder.ScaledBoundedLipschitzLift
public import SteklovLean.Realization.Analytic.LogPoleCircularResidual

@[expose] public section

/-! Radial factors for continuing the external logarithmic residual. This
clips only residual factors; it does not smooth the logarithmic seed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder

def logPoleClippedRadius (R : ℝ) (z : ℂ) : ℝ := max R (min 2 ‖z‖)

theorem logPoleClippedRadius_lower (R : ℝ) (z : ℂ) : R ≤ logPoleClippedRadius R z :=
  le_max_left _ _

theorem logPoleClippedRadius_upper {R : ℝ} (hR : R ≤ 2) (z : ℂ) :
    logPoleClippedRadius R z ≤ 2 := max_le hR (min_le_left _ _)

theorem logPoleClippedRadius_eq {R : ℝ} {z : ℂ} (hR : R ≤ ‖z‖) (hz : ‖z‖ ≤ 2) :
    logPoleClippedRadius R z = ‖z‖ := by
  simp only [logPoleClippedRadius,min_eq_right hz,max_eq_right hR]

theorem logPoleClippedRadius_lipschitz (R : ℝ) : LipschitzWith 1 (logPoleClippedRadius R) :=
  (lipschitzWith_one_norm.const_min 2).const_max R

theorem logPoleClippedRadius_continuous (R : ℝ) : Continuous (logPoleClippedRadius R) :=
  (logPoleClippedRadius_lipschitz R).continuous

theorem abs_log_sub_le_of_radius_lower {R x y : ℝ} (hR : 0 < R)
    (hx : R ≤ x) (hy : R ≤ y) :
    |Real.log x-Real.log y| ≤ (1/R)*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Ici R) => (Real.hasDerivAt_log (hR.trans_le ht).ne').hasDerivWithinAt)
    (fun t (ht : t ∈ Ici R) => (show ‖t⁻¹‖ ≤ 1/R by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hR.trans_le ht)),one_div]
      exact inv_anti₀ hR ht)) (convex_Ici R) hy hx
  simpa only [Real.norm_eq_abs] using h

theorem logPoleClippedLog_lipschitz {R : ℝ} (hR : 0 < R) (z w : ℂ) :
    |Real.log (logPoleClippedRadius R z)-Real.log (logPoleClippedRadius R w)| ≤
      (1/R)*dist z w := by
  have h := abs_log_sub_le_of_radius_lower hR
    (logPoleClippedRadius_lower R z) (logPoleClippedRadius_lower R w)
  have hr := (logPoleClippedRadius_lipschitz R).dist_le_mul z w
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at hr
  exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))

theorem logPoleClippedLog_bound {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (z : ℂ) :
    |Real.log (logPoleClippedRadius R z)| ≤ 1/R + Real.log 2 := by
  have hp := hR.trans_le (logPoleClippedRadius_lower R z)
  have hl := Real.log_le_log hR (logPoleClippedRadius_lower R z)
  have hu := Real.log_le_log hp (logPoleClippedRadius_upper (hR1.trans (by norm_num)) z)
  have hlog := abs_log_le_inverse_of_pos_le_one hR hR1
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact abs_le.mpr ⟨by linarith [(neg_abs_le (Real.log R))], by linarith [one_div_pos.mpr hR]⟩

def logPoleClippedLogSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) : Source ℂ α :=
  scaledBoundedLipschitzHolderSource hα1
    ⟨fun z => Real.log (logPoleClippedRadius R z),
      (logPoleClippedRadius_continuous R).log
        (fun z => (hR.trans_le (logPoleClippedRadius_lower R z)).ne')⟩
    (1/R+Real.log 2) (1/R) R hR (logPoleClippedLog_bound hR hR1)
    (by positivity) (logPoleClippedLog_lipschitz hR)

@[simp] theorem logPoleClippedLogSource_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (z : ℂ) :
    values (logPoleClippedLogSource hα1 hR hR1) z =
      Real.log (logPoleClippedRadius R z) := rfl

theorem inv_sub_le_of_radius_lower {R x y : ℝ} (hR : 0 < R)
    (hx : R ≤ x) (hy : R ≤ y) :
    |1/x-1/y| ≤ (1/R^2)*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Ici R) => (show HasDerivAt (fun t : ℝ => 1/t) (-1/t^2) t by
      simpa only [one_div, neg_div, div_pow, one_pow] using
        hasDerivAt_inv (hR.trans_le ht).ne').hasDerivWithinAt)
    (fun t (ht : t ∈ Ici R) => (show ‖-1/t^2‖ ≤ 1/R^2 by
      rw [Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg t)]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hR)
        (pow_le_pow_left₀ hR.le ht 2))) (convex_Ici R) hy hx
  simpa only [Real.norm_eq_abs] using h

theorem logPoleClippedInverse_bound {R : ℝ} (hR : 0 < R) (z : ℂ) :
    |1/logPoleClippedRadius R z| ≤ 1/R := by
  rw [abs_of_pos (one_div_pos.mpr (hR.trans_le (logPoleClippedRadius_lower R z)))]
  exact one_div_le_one_div_of_le hR (logPoleClippedRadius_lower R z)

theorem logPoleClippedInverse_lipschitz {R : ℝ} (hR : 0 < R) (z w : ℂ) :
    |1/logPoleClippedRadius R z-1/logPoleClippedRadius R w| ≤ (1/R^2)*dist z w := by
  have h := inv_sub_le_of_radius_lower hR
    (logPoleClippedRadius_lower R z) (logPoleClippedRadius_lower R w)
  have hr := (logPoleClippedRadius_lipschitz R).dist_le_mul z w
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at hr
  exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))

def logPoleClippedInverseSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) : Source ℂ α :=
  scaledBoundedLipschitzHolderSource hα1
    ⟨fun z => 1/logPoleClippedRadius R z,
      continuous_const.div (logPoleClippedRadius_continuous R)
        (fun z => (hR.trans_le (logPoleClippedRadius_lower R z)).ne')⟩
    (1/R) (1/R^2) R hR (logPoleClippedInverse_bound hR)
    (by positivity) (logPoleClippedInverse_lipschitz hR)

@[simp] theorem logPoleClippedInverseSource_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (z : ℂ) :
    values (logPoleClippedInverseSource hα1 hR) z = 1/logPoleClippedRadius R z := rfl

theorem scaledNorm_logPoleClippedInverseSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) :
    sourceScaledHolderNorm R (logPoleClippedInverseSource hα1 hR) ≤ 3/R := by
  unfold logPoleClippedInverseSource
  simpa only [mul_one] using
    scaledNorm_firstOrderPoleResidual_le hα1
      ⟨fun z => 1/logPoleClippedRadius R z,
        continuous_const.div (logPoleClippedRadius_continuous R)
          (fun z => (hR.trans_le (logPoleClippedRadius_lower R z)).ne')⟩
      hR zero_le_one (logPoleClippedInverse_bound hR) (logPoleClippedInverse_lipschitz hR)

end Steklov.Realization.Analytic
