module

public import SteklovLean.Realization.Analytic.NeckExponentialTails

@[expose] public section

/-! Exact changes of variable in the actual whole-line exponential Green tails. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Set MeasureTheory

theorem integral_add_Ioi_zero (f : ℝ → ℝ) (s : ℝ) :
    (∫ d in Ioi (0 : ℝ), f (s+d)) = ∫ t in Ioi s, f t := by
  have h := (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (Homeomorph.addLeft s).isClosedEmbedding.measurableEmbedding f (Ioi s)
  have he : (fun d : ℝ => s+d) ⁻¹' Ioi s = Ioi 0 := by
    ext d
    simp
  rw [he] at h
  exact h

theorem integral_sub_Ioi_zero (f : ℝ → ℝ) (s : ℝ) :
    (∫ d in Ioi (0 : ℝ), f (s-d)) = ∫ t in Iic s, f t := by
  have h := (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (Homeomorph.addLeft s).isClosedEmbedding.measurableEmbedding f (Iic s)
  have he : (fun d : ℝ => s+d) ⁻¹' Iic s = Iic 0 := by
    ext d
    simp
  rw [he] at h
  rw [← h]
  simpa only [neg_zero,sub_eq_add_neg] using
    integral_comp_neg_Ioi (0 : ℝ) (fun d => f (s+d))

theorem expRightTail_eq_shifted (k : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    expRightTail k q s = ∫ d in Ioi (0 : ℝ), Real.exp ((-k)*d) * q (s+d) := by
  rw [expRightTail, ← integral_add_Ioi_zero (fun t => Real.exp ((-k)*t)*q t) s,
    ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem expLeftTail_eq_shifted (k : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    expLeftTail k q s = ∫ d in Ioi (0 : ℝ), Real.exp ((-k)*d) * q (s-d) := by
  rw [expLeftTail, ← integral_sub_Ioi_zero (fun t => Real.exp (k*t)*q t) s,
    ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrableOn_exp_shifted_right {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    IntegrableOn (fun d => Real.exp ((-k)*d)*q (s+d)) (Ioi 0) volume :=
  integrableOn_exp_times_bounded
    (q.compContinuous ⟨fun d => s+d, continuous_const.add continuous_id⟩) (-k) (Ioi 0)
    (integrableOn_exp_mul_Ioi (by linarith) 0)

theorem integrableOn_exp_shifted_left {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    IntegrableOn (fun d => Real.exp ((-k)*d)*q (s-d)) (Ioi 0) volume :=
  integrableOn_exp_times_bounded
    (q.compContinuous ⟨fun d => s-d, continuous_const.sub continuous_id⟩) (-k) (Ioi 0)
    (integrableOn_exp_mul_Ioi (by linarith) 0)

end Steklov.Realization.Analytic.Neck
