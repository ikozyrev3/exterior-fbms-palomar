module

public import SteklovLean.Realization.Finite.CenteredLogQuadratic

@[expose] public section

/-! Size of the logarithmic term in the original unfolded Green error. -/
noncomputable section
open Set
namespace SteklovLean.Realization.Finite


/-- The exact original complex logarithm differs from the Euclidean
logarithm by its linear radial term and a quadratically bounded correction. -/
theorem flatLogTarget_centered_quadratic {t s φ : ℝ}
    (hθ : |φ| ≤ Real.pi)
    (hne : Complex.exp ((t : ℂ) + (φ : ℂ)*Complex.I) ≠ Complex.exp (s : ℂ)) :
    interiorFlatLogTarget t s φ 0 =
      Real.log (Real.sqrt ((t-s)^2+φ^2)) + (t-s)/2 +
        smoothLogarithmicPoleCorrection (t-s,φ) ∧
      |smoothLogarithmicPoleCorrection (t-s,φ)| ≤
        (Classical.choose centeredLog_quadratic_and_gradient_bound) * ‖((t-s,φ) : ℝ × ℝ)‖^2 := by
  have hx : ((t-s,φ) : ℝ × ℝ) ≠ (0,0) := by
    intro he
    have ht' : t = s := by have := congrArg Prod.fst he; dsimp at this; linarith
    have hφ : φ = 0 := congrArg Prod.snd he
    apply hne
    simp [ht', hφ]
  have hl := dampedLogKernel_sub_log_radius_eq_logarithmicPoleCorrection hx hθ
  have hc := logarithmicPoleCorrection_add_half_abs_eq_smooth_physical_strip (t-s,φ) hθ
  have htarg := interiorFlatLogTarget_eq t s φ 0 (by simpa using hne)
  simp only [sub_zero] at htarg
  dsimp only at hl hc
  constructor
  · rw [htarg]
    by_cases h : 0 ≤ t-s
    · rw [max_eq_left h, abs_of_nonneg h] at *
      linarith
    · have h' : t-s ≤ 0 := le_of_not_ge h
      rw [max_eq_right h', abs_of_nonpos h'] at *
      linarith
  · exact ((Classical.choose_spec centeredLog_quadratic_and_gradient_bound).2
      (t-s,φ) hθ).1


end SteklovLean.Realization.Finite


