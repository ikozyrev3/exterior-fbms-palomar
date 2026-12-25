module

public import SteklovLean.Realization.Analytic.FilledModeRadial

@[expose] public section

/-! Exact nonresonance and reflection estimates for all positive c.
The source relation d=1-2*c^2 replaces compact-range uniform hypotheses. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem filledModeDenominator_pos_of_critical {k c d : ℝ} (hk : 1≤k) (hc : 0<c)
    (hcritical : d=1-2*c^2) : 0<filledModeDenominator k c d := by
  have hsq : 1≤k^2 := by nlinarith only [hk,sq_nonneg (k-1)]
  have hprod : 0<c*k := mul_pos hc (by linarith)
  unfold filledModeDenominator
  rw [hcritical]
  nlinarith only [hsq,hprod,sq_nonneg c]

theorem abs_filledModeReflection_le_one_of_critical {k c d : ℝ} (hk : 1≤k) (hc : 0<c)
    (hcritical : d=1-2*c^2) : |filledModeReflection k c d|≤1 := by
  have hpos := filledModeDenominator_pos_of_critical hk hc hcritical
  unfold filledModeReflection
  rw [abs_div,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  rw [one_mul,abs_le]
  unfold filledModeDenominator
  rw [hcritical]
  have hsq : 1≤k^2 := by nlinarith only [hk,sq_nonneg (k-1)]
  have hprod : 0<c*k := mul_pos hc (by linarith)
  constructor <;> nlinarith only [hsq,hprod,sq_nonneg c]

end Steklov.Realization.Analytic
