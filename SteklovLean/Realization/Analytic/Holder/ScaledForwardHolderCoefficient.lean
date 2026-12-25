module

public import Mathlib.Tactic

@[expose] public section

/-! The scale-sharp interpolation remainder cancels the inverse-radius
Holder loss, leaving a linear radius bound with explicit constants. -/
namespace Steklov.Realization.Analytic.Holder

theorem scaled_forward_holder_coefficient_bound {Q K S C N R h α : ℝ}
    (hR : 0<R) (hh : 0≤h) (hhR : h≤R/4) (hα : 0≤α)
    (hQ0 : 0≤Q) (hK : 0≤K) (hS0 : 0≤S)
    (hQ : Q≤16*K*S/R^α) (hS : S≤(C/R)*N) :
    Q*h^2*(2*h)^α≤K*C*R*N := by
  have hpow : (2*h)^α≤R^α := Real.rpow_le_rpow (by positivity) (by linarith) hα
  have hsq : h^2≤R^2/16 := by nlinarith
  have hb : h^2*(2*h)^α≤(R^2/16)*R^α :=
    mul_le_mul hsq hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
  calc
    _ = Q*(h^2*(2*h)^α) := by ring
    _ ≤ (16*K*S/R^α)*((R^2/16)*R^α) :=
      mul_le_mul hQ hb
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)) (by positivity)
    _ = K*S*R^2 := by
      field_simp [Real.rpow_pos_of_pos hR α]
      <;> ring
    _ ≤ K*((C/R)*N)*R^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ)≤K)) (sq_nonneg R)
    _ = _ := by field_simp

end Steklov.Realization.Analytic.Holder
