module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBounds

@[expose] public section

/-! # Quantitative boundary-layer bounds for the genuine positive Poisson kernel -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_a0690ef6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circlePoissonKernel_le_boundary_scale {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2 * Real.pi)) :
    circlePoissonKernel r θ ≤ 2/(1-r) := by
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  have hD := circlePoissonDenominator_pos hr0 hr1 θ
  have hden : (1-r)^2 ≤ circlePoissonDenominator r θ := by
    rw [circlePoissonDenominator_chord]
    exact le_add_of_nonneg_right (mul_nonneg hr0 (sq_nonneg _))
  have hn : 1-r^2 ≤ 2*(1-r) := by nlinarith [sq_nonneg (1-r)]
  rw [circlePoissonKernel_rational]
  calc
    _ ≤ (2*(1-r))/circlePoissonDenominator r θ := div_le_div_of_nonneg_right hn hD.le
    _ ≤ (2*(1-r))/(1-r)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 2/(1-r) := by field_simp

theorem circlePoissonKernel_le_chord_boundary_scale {r : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) (θ : AddCircle (2 * Real.pi))
    (hθ : (fourier 1 θ : ℂ) ≠ 1) :
    circlePoissonKernel r θ ≤ 4*(1-r)/‖(fourier 1 θ : ℂ)-1‖^2 := by
  have hr : 0 ≤ r := by linarith
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  have hD := circlePoissonDenominator_pos hr hr1 θ
  have hd : 0 < ‖(fourier 1 θ : ℂ)-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hθ)
  have hden : ‖(fourier 1 θ : ℂ)-1‖^2/2 ≤ circlePoissonDenominator r θ := by
    rw [circlePoissonDenominator_chord]
    nlinarith [sq_nonneg (1-r), mul_nonneg (sub_nonneg.mpr hr0) (sq_nonneg ‖(fourier 1 θ : ℂ)-1‖)]
  have hn : 1-r^2 ≤ 2*(1-r) := by nlinarith [sq_nonneg (1-r)]
  rw [circlePoissonKernel_rational]
  calc
    _ ≤ (2*(1-r))/circlePoissonDenominator r θ := div_le_div_of_nonneg_right hn hD.le
    _ ≤ (2*(1-r))/(‖(fourier 1 θ : ℂ)-1‖^2/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring

/-- The genuine principal-coordinate tail estimate. The factor (1-r)
is retained, which is essential for the full alpha boundary rate. -/
theorem circlePoissonKernel_coe_le_boundary_tail {r x : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) (hx : |x| ≤ Real.pi) (hx0 : x ≠ 0) :
    circlePoissonKernel r (x : AddCircle (2 * Real.pi)) ≤ Real.pi^2*(1-r)/|x|^2 := by
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  have hc := unitCircle_chord_lower_bound hx
  have hd : 0 < ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖ :=
    lt_of_lt_of_le (mul_pos (by positivity) hxpos) hc
  have he := circlePoissonKernel_le_chord_boundary_scale hr0 hr1
    (x : AddCircle (2 * Real.pi)) (sub_ne_zero.mp (norm_pos_iff.mp hd))
  apply he.trans
  have hsq : ((2/Real.pi)*|x|)^2 ≤ ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖^2 :=
    sq_le_sq₀ (by positivity) hd.le |>.mpr hc
  apply (div_le_div_iff₀ (by positivity : 0 < ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖^2)
    (by positivity : 0 < |x|^2)).mpr
  have hp : 4*|x|^2 ≤ Real.pi^2 * ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖^2 := by
    have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi)
    field_simp at h
    nlinarith
  have h := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hr1.le)
  nlinarith

end Steklov.Realization.Analytic.Holder
