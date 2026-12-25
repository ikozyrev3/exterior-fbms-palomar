module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonSmoothKernel
public import SteklovLean.Realization.Analytic.Holder.CircleUnitCharacterLipschitz

@[expose] public section

/-! # Radius-uniform differences of the genuine conjugate kernel
All separation hypotheses use the actual unit-character chord, so no
angular endpoint is treated as an artificial singularity.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_50e9cca2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_conjugate_kernel_sub_le_of_segment_chord {r δ a b : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    (hsep : ∀ x ∈ uIcc a b, δ ≤ ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖) :
    |circleConjugatePoissonKernel r (b : AddCircle (2 * Real.pi)) -
      circleConjugatePoissonKernel r (a : AddCircle (2 * Real.pi))| ≤
      (6 / δ^2) * |b-a| := by
  have hchar (x : ℝ) (hx : x ∈ uIcc a b) : (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) ≠ 1 :=
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hδ (hsep x hx)))
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivWithinAt (fun y : ℝ => circleConjugatePoissonKernel r (y : AddCircle (2 * Real.pi)))
        (r * circlePoissonRadialKernel r (x : AddCircle (2 * Real.pi))) (uIcc a b) x :=
    (hasDerivAt_conjugate_kernel_angle_of_chord hr x (hchar x hx)).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ uIcc a b) :
      ‖r * circlePoissonRadialKernel r (x : AddCircle (2 * Real.pi))‖ ≤ 6 / δ^2 := by
    have hs : δ^2 ≤ ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖^2 :=
      (sq_le_sq₀ hδ.le (norm_nonneg _)).mpr (hsep x hx)
    exact (abs_conjugate_angular_derivative_le_chord hr _ (hchar x hx)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hδ) hs)
  simpa only [Real.norm_eq_abs] using!
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc a b) (left_mem_uIcc) (right_mem_uIcc)

/-- The standard far-field smoothness bound for the actual conjugate
kernel, uniform over every positive radius including one. -/
theorem abs_conjugate_kernel_sub_le_chord {r a b : ℝ} (hr : 0 < r)
    (ha : (fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ) ≠ 1)
    (hsmall : |b-a| ≤ ‖(fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ)-1‖ / 2) :
    |circleConjugatePoissonKernel r (b : AddCircle (2 * Real.pi)) -
      circleConjugatePoissonKernel r (a : AddCircle (2 * Real.pi))| ≤
      24 * |b-a| / ‖(fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ)-1‖^2 := by
  have hd : 0 < ‖(fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ)-1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ha)
  have hsep (x : ℝ) (hx : x ∈ uIcc a b) :
      ‖(fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ)-1‖ / 2 ≤
        ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖ := by
    have hLip := abs_unit_circle_chord_sub_le a x
    have hpath := abs_sub_left_of_mem_uIcc hx
    have hlo := (abs_le.mp hLip).1
    linarith
  calc
    _ ≤ (6 / (‖(fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ)-1‖ / 2)^2) * |b-a| :=
      abs_conjugate_kernel_sub_le_of_segment_chord hr (by positivity) hsep
    _ = _ := by
      rw [div_pow, div_div_eq_mul_div]
      ring

end Steklov.Realization.Analytic.Holder
