module

public import SteklovLean.Realization.Analytic.VerticalPeriodizationContinuous

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! A fixed four-term formula on a fundamental strip and its unit
neighborhood, uniform for physical angular periods at least three. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Holder

theorem verticalPeriodization_int_shift (L : ℝ) (f : ℂ → ℝ) (z : ℂ) (n : ℤ) :
    verticalPeriodization L f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=verticalPeriodization L f z := by
  have he : ((((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=n • ((L : ℂ)*Complex.I) := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [he]
  exact (verticalPeriodization_periodic L f).zsmul n z

theorem exists_vertical_fundamental_strip_shift {L : ℝ} (hL : 0<L) (z : ℂ) :
    ∃ n : ℤ, 0≤(z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im ∧
      (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im≤L := by
  let m := Int.floor (z.im/L)
  have h0 : (m : ℝ)*L≤z.im := (le_div_iff₀ hL).mp (Int.floor_le _)
  have h1 : z.im<((m : ℝ)+1)*L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  refine ⟨-m,?_,?_⟩ <;> simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,Int.cast_neg]
  · linarith
  · linarith

theorem verticalPeriodization_strip_sum {L : ℝ} (hL : 3≤L) (f : ℂ → ℝ)
    (hf : ∀ z, 4≤‖z‖ → f z=0) (z : ℂ) (hz0 : -1≤z.im) (hz1 : z.im≤L+1) :
    verticalPeriodization L f z=∑ n∈Finset.Icc (-2:ℤ) 1,
      f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I) := by
  apply tsum_eq_sum
  intro n hn
  have hn' : n≤-3 ∨ 2≤n := by
    by_contra h
    apply hn
    simp only [Finset.mem_Icc]
    omega
  apply hf
  have he : (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im=z.im+(n : ℝ)*L := by simp
  have ha := Complex.abs_im_le_norm (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
  rw [he] at ha
  rcases hn' with hn'|hn'
  · have hr : (n : ℝ)≤-3 := by exact_mod_cast hn'
    have hm := mul_le_mul_of_nonneg_right hr (by linarith : 0≤L)
    have hb := neg_le_abs (z.im+(n : ℝ)*L)
    linarith
  · have hr : (2:ℝ)≤(n : ℝ) := by exact_mod_cast hn'
    have hm := mul_le_mul_of_nonneg_right hr (by linarith : 0≤L)
    have hb := le_abs_self (z.im+(n : ℝ)*L)
    linarith

theorem abs_verticalPeriodization_le {L M : ℝ} (hL : 3≤L) (f : ℂ → ℝ)
    (hf : ∀ z, 4≤‖z‖ → f z=0) (hM : ∀ z, |f z|≤M) (z : ℂ) :
    |verticalPeriodization L f z|≤4*M := by
  obtain ⟨n,hn0,hn1⟩ := exists_vertical_fundamental_strip_shift (by linarith : 0<L) z
  rw [← verticalPeriodization_int_shift L f z n,
    verticalPeriodization_strip_sum hL f hf _ (by linarith) (by linarith)]
  calc
    _ ≤ ∑ j∈Finset.Icc (-2:ℤ) 1,
        |f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I+
          (((j : ℝ)*L : ℝ) : ℂ)*Complex.I)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈Finset.Icc (-2:ℤ) 1, M := Finset.sum_le_sum (fun _ _ ↦ hM _)
    _ = 4*M := by norm_num [Finset.sum_const, Int.toNat]

end Steklov.Realization.Analytic
