module

public import SteklovLean.Realization.Analytic.Holder.ScaleInterpolation

@[expose] public section

/-! Geometric interpolation scales for cubic cutoff growth. The forcing
ratio is independent of the initial interpolation scale. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

theorem exists_schauder_iteration_scales {β T : ℝ} (hβ : 0<β) (hT : 0<T) :
    ∃ b s q : ℝ, 0<b ∧ b≤1/2 ∧ 0<s ∧ s≤1 ∧ 0<q ∧
      8*b^β≤1 ∧ T*s^β≤q ∧ q*(8/b^2)<1 ∧ q*8<1 := by
  obtain ⟨r,hr,hrpow⟩ := exists_pos_scale_rpow_lt hβ (by norm_num : (0 : ℝ)<1/16)
  let b : ℝ := min r (1/2)
  have hb : 0<b := lt_min hr (by norm_num)
  have hb1 : b≤1/2 := min_le_right _ _
  have hbp : 8*b^β≤1 := by
    have he := (Real.rpow_le_rpow hb.le (min_le_left r (1/2)) hβ.le).trans hrpow.le
    nlinarith only [he]
  let q : ℝ := b^2/16
  have hq : 0<q := by dsimp [q]; positivity
  have hforce : q*(8/b^2)<1 := by
    have he : q*(8/b^2)=1/2 := by dsimp [q]; field_simp; ring
    rw [he]
    norm_num
  have htail : q*8<1 := by dsimp [q]; nlinarith only [hb,hb1,sq_nonneg (b-1/2)]
  obtain ⟨u,hu,hupow⟩ := exists_pos_scale_rpow_lt hβ (div_pos hq hT)
  let s : ℝ := min u 1
  have hs : 0<s := lt_min hu (by norm_num)
  have hs1 : s≤1 := min_le_right _ _
  have hsp : T*s^β≤q := by
    have he := (Real.rpow_le_rpow hs.le (min_le_left u 1) hβ.le).trans_lt hupow
    have hm := mul_lt_mul_of_pos_left he hT
    have hc : T*(q/T)=q := by field_simp
    rw [hc] at hm
    exact hm.le
  exact ⟨b,s,q,hb,hb1,hs,hs1,hq,hbp,hsp,hforce,htail⟩

theorem schauder_geometric_remainder_coefficient {β T b s q : ℝ}
    (hT : 0≤T) (hb : 0≤b) (hs : 0≤s) (hsmall : 8*b^β≤1) (hinitial : T*s^β≤q)
    (n : ℕ) : T*8^n*(s*b^n)^β≤q := by
  have hpow : (8*b^β)^n≤1 := pow_le_one₀ (by positivity) hsmall
  calc
    T*8^n*(s*b^n)^β=(T*s^β)*(8*b^β)^n := by
      rw [Real.mul_rpow hs (pow_nonneg hb n),← Real.rpow_pow_comm hb β n,mul_pow]
      ring
    _ ≤ (T*s^β)*1 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ q := by simpa only [mul_one] using hinitial

theorem schauder_geometric_forcing_coefficient (s b : ℝ) (n : ℕ) :
    8^n/(s*b^n)^2=(1/s^2)*(8/b^2)^n := by
  have he : (s*b^n)^2=s^2*(b^2)^n := by
    rw [mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul]
  rw [he,div_pow]
  ring

end Steklov.Realization.Analytic.Holder
