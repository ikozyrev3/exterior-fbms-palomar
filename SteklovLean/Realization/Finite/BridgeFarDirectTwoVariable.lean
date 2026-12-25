module

public import SteklovLean.Realization.Finite.BridgeDirectRadius
public import SteklovLean.Realization.Finite.BridgeDirectTwoVariable
public import SteklovLean.Realization.Finite.BridgeFarAngularTail
public import SteklovLean.Realization.Finite.BridgeFarRadialTaylorSum

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The actual two-variable direct Green Taylor remainder has a common
far-height factor, including the coordinate axes and the pole. -/
theorem green_direct_series_taylor_far_two_variable (a s t φ : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) (hrsmall : |t-s| ≤ 1) (hφsmall : |φ| ≤ 1) :
    |greenDirectSeries s (t,φ) - greenDirectSeries s (s,0) -
      fderiv ℝ (greenDirectSeries s) (s,0) (t-s,φ)| ≤
      ((12*Real.exp (-2*a)*|t-s|^2) * (1 + Real.log (2 / |t-s|)) + 28*Real.exp (-2*a)*|t-s|^2) +
      ((4*Real.exp (-2*a)*φ^2) * (1 + Real.log (2 / |φ|)) + 16*Real.exp (-2*a)*φ^2) := by
  have hlinear : fderiv ℝ (greenDirectSeries s) (s,0) (t-s,φ) =
      (∑' k : ℕ, greenDirectDerivative (k+2) s s) * (t-s) := by
    rw [radial_derivative_series_at_pole, (greenDirectSeries_hasFDerivAt_pole s).fderiv]
    simp
  rw [hlinear]
  by_cases hr : t = s
  · subst t
    by_cases ha : φ = 0
    · subst φ
      simp
    · have hφpos : 0 < |φ| := abs_pos.mpr ha
      simpa using far_angular_series_quadratic_log a s s φ hs hs hφpos hφsmall
  · have hrpos : 0 < |t-s| := abs_pos.mpr (sub_ne_zero.mpr hr)
    by_cases ha : φ = 0
    · subst φ
      simpa using green_direct_series_radial_far_quadratic_log a t s ht hs hrpos hrsmall
    · have hφpos : 0 < |φ| := abs_pos.mpr ha
      have hrad := green_direct_series_radial_far_quadratic_log a t s ht hs hrpos hrsmall
      have hang := far_angular_series_quadratic_log a s t φ ht hs hφpos hφsmall
      have he : greenDirectSeries s (t,φ) - greenDirectSeries s (s,0) -
          (∑' k : ℕ, greenDirectDerivative (k+2) s s) * (t-s) =
          (greenDirectSeries s (t,0) - greenDirectSeries s (s,0) -
            (∑' k : ℕ, greenDirectDerivative (k+2) s s) * (t-s)) +
          (greenDirectSeries s (t,φ)-greenDirectSeries s (t,0)) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add hrad hang)

/-- A single-radius version of the far-height Taylor estimate, with an
explicit constant independent of both source and target heights. -/
theorem green_direct_series_taylor_far_radius (a s t φ R : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) (hr : |t-s| ≤ R) (ha : |φ| ≤ R) (hR : R ≤ 1) :
    |greenDirectSeries s (t,φ) - greenDirectSeries s (s,0) -
      fderiv ℝ (greenDirectSeries s) (s,0) (t-s,φ)| ≤
      40 * Real.exp (-2*a) * R^2 * (2 + Real.log (2/R)) := by
  have hRp : 0 ≤ R := le_trans (abs_nonneg _) hr
  have hlog : 0 ≤ Real.log (2/R) := by
    by_cases hR0 : R = 0
    · rw [hR0]; norm_num
    · apply Real.log_nonneg
      apply (le_div_iff₀ (lt_of_le_of_ne hRp (Ne.symm hR0))).2
      linarith
  have h1 := quadratic_log_coordinate_le_radius |t-s| R (abs_nonneg _) hr hR
  have h2 := quadratic_log_coordinate_le_radius |φ| R (abs_nonneg _) ha hR
  have hs1 : |t-s|^2 ≤ R^2 := (sq_le_sq₀ (abs_nonneg _) hRp).2 hr
  have hs2 : |φ|^2 ≤ R^2 := (sq_le_sq₀ (abs_nonneg _) hRp).2 ha
  have h := green_direct_series_taylor_far_two_variable a s t φ ht hs (hr.trans hR) (ha.trans hR)
  rw [sq_abs] at h2 hs2
  have hE : 0 ≤ Real.exp (-2*a) := (Real.exp_pos _).le
  have h1' := mul_le_mul_of_nonneg_left h1 hE
  have h2' := mul_le_mul_of_nonneg_left h2 hE
  have hs1' := mul_le_mul_of_nonneg_left hs1 hE
  have hs2' := mul_le_mul_of_nonneg_left hs2 hE
  have hp := mul_nonneg hE (mul_nonneg (sq_nonneg R) hlog)
  nlinarith

/-- The full two-variable direct Green Taylor remainder has the critical
d^20 factor uniformly over bounded offsets, including the source itself. -/
theorem critical_direct_series_taylor_radius (M d x xp φ R : ℝ)
    (hd : 0 < d) (hdhalf : d ≤ 1/2)
    (hx : |x| ≤ M) (hxp : |xp| ≤ M)
    (hr : |x-xp| ≤ R) (ha : |φ| ≤ R) (hR : R ≤ 1) :
    let s := realizationCriticalHeight d + xp
    let t := realizationCriticalHeight d + x
    |greenDirectSeries s (t,φ) - greenDirectSeries s (s,0) -
      fderiv ℝ (greenDirectSeries s) (s,0) (t-s,φ)| ≤
      40 * Real.exp (2*M) * d^20 * R^2 * (2 + Real.log (2/R)) := by
  have hnonneg : 0 ≤ Real.artanh (realizationCriticalParameter d) :=
    Real.artanh_nonneg (le_trans (by norm_num) (realizationCriticalParameter_ge_half hdhalf))
  have htx : realizationCriticalHeight d - M ≤ realizationCriticalHeight d + x := by have hh := (abs_le.mp hx).1; linarith
  have hts : realizationCriticalHeight d - M ≤ realizationCriticalHeight d + xp := by have hh := (abs_le.mp hxp).1; linarith
  have he : Real.exp (-2 * (realizationCriticalHeight d - M)) ≤ Real.exp (2*M)*d^20 := by
    have he' : Real.exp (-2 * (realizationCriticalHeight d - M)) ≤
        Real.exp (-2 * (realizationCriticalHeight d + (-M) - Real.artanh (realizationCriticalParameter d))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [realizationCriticalHeight_exp_shift hd (-M)] at he'
    simpa [mul_comm] using he'
  have hRp : 0 ≤ R := le_trans (abs_nonneg _) hr
  have hlog : 0 ≤ Real.log (2/R) := by
    by_cases hR0 : R = 0
    · rw [hR0]; norm_num
    · apply Real.log_nonneg
      apply (le_div_iff₀ (lt_of_le_of_ne hRp (Ne.symm hR0))).2
      linarith
  have hf : 0 ≤ 40 * R^2 * (2+Real.log (2/R)) := by positivity
  have hh := green_direct_series_taylor_far_radius (realizationCriticalHeight d-M)
    (realizationCriticalHeight d+xp) (realizationCriticalHeight d+x) φ R htx hts (by simpa using hr) ha hR
  calc
    _ ≤ Real.exp (-2 * (realizationCriticalHeight d - M)) * (40*R^2*(2+Real.log (2/R))) := by nlinarith
    _ ≤ Real.exp (2*M)*d^20 * (40*R^2*(2+Real.log (2/R))) := mul_le_mul_of_nonneg_right he hf
    _ = _ := by ring

end SteklovLean.Realization.Finite.BridgeScale


