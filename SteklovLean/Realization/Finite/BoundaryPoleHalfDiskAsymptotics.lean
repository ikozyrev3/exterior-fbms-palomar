module

public import SteklovLean.Realization.Finite.BoundaryPoleCubicRadialRate
public import SteklovLean.Realization.Finite.BoundaryPoleHalfTailNeumannRemainder

@[expose] public section

noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- A quadratic logarithmic coordinate weight is controlled by the same
weight at any larger radius below one, including zero coordinates. -/
theorem quadratic_log_coordinate_le {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr1 : r ≤ 1) :
    (1+|Real.log x|)*x^2 ≤ 2*(1+|Real.log r|)*r^2 := by
  by_cases hx0 : x = 0
  · simp [hx0]
    positivity
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hr : 0 < r := hp.trans_le hxr
    have hx1 : x ≤ 1 := hxr.trans hr1
    have hlx : Real.log x ≤ 0 := Real.log_nonpos hp.le hx1
    have hlr : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
    have hratio : 0 < r/x := div_pos hr hp
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (ne_of_gt hr) (ne_of_gt hp)] at hlog
    rw [abs_of_nonpos hlx,abs_of_nonpos hlr]
    have hsq : x^2 ≤ r^2 := by nlinarith
    have he : x^2 * (r/x-1) = x*r-x^2 := by field_simp
    have hmul := mul_le_mul_of_nonneg_left hlog (sq_nonneg x)
    rw [he] at hmul
    have hxr2 : x*r ≤ r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxr) hr.le]
    have hlogmul := mul_le_mul_of_nonneg_left hsq (neg_nonneg.mpr hlr)
    nlinarith

/-- The full cubic series has a two-dimensional quadratic-logarithmic
remainder measured in the actual native product-space radius. -/
theorem boundaryPoleCubicSeries_halfDisk_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ w : ℝ × ℝ, 0 ≤ w.1 → ‖w‖ ≤ 1 →
        |boundaryPoleCubicSeries c w.1 w.2-boundaryPoleCubicSeries c 0 0-
          w.1*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k)| ≤
          C*(1+|Real.log ‖w‖|)*‖w‖^2 := by
  obtain ⟨K,hK,hbound⟩ := boundaryPoleCubicSeries_twoVariable_uniform_quadratic_log
  refine ⟨4*K,by positivity,?_⟩
  intro c hc hc1 w hw hw1
  have h1 : w.1 ≤ ‖w‖ := by
    have hh := norm_fst_le w
    rw [Real.norm_eq_abs,abs_of_nonneg hw] at hh
    exact hh
  have h2 : |w.2| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs] using norm_snd_le w
  have hhr := quadratic_log_coordinate_le hw h1 hw1
  have hφr := quadratic_log_coordinate_le (abs_nonneg w.2) h2 hw1
  rw [Real.log_abs,sq_abs] at hφr
  have h := hbound c w.1 w.2 hc hc1 hw (h1.trans hw1) (h2.trans hw1)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hhr hφr) hK.le]

/-- The literal half-tail is uniformly linear in the native radius. -/
theorem boundaryPoleNativeHalfTail_linear_bound (w : ℝ × ℝ) :
    |boundaryPoleNativeHalfTail 1 w| ≤ (1+Real.pi)*‖w‖ := by
  have hw1 : |w.1| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le w
  have hw2 : |w.2| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le w
  have ha : |Real.arctan (w.1/w.2)| ≤ Real.pi/2 := by
    rw [abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  have hs : |(if 0 < w.2 then (1:ℝ) else -1)*Real.pi/2| ≤ Real.pi/2 := by
    by_cases hp : 0 < w.2 <;> simp [hp,abs_div,abs_of_pos Real.pi_pos]
  have ht : |(if 0 < w.2 then (1:ℝ) else -1)*Real.pi/2-Real.arctan (w.1/w.2)| ≤ Real.pi := by
    have hh := abs_sub ((if 0 < w.2 then (1:ℝ) else -1)*Real.pi/2) (Real.arctan (w.1/w.2))
    linarith
  unfold boundaryPoleNativeHalfTail ArticleHalfCorrectionBoundary.edgeCorrection
  simp only [neg_one_mul,abs_neg]
  have htri := abs_add_le w.1 (w.2*((if 0 < w.2 then (1:ℝ) else -1)*Real.pi/2-Real.arctan (w.1/w.2)))
  rw [abs_mul] at htri
  nlinarith [mul_le_mul hw2 ht (abs_nonneg _) (norm_nonneg w)]


/-- On the small native disk the Euclidean logarithmic radius is no more
singular than the product norm. -/
theorem euclidean_log_radius_le_product {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1/2) :
    |Real.log (Real.sqrt (w.1^2+w.2^2))| ≤ |Real.log ‖w‖| := by
  by_cases hz : ‖w‖ = 0
  · have : w = 0 := norm_eq_zero.mp hz
    simp [this]
  · have hr : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have h1 : |w.1| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le w
    have h2 : |w.2| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le w
    have hs0 : 0 ≤ w.1^2+w.2^2 := by positivity
    have hs := Real.sq_sqrt hs0
    have hroot0 := Real.sqrt_nonneg (w.1^2+w.2^2)
    have hrootge : ‖w‖ ≤ Real.sqrt (w.1^2+w.2^2) := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      apply max_le <;> nlinarith [sq_abs w.1,sq_abs w.2,sq_nonneg w.1,sq_nonneg w.2]
    have hsq1 : w.1^2 ≤ ‖w‖^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg w.1) hr.le).2 h1
    have hsq2 : w.2^2 ≤ ‖w‖^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg w.2) hr.le).2 h2
    have hrootle : Real.sqrt (w.1^2+w.2^2) ≤ 1 := by
      nlinarith [sq_nonneg (‖w‖-1/2)]
    have hlogle := Real.log_le_log hr hrootge
    have hlogr : Real.log ‖w‖ ≤ 0 := Real.log_nonpos hr.le (by linarith)
    have hlogs : Real.log (Real.sqrt (w.1^2+w.2^2)) ≤ 0 :=
      Real.log_nonpos hroot0 hrootle
    rw [abs_of_nonpos hlogr,abs_of_nonpos hlogs]
    linarith


end SteklovLean.Realization.Finite


