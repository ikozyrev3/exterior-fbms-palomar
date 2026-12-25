module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import SteklovLean.Realization.Finite.HyperbolicDecayJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology Asymptotics
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual critical parameter varies at rate O(d), with a uniform explicit
constant on the original small positive parameter range. -/
theorem realizationCriticalParameter_sub_zero_bound {d : ℝ} (hd : 0 ≤ d) (hh : d ≤ (1/2 : ℝ)) :
    |realizationCriticalParameter d-realizationCriticalParameter 0| ≤ d/2 := by
  have hc := realizationCriticalParameter_ge_half hh
  have hc0 := realizationCriticalParameter_ge_half (by norm_num : (0 : ℝ) ≤ 1/2)
  have hs : realizationCriticalParameter d^2 = (1-d)/2 := by
    unfold realizationCriticalParameter
    exact Real.sq_sqrt (by linarith)
  have hs0 : realizationCriticalParameter 0^2 = (1 : ℝ)/2 := by
    unfold realizationCriticalParameter
    norm_num [Real.sq_sqrt]
  have hle : realizationCriticalParameter d ≤ realizationCriticalParameter 0 := by nlinarith
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
  have hm := mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ realizationCriticalParameter 0+realizationCriticalParameter d-1 by linarith)
  nlinarith

/-- Actual exponential at T(d)+x is uniformly d^20 on bounded offsets;
the original artanh(c(d)) contribution is retained and proved nonnegative. -/
theorem realizationCriticalHeight_exp_uniform {d M x : ℝ} (hd : 0 < d) (hx : |x| ≤ M) :
    Real.exp (-2*(realizationCriticalHeight d+x)) ≤ Real.exp (2*M)*d^(20 : ℕ) := by
  have ht0 : 0 ≤ Real.artanh (realizationCriticalParameter d) := Real.artanh_nonneg (Real.sqrt_nonneg _)
  have hxb := (abs_le.mp hx).1
  calc
    _ ≤ Real.exp (-2*(realizationCriticalHeight d+x-Real.artanh (realizationCriticalParameter d))) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = d^(20 : ℕ)*Real.exp (-2*x) := realizationCriticalHeight_exp_shift hd x
    _ ≤ d^(20 : ℕ)*Real.exp (2*M) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hd.le _)
    _ = _ := by ring

/-- EVERY actual offset derivative of 1-w at the exact source moving height
has the original uniform d^20 rate, with explicit bounded-offset dependence. -/
theorem one_sub_radialW_critical_allOrders_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d M x : ℝ, 0 < d → |x| ≤ M →
      |iteratedDeriv m (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)) x| ≤
        C*Real.exp (2*M)*d^(20 : ℕ) := by
  obtain ⟨C,hC,hbound⟩ := one_sub_radialW_iteratedDeriv_exp_bound m
  refine ⟨C,hC,?_⟩
  intro d M x hd hx
  have he := congrFun (iteratedDeriv_comp_const_add m (fun t : ℝ => 1-radialW t)
    (realizationCriticalHeight d)) x
  rw [he]
  exact (hbound _).trans (by
    have h := mul_le_mul_of_nonneg_left (realizationCriticalHeight_exp_uniform hd hx) hC.le
    simpa only [mul_assoc] using h)

/-- EVERY positive-order genuine offset derivative of the ORIGINAL w has
that same exact source d^20 bound. -/
theorem radialW_critical_positive_allOrders_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d M x : ℝ, 0 < d → |x| ≤ M →
      |iteratedDeriv (m+1) (fun u : ℝ => radialW (realizationCriticalHeight d+u)) x| ≤
        C*Real.exp (2*M)*d^(20 : ℕ) := by
  obtain ⟨C,hC,hbound⟩ := radialW_iteratedDeriv_succ_exp_bound m
  refine ⟨C,hC,?_⟩
  intro d M x hd hx
  have he := congrFun (iteratedDeriv_comp_const_add (m+1) radialW (realizationCriticalHeight d)) x
  rw [he]
  exact (hbound _).trans (by
    have h := mul_le_mul_of_nonneg_left (realizationCriticalHeight_exp_uniform hd hx) hC.le
    simpa only [mul_assoc] using h)

/-- EXACT decomposition of the ORIGINAL background height error, with the
critical relation proved rather than assumed as an unrelated parameter. -/
theorem upsilon_critical_height_error_eq {d : ℝ} (hd : d ≤ 1) (x : ℝ) :
    upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+x)-2*realizationCriticalParameter 0 =
      d+2*(realizationCriticalParameter d-realizationCriticalParameter 0)*radialW (realizationCriticalHeight d+x)+
        2*realizationCriticalParameter 0*(radialW (realizationCriticalHeight d+x)-1)-
        d*(10*Real.log (1/d)+x)*radialW (realizationCriticalHeight d+x) := by
  unfold upsilon
  rw [realizationCriticalParameter_criticality hd]
  unfold realizationCriticalHeight
  ring

/-- EXACT normalized ORIGINAL radial background derivative, including the
1/d coefficient that is essential in the source force limit. -/
theorem upsilon_critical_normalized_derivative_error_eq {d : ℝ} (hd : 0 < d) (hh : d ≤ 1) (x : ℝ) :
    deriv (fun u : ℝ => upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+u)) x/d+1 =
      1-radialW (realizationCriticalHeight d+x)+
        (2*realizationCriticalParameter d/d-(10*Real.log (1/d)+x))*
          (1-radialW (realizationCriticalHeight d+x)^2) := by
  rw [deriv_comp_const_add,(upsilon_derivative _ _).deriv,realizationCriticalParameter_criticality hh]
  unfold realizationCriticalHeight
  field_simp
  <;> ring

/-- ORIGINAL background-height term has the PRECISE source uniform
O(d log(1/d)) rate, on EVERY fixed bounded offset interval. -/
theorem upsilon_critical_height_uniform_source_rate {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M →
      |upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+x)-
        2*realizationCriticalParameter 0| ≤ A*d*Real.log (1/d) := by
  obtain ⟨C,hC,hW⟩ := one_sub_radialW_critical_allOrders_bound 0
  refine ⟨12+M+2*C*Real.exp (2*M),by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,hlog]
      with d hd0 hdhalf hL
  intro x hx
  have hd : 0 < d := hd0
  have hd1 : d ≤ 1 := by linarith
  have hpow : d^(20 : ℕ) ≤ d := by
    calc
      _ = d*d^(19 : ℕ) := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1) hd.le
      _ = d := by ring
  have hw := radialW_abs_le_one (realizationCriticalHeight d+x)
  have herr : |radialW (realizationCriticalHeight d+x)-1| ≤ C*Real.exp (2*M)*d^(20 : ℕ) := by
    simpa only [iteratedDeriv_zero,abs_sub_comm] using hW d M x hd hx
  have hc0b : |2*realizationCriticalParameter 0| ≤ 2 := by
    have hc0 := realizationCriticalParameter_ge_half (by norm_num : (0 : ℝ) ≤ 1/2)
    have hs0 : realizationCriticalParameter 0^2 = (1 : ℝ)/2 := by
      unfold realizationCriticalParameter
      norm_num [Real.sq_sqrt]
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*realizationCriticalParameter 0)]
    nlinarith
  have hA : |2*(realizationCriticalParameter d-realizationCriticalParameter 0)*
      radialW (realizationCriticalHeight d+x)| ≤ d := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hh := mul_le_mul (realizationCriticalParameter_sub_zero_bound hd.le hdhalf.le) hw
      (abs_nonneg _) (by linarith : (0 : ℝ) ≤ d/2)
    nlinarith
  have hB : |2*realizationCriticalParameter 0*(radialW (realizationCriticalHeight d+x)-1)| ≤
      2*(C*Real.exp (2*M)*d^(20 : ℕ)) := by
    rw [abs_mul]
    exact mul_le_mul hc0b herr (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hLX : |10*Real.log (1/d)+x| ≤ 10*Real.log (1/d)+M := by
    have hh := abs_add_le (10*Real.log (1/d)) x
    rw [abs_of_nonneg (by linarith : 0 ≤ 10*Real.log (1/d))] at hh
    linarith
  have hD : |d*(10*Real.log (1/d)+x)*radialW (realizationCriticalHeight d+x)| ≤
      d*(10*Real.log (1/d)+M) := by
    rw [abs_mul,abs_mul,abs_of_pos hd]
    have hh := mul_le_mul hLX hw (abs_nonneg _) (by linarith : 0 ≤ 10*Real.log (1/d)+M)
    nlinarith [mul_le_mul_of_nonneg_left hh hd.le]
  have hpowB : 2*(C*Real.exp (2*M)*d^(20 : ℕ)) ≤ 2*(C*Real.exp (2*M)*d) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)
  have hsum : |upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+x)-
      2*realizationCriticalParameter 0| ≤
      d+d+2*(C*Real.exp (2*M)*d)+d*(10*Real.log (1/d)+M) := by
    rw [upsilon_critical_height_error_eq hd1]
    have h1 := abs_add_le d (2*(realizationCriticalParameter d-realizationCriticalParameter 0)*
      radialW (realizationCriticalHeight d+x))
    have h2 := abs_add_le (d+2*(realizationCriticalParameter d-realizationCriticalParameter 0)*
      radialW (realizationCriticalHeight d+x))
      (2*realizationCriticalParameter 0*(radialW (realizationCriticalHeight d+x)-1))
    have h3 := abs_sub (d+2*(realizationCriticalParameter d-realizationCriticalParameter 0)*
      radialW (realizationCriticalHeight d+x)+2*realizationCriticalParameter 0*
        (radialW (realizationCriticalHeight d+x)-1))
      (d*(10*Real.log (1/d)+x)*radialW (realizationCriticalHeight d+x))
    rw [abs_of_pos hd] at h1
    linarith
  apply hsum.trans
  have hh := mul_nonneg (show 0 ≤ (2+M+2*C*Real.exp (2*M))*d by positivity)
    (sub_nonneg.mpr hL)
  nlinarith

/-- The PRECISE source error scale tends to zero on the original d>0
approach; the logarithmic factor is retained, not replaced by a power. -/
theorem realizationCriticalErrorScale_tendsto_zero :
    Tendsto (fun d : ℝ => d*Real.log (1/d)) (𝓝[>] 0) (𝓝 0) := by
  have hh := (tendsto_log_mul_rpow_nhdsGT_zero (r := (1 : ℝ)) (by norm_num)).neg
  convert! hh using 1
  · funext d
    rw [one_div,Real.log_inv,Real.rpow_one]
    ring
  · simp


end SteklovLean.Realization.Finite


