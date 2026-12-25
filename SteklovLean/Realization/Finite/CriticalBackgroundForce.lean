module

public import SteklovLean.Realization.Finite.CriticalBackgroundLimits

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- PRECISE uniform source error for the ACTUAL radial background gradient
with its essential 1/d normalization. No small-gradient estimate is assumed. -/
theorem upsilon_critical_normalized_derivative_uniform_source_rate {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M →
      |deriv (fun u : ℝ => upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+u)) x/d+1| ≤
        A*d*Real.log (1/d) := by
  obtain ⟨C0,hC0,hW0⟩ := one_sub_radialW_critical_allOrders_bound 0
  obtain ⟨C1,hC1,hW1⟩ := radialW_critical_positive_allOrders_bound 0
  refine ⟨(C0+(12+M)*C1)*Real.exp (2*M),by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,hlog]
      with d hd0 hdhalf hL
  intro x hx
  have hd : 0 < d := hd0
  have hd1 : d < 1 := by linarith
  have hpow20 : d^(20 : ℕ) ≤ d^(19 : ℕ) := by
    calc
      _ = d^(19 : ℕ)*d := by ring
      _ ≤ d^(19 : ℕ)*1 := mul_le_mul_of_nonneg_left hd1.le (pow_nonneg hd.le _)
      _ = _ := by ring
  have hpow19 : d^(19 : ℕ) ≤ d := by
    calc
      _ = d*d^(18 : ℕ) := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1.le) hd.le
      _ = _ := by ring
  have hw0 : |1-radialW (realizationCriticalHeight d+x)| ≤ C0*Real.exp (2*M)*d^(20 : ℕ) := by
    simpa only [iteratedDeriv_zero] using hW0 d M x hd hx
  have hw1 : |1-radialW (realizationCriticalHeight d+x)^2| ≤ C1*Real.exp (2*M)*d^(20 : ℕ) := by
    have hh := hW1 d M x hd hx
    simp only [Nat.zero_add,iteratedDeriv_one,deriv_comp_const_add,(radialW_derivative _).deriv] at hh
    exact hh
  have hc : |2*realizationCriticalParameter d| ≤ 2 := by
    have hp := realizationCriticalParameter_ge_half hdhalf.le
    have hlt := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,hd1⟩)).2
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*realizationCriticalParameter d)]
    linarith
  have hcoef : |2*realizationCriticalParameter d/d-(10*Real.log (1/d)+x)| ≤
      2/d+10*Real.log (1/d)+M := by
    have hcd : |2*realizationCriticalParameter d/d| ≤ 2/d := by
      rw [abs_div,abs_of_pos hd]
      exact div_le_div_of_nonneg_right hc hd.le
    have hxx := abs_add_le (10*Real.log (1/d)) x
    rw [abs_of_nonneg (by linarith : 0 ≤ 10*Real.log (1/d))] at hxx
    have hh := abs_sub (2*realizationCriticalParameter d/d) (10*Real.log (1/d)+x)
    linarith
  have hcoef0 : 0 ≤ 2/d+10*Real.log (1/d)+M := by positivity
  rw [upsilon_critical_normalized_derivative_error_eq hd hd1.le]
  calc
    _ ≤ C0*Real.exp (2*M)*d^(20 : ℕ)+
        (2/d+10*Real.log (1/d)+M)*(C1*Real.exp (2*M)*d^(20 : ℕ)) := by
      have hh := abs_add_le (1-radialW (realizationCriticalHeight d+x))
        ((2*realizationCriticalParameter d/d-(10*Real.log (1/d)+x))*(1-radialW (realizationCriticalHeight d+x)^2))
      rw [abs_mul] at hh
      have hm := mul_le_mul hcoef hw1 (abs_nonneg _) hcoef0
      linarith
    _ = C0*Real.exp (2*M)*d^(20 : ℕ)+2*C1*Real.exp (2*M)*d^(19 : ℕ)+
        (10*Real.log (1/d)+M)*C1*Real.exp (2*M)*d^(20 : ℕ) := by
      field_simp
      <;> ring
    _ ≤ C0*Real.exp (2*M)*d^(19 : ℕ)+2*C1*Real.exp (2*M)*d^(19 : ℕ)+
        (10*Real.log (1/d)+M)*C1*Real.exp (2*M)*d^(19 : ℕ) := by
      have ha := mul_le_mul_of_nonneg_left hpow20 (show 0 ≤ C0*Real.exp (2*M) by positivity)
      have hb := mul_le_mul_of_nonneg_left hpow20
        (show 0 ≤ (10*Real.log (1/d)+M)*C1*Real.exp (2*M) by positivity)
      linarith
    _ ≤ (C0+(12+M)*C1)*Real.exp (2*M)*Real.log (1/d)*d^(19 : ℕ) := by
      have hh := mul_nonneg (show 0 ≤ (C0+(2+M)*C1)*Real.exp (2*M)*d^(19 : ℕ) by positivity)
        (sub_nonneg.mpr hL)
      nlinarith
    _ ≤ (C0+(12+M)*C1)*Real.exp (2*M)*Real.log (1/d)*d :=
      mul_le_mul_of_nonneg_left hpow19 (by positivity)
    _ = _ := by ring


/-- EVERY actual offset derivative of the normalized ORIGINAL radial
background error: the genuine Leibniz formula keeps the affine source
factor and the original hyperbolic derivative, with no proposed jet field. -/
theorem upsilon_critical_normalized_derivative_allOrders_eq (m : ℕ)
    {d : ℝ} (hd : 0 < d) (hh : d ≤ 1) (x : ℝ) :
    iteratedDeriv m (fun u : ℝ =>
      deriv (fun z : ℝ => upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+z)) u/d+1) x =
      iteratedDeriv m (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)) x+
      ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)*
        iteratedDeriv k (fun u : ℝ => 2*realizationCriticalParameter d/d-(10*Real.log (1/d)+u)) x*
        iteratedDeriv (m-k) (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)^2) x := by
  have hw : ContDiff ℝ ∞ (fun u : ℝ => radialW (realizationCriticalHeight d+u)) :=
    radialW_contDiff.comp (contDiff_const.add contDiff_id)
  have ha : ContDiff ℝ ∞ (fun u : ℝ =>
      2*realizationCriticalParameter d/d-(10*Real.log (1/d)+u)) := by fun_prop
  have h1 : ContDiffAt ℝ m (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)) x :=
    (contDiff_const.sub hw).contDiffAt.of_le (by simp)
  have h2 : ContDiffAt ℝ m (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)^2) x :=
    (contDiff_const.sub (hw.pow 2)).contDiffAt.of_le (by simp)
  have hA := (ha.contDiffAt (x := x)).of_le (show (m : WithTop ℕ∞) ≤ ∞ by simp)
  have he : (fun u : ℝ => deriv (fun z : ℝ => upsilon (realizationCriticalParameter d)
      (realizationCriticalHeight d+z)) u/d+1) =
      (fun u : ℝ => (1-radialW (realizationCriticalHeight d+u))+
        (2*realizationCriticalParameter d/d-(10*Real.log (1/d)+u))*
          (1-radialW (realizationCriticalHeight d+u)^2)) :=
    funext (upsilon_critical_normalized_derivative_error_eq hd hh)
  rw [he,iteratedDeriv_fun_add h1 (hA.mul h2),iteratedDeriv_fun_mul hA h2]


end SteklovLean.Realization.Finite


