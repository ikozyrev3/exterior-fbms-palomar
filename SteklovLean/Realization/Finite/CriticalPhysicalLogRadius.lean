module

public import SteklovLean.Realization.Finite.AnnulusNormalCurvature
public import SteklovLean.Realization.Finite.CriticalBackgroundLimits
public import SteklovLean.Realization.Finite.SelfForceCriticalLimit

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual physical radius, with its ORIGINAL neck scale retained exactly. -/
theorem annulusRadius_scaled_log_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    Real.log (2*annulusRadius c t) = Real.log (2*neckScale c)+Real.log (Real.cosh t) := by
  unfold annulusRadius
  rw [← mul_assoc,Real.log_mul (mul_ne_zero (by norm_num) (neckScale_pos hc hc1).ne') (Real.cosh_pos t).ne']

/-- Global growth estimate for the ORIGINAL hyperbolic logarithm. -/
theorem abs_log_cosh_le_abs (t : ℝ) : |Real.log (Real.cosh t)| ≤ |t| := by
  have h1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  have h2 : Real.exp (-t) ≤ Real.exp |t| := Real.exp_le_exp.mpr (neg_le_abs t)
  have hc : Real.cosh t ≤ Real.exp |t| := by rw [Real.cosh_eq]; linarith
  rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh t))]
  have hh := Real.log_le_log (Real.cosh_pos t) hc
  simpa only [Real.log_exp] using hh

/-- The physical logarithm has the ACTUAL radial derivative w, including
all original scale factors; none is replaced by a model conformal factor. -/
theorem annulusRadius_scaled_log_hasDerivAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (2*annulusRadius c s)) (radialW t) t := by
  have hh := ((annulusRadius_derivative c t).const_mul 2).log
    (mul_ne_zero (by norm_num) (annulusRadius_pos hc hc1 t).ne')
  convert! hh using 1
  unfold radialW annulusRadius
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(neckScale_pos hc hc1).ne']

/-- EVERY positive-order genuine moving-offset logarithmic radius jet. -/
theorem annulusRadius_scaled_log_iteratedDeriv_succ (m : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (T x : ℝ) :
    iteratedDeriv (m+1) (fun u : ℝ => Real.log (2*annulusRadius c (T+u))) x =
      iteratedDeriv m (fun u : ℝ => radialW (T+u)) x := by
  have he : deriv (fun u : ℝ => Real.log (2*annulusRadius c (T+u))) =
      (fun u : ℝ => radialW (T+u)) := by
    funext u
    convert! ((annulusRadius_scaled_log_hasDerivAt hc hc1 (T+u)).comp_const_add T u).deriv using 1
  rw [iteratedDeriv_succ',he]

/-- The actual physical scale logarithm is continuous at the source critical
parameter; its ORIGINAL nonzero neck scale is PROVED. -/
theorem criticalNeckScale_log_continuousAt_zero :
    ContinuousAt (fun d : ℝ => Real.log (2*neckScale (realizationCriticalParameter d))) 0 := by
  have hc0 := realizationCriticalParameter_ge_half (by norm_num : (0 : ℝ) ≤ 1/2)
  have hs : realizationCriticalParameter 0^2 = (1 : ℝ)/2 := by
    unfold realizationCriticalParameter
    norm_num [Real.sq_sqrt]
  have hp : 0 < realizationCriticalParameter 0 := by linarith
  have hq : realizationCriticalParameter 0 < 1 := by nlinarith
  have hn : 2*neckScale (realizationCriticalParameter 0) ≠ 0 :=
    mul_ne_zero (by norm_num) (neckScale_pos hp hq).ne'
  have hf : ContinuousAt (fun d : ℝ => 2*neckScale (realizationCriticalParameter d)) 0 := by
    unfold neckScale realizationCriticalParameter
    fun_prop
  exact hf.log hn

/-- BOTH original scale logarithm and cylinder base-height contributions
are bounded simultaneously by continuity, not assumed negligible. -/
theorem criticalPhysicalLogConstants_eventually_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      |Real.log (2*neckScale (realizationCriticalParameter d))|+
        |Real.artanh (realizationCriticalParameter d)| ≤ C := by
  let B := |Real.log (2*neckScale (realizationCriticalParameter 0))|+
    |Real.artanh (realizationCriticalParameter 0)|
  have hb : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hc := criticalNeckScale_log_continuousAt_zero.abs.add
    realizationCriticalParameter_artanh_continuousAt_zero.abs
  refine ⟨B+1,by linarith,?_⟩
  have he : Tendsto (fun d : ℝ => |Real.log (2*neckScale (realizationCriticalParameter d))|+
      |Real.artanh (realizationCriticalParameter d)|) (𝓝[>] 0) (𝓝 B) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  exact (he.eventually_lt_const (show B < B+1 by linarith)).mono (fun d hd => hd.le)

/-- PRECISE source d log(1/d) estimate for the ORIGINAL physical radius
logarithm, uniformly at all bounded offsets on the actual critical family. -/
theorem criticalPhysicalLogRadius_uniform_source_rate {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M →
      |d*Real.log (2*annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+x))| ≤
        A*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := criticalPhysicalLogConstants_eventually_bound
  refine ⟨C+M+10,by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,hlog]
      with d hb hd0 hdhalf hL
  intro x hx
  have hd : 0 < d := hd0
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
  have hT : |realizationCriticalHeight d+x| ≤
      |Real.artanh (realizationCriticalParameter d)|+10*Real.log (1/d)+M := by
    have h1 := abs_add_le (Real.artanh (realizationCriticalParameter d)) (10*Real.log (1/d))
    rw [abs_of_nonneg (by linarith : 0 ≤ 10*Real.log (1/d))] at h1
    have h2 := abs_add_le (realizationCriticalHeight d) x
    unfold realizationCriticalHeight at h2 ⊢
    linarith
  have hR : |Real.log (2*annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+x))| ≤
      C+10*Real.log (1/d)+M := by
    rw [annulusRadius_scaled_log_eq hc.1 hc.2]
    have h1 := abs_add_le (Real.log (2*neckScale (realizationCriticalParameter d)))
      (Real.log (Real.cosh (realizationCriticalHeight d+x)))
    linarith [abs_log_cosh_le_abs (realizationCriticalHeight d+x)]
  rw [abs_mul,abs_of_pos hd]
  apply (mul_le_mul_of_nonneg_left hR hd.le).trans
  have he := mul_nonneg (show 0 ≤ (C+M)*d by positivity) (sub_nonneg.mpr hL)
  nlinarith

/-- EVERY genuine offset derivative of the ORIGINAL scaled physical radius
logarithm has the PRECISE uniform source O(d log(1/d)) bound. -/
theorem criticalPhysicalLogRadius_allOrders_source_rate (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M →
      |iteratedDeriv m (fun u : ℝ => d*Real.log (2*annulusRadius (realizationCriticalParameter d)
        (realizationCriticalHeight d+u))) x| ≤ A*d*Real.log (1/d) := by
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  cases m with
  | zero => simpa only [iteratedDeriv_zero] using criticalPhysicalLogRadius_uniform_source_rate hM
  | succ m =>
    cases m with
    | zero =>
      refine ⟨1,by norm_num,?_⟩
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,hlog]
          with d hd0 hdhalf hL
      intro x hx
      have hd : 0 < d := hd0
      have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
      rw [iteratedDeriv_const_mul_field,annulusRadius_scaled_log_iteratedDeriv_succ 0 hc.1 hc.2,
        iteratedDeriv_zero,abs_mul,abs_of_pos hd]
      have hh := mul_le_mul_of_nonneg_left (radialW_abs_le_one (realizationCriticalHeight d+x)) hd.le
      nlinarith
    | succ n =>
      obtain ⟨C,hC,hW⟩ := radialW_critical_positive_allOrders_bound n
      refine ⟨C*Real.exp (2*M),by positivity,?_⟩
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,hlog]
          with d hd0 hdhalf hL
      intro x hx
      have hd : 0 < d := hd0
      have hd1 : d ≤ 1 := by linarith
      have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
      rw [iteratedDeriv_const_mul_field,annulusRadius_scaled_log_iteratedDeriv_succ (n+1) hc.1 hc.2,
        abs_mul,abs_of_pos hd]
      calc
        _ ≤ d*(C*Real.exp (2*M)*d^(20 : ℕ)) := mul_le_mul_of_nonneg_left (hW d M x hd hx) hd.le
        _ ≤ d*(C*Real.exp (2*M)*1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1) (by positivity)) hd.le
        _ ≤ _ := by
          have he := mul_nonneg (show 0 ≤ C*Real.exp (2*M)*d by positivity) (sub_nonneg.mpr hL)
          nlinarith


/-- Exact ORIGINAL weighted matching logarithm, retaining the physical
radius and the positive actual waist rather than a surrogate kernel. -/
theorem physicalMatchingLog_split {c omega : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hw : 0 < omega) (d t : ℝ) :
    d*omega*Real.log (2*annulusRadius c t/omega) =
      omega*(d*Real.log (2*annulusRadius c t))-d*(omega*Real.log omega) := by
  rw [Real.log_div (mul_ne_zero (by norm_num) (annulusRadius_pos hc hc1 t).ne') hw.ne']
  ring

/-- The ACTUAL full weighted logarithmic matching term is uniformly
O(d log(1/d)) on EVERY compact positive waist set and bounded offsets. -/
theorem criticalPhysicalMatchingLog_uniform_source_rate {M : ℝ} (hM : 0 ≤ M)
    {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ omega ∈ K, 0 < omega) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M → ∀ omega ∈ K,
      |d*omega*Real.log (2*annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+x)/omega)| ≤
        A*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := criticalPhysicalLogRadius_uniform_source_rate hM
  obtain ⟨B,hB⟩ := hK.bddAbove_image continuous_abs.continuousOn
  have hcont : ContinuousOn (fun omega : ℝ => omega*Real.log omega) K :=
    continuousOn_id.mul (continuousOn_id.log (fun omega hw => (hpos omega hw).ne'))
  obtain ⟨D,hD⟩ := hK.bddAbove_image hcont.abs
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hD0 : 0 ≤ max D 0 := le_max_right _ _
  refine ⟨max B 0*C+max D 0+1,by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,hlog]
      with d hb hd0 hdhalf hL
  intro x hx omega hw
  have hd : 0 < d := hd0
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
  have hbw : |omega| ≤ max B 0 := (hB (mem_image_of_mem abs hw)).trans (le_max_left _ _)
  have hdw : |omega*Real.log omega| ≤ max D 0 :=
    (hD (mem_image_of_mem (fun omega : ℝ => |omega*Real.log omega|) hw)).trans (le_max_left _ _)
  rw [physicalMatchingLog_split hc.1 hc.2 (hpos omega hw)]
  have he := abs_sub (omega*(d*Real.log (2*annulusRadius (realizationCriticalParameter d)
    (realizationCriticalHeight d+x)))) (d*(omega*Real.log omega))
  simp only [abs_mul,abs_of_pos hd] at he
  have h1 := mul_le_mul hbw (hb x hx) (abs_nonneg _) hB0
  have h2 := mul_le_mul_of_nonneg_left hdw hd.le
  have h3 := mul_nonneg (mul_nonneg hD0 hd.le) (sub_nonneg.mpr hL)
  have h4 : 0 ≤ d*Real.log (1/d) := by positivity
  simp only [abs_mul,abs_of_pos hd] at h1 h2
  nlinarith


end SteklovLean.Realization.Finite


