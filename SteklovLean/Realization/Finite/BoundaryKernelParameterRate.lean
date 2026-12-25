module

public import SteklovLean.Realization.Finite.BoundaryKernelSmoothLimit
public import SteklovLean.Realization.Finite.CriticalBackgroundLimits

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- An integrable radial majorant for the ACTUAL index derivative of r^a.
The original exponent may be negative; the logarithmic derivative is retained. -/
theorem boundaryRadialWeight_index_derivative_bound {r a : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (ha : -(1/4 : ℝ) ≤ a) :
    |r^a*Real.log r| ≤ 4*r^(-(1/2 : ℝ)) := by
  have hlog := (Real.abs_log_mul_self_rpow_lt r (1/4 : ℝ) hr hr1 (by norm_num)).le
  norm_num at hlog
  have hlog' : |Real.log r*r^(1/4 : ℝ)| ≤ 4 := by simpa only [abs_mul] using hlog
  have hp : r^(a-(1/4 : ℝ)) ≤ r^(-(1/2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have he : r^a*Real.log r = (Real.log r*r^(1/4 : ℝ))*r^(a-(1/4 : ℝ)) := by
    rw [mul_assoc,← Real.rpow_add hr,show (1/4 : ℝ)+(a-1/4)=a by ring]
    ring
  rw [he,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr _)]
  exact mul_le_mul hlog' hp (Real.rpow_pos_of_pos hr _).le (by norm_num)

/-- Quantitative variation of the ORIGINAL radial weight in its index,
with one integrable majorant uniform over the full lower-bounded index range. -/
theorem boundaryRadialWeight_index_lipschitz {r a b : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (ha : -(1/4 : ℝ) ≤ a) (hb : -(1/4 : ℝ) ≤ b) :
    |r^a-r^b| ≤ (4*r^(-(1/2 : ℝ)))*|a-b| := by
  have hd : ∀ t ∈ Ici (-(1/4 : ℝ)), HasDerivWithinAt (fun u : ℝ => r^u)
      (r^t*Real.log r) (Ici (-(1/4 : ℝ))) t := by
    intro t _
    exact (Real.hasStrictDerivAt_const_rpow hr t).hasDerivAt.hasDerivWithinAt
  have hbound : ∀ t ∈ Ici (-(1/4 : ℝ)), ‖r^t*Real.log r‖ ≤ 4*r^(-(1/2 : ℝ)) := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact boundaryRadialWeight_index_derivative_bound hr hr1 ht
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Ici _) hb ha

/-- Every ORIGINAL angular kernel jet is uniformly Lipschitz in its index
on compact punctured angular sets. The domination comes from actual radial
resolvent jets and the proved integrable radial-weight estimate. -/
theorem boundaryShiftKernel_angular_jet_index_lipschitz (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, -(1/4 : ℝ) ≤ a → -(1/4 : ℝ) ≤ b →
      ∀ theta ∈ K, |iteratedDeriv n (boundaryShiftKernel a) theta-
        iteratedDeriv n (boundaryShiftKernel b) theta| ≤ C*|a-b| := by
  have hdom : Icc (0 : ℝ) 1 ×ˢ K ⊆ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2*Real.pi) := by
    intro p hp
    exact ⟨hp.1,hsub hp.2⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).bddAbove_image
    ((boundaryResolventAngularJet_continuousOn n).mono hdom).norm
  refine ⟨8*(max M 0+1),by positivity,?_⟩
  intro a b ha hb theta ht
  have htheta := hsub ht
  have hJ : ContinuousOn (fun r : ℝ => boundaryResolventAngularJet n (r,theta)) (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (boundaryResolventAngularJet_continuousOn n).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr,htheta⟩)
  have hia := (boundaryKernel_radial_moment (show -1 < a by linarith)).1.neg.mul_continuousOn hJ
  have hib := (boundaryKernel_radial_moment (show -1 < b by linarith)).1.neg.mul_continuousOn hJ
  simp only [Pi.neg_apply] at hia hib
  have hmoment := boundaryKernel_radial_moment (by norm_num : (-1 : ℝ) < -(1/2 : ℝ))
  rw [boundaryShiftKernel_iteratedDeriv_eq_integral n (by linarith) htheta.1 htheta.2,
    boundaryShiftKernel_iteratedDeriv_eq_integral n (by linarith) htheta.1 htheta.2]
  unfold boundaryKernelAngularIntegral
  rw [← intervalIntegral.integral_sub hia hib]
  have he := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1) (by norm_num)
    (f := fun r : ℝ => -(r^a)*boundaryResolventAngularJet n (r,theta)-
      (-(r^b)*boundaryResolventAngularJet n (r,theta)))
    (g := fun r : ℝ => (4*max M 0*|a-b|)*r^(-(1/2 : ℝ)))
    (Filter.Eventually.of_forall (fun r hr => ?_)) (hmoment.1.const_mul _)
  · rw [intervalIntegral.integral_const_mul,hmoment.2] at he
    rw [Real.norm_eq_abs] at he
    norm_num at he
    simp only [neg_mul,sub_neg_eq_add]
    have hab : 0 ≤ |a-b| := abs_nonneg _
    nlinarith
  · have hpow := boundaryRadialWeight_index_lipschitz hr.1 hr.2 ha hb
    have hres : |boundaryResolventAngularJet n (r,theta)| ≤ max M 0 := by
      have hh := hM (mem_image_of_mem (fun p : ℝ × ℝ => ‖boundaryResolventAngularJet n p‖)
        (show (r,theta) ∈ Icc (0 : ℝ) 1 ×ˢ K from ⟨⟨hr.1.le,hr.2⟩,ht⟩))
      simpa only [Real.norm_eq_abs] using hh.trans (le_max_left _ _)
    rw [show -(r^a)*boundaryResolventAngularJet n (r,theta)-
        (-(r^b)*boundaryResolventAngularJet n (r,theta)) =
        -(r^a-r^b)*boundaryResolventAngularJet n (r,theta) by ring]
    simp only [Real.norm_eq_abs,abs_mul,abs_neg]
    have hpos : 0 ≤ 4*r^(-(1/2 : ℝ))*|a-b| :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hr.1 _).le) (abs_nonneg _)
    have hh := mul_le_mul hpow hres (abs_nonneg _) hpos
    convert! hh using 1 <;> ring

/-- BOTH literal critical boundary-kernel indices vary linearly in d,
including the genuinely negative lower index. -/
theorem criticalBoundaryKernel_indices_linear_rate {d : ℝ} (hd : 0 ≤ d) (hh : d ≤ (1/2 : ℝ)) :
    |realizationCriticalParameter d-Real.sqrt (1-realizationCriticalParameter d^2)| ≤ d ∧
    |realizationCriticalParameter d+Real.sqrt (1-realizationCriticalParameter d^2)-Real.sqrt 2| ≤ d := by
  have hc := realizationCriticalParameter_sub_zero_bound hd hh
  have hc0 := realizationCriticalParameter_ge_half (by norm_num : (0 : ℝ) ≤ 1/2)
  have hsq : realizationCriticalParameter d^2 = (1-d)/2 := by
    unfold realizationCriticalParameter
    exact Real.sq_sqrt (by linarith)
  have hs0 : realizationCriticalParameter 0^2 = (1 : ℝ)/2 := by
    unfold realizationCriticalParameter
    norm_num [Real.sq_sqrt]
  have hq := Real.sqrt_nonneg (1-realizationCriticalParameter d^2)
  have hq2 : Real.sqrt (1-realizationCriticalParameter d^2)^2 = 1-realizationCriticalParameter d^2 :=
    Real.sq_sqrt (by nlinarith)
  have hge : realizationCriticalParameter 0 ≤ Real.sqrt (1-realizationCriticalParameter d^2) := by nlinarith
  have hb : |Real.sqrt (1-realizationCriticalParameter d^2)-realizationCriticalParameter 0| ≤ d/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hp := mul_nonneg (sub_nonneg.mpr hge)
      (show 0 ≤ Real.sqrt (1-realizationCriticalParameter d^2)+realizationCriticalParameter 0-1 by linarith)
    nlinarith
  have hzero : 2*realizationCriticalParameter 0 = Real.sqrt 2 := by
    linarith [realizationCriticalParameter_zero_indices.1,realizationCriticalParameter_zero_indices.2]
  constructor
  · have he : realizationCriticalParameter d-Real.sqrt (1-realizationCriticalParameter d^2) =
        (realizationCriticalParameter d-realizationCriticalParameter 0)-
          (Real.sqrt (1-realizationCriticalParameter d^2)-realizationCriticalParameter 0) := by ring
    rw [he]
    have ht := abs_sub (realizationCriticalParameter d-realizationCriticalParameter 0)
      (Real.sqrt (1-realizationCriticalParameter d^2)-realizationCriticalParameter 0)
    linarith
  · have he : realizationCriticalParameter d+Real.sqrt (1-realizationCriticalParameter d^2)-Real.sqrt 2 =
        (realizationCriticalParameter d-realizationCriticalParameter 0)+
          (Real.sqrt (1-realizationCriticalParameter d^2)-realizationCriticalParameter 0) := by rw [← hzero]; ring
    rw [he]
    have ht := abs_add_le (realizationCriticalParameter d-realizationCriticalParameter 0)
      (Real.sqrt (1-realizationCriticalParameter d^2)-realizationCriticalParameter 0)
    linarith

/-- EVERY actual angular jet of the ORIGINAL UNscaled centered boundary
kernel has a quantitative O(d) error from its literal K_* jet. -/
theorem boundaryArticleKernel_centered_allOrders_linear_rate (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ theta ∈ K,
      |iteratedDeriv n (fun t => boundaryArticleKernel (realizationCriticalParameter d) t-
        realizationCriticalParameter d/(2*d)) theta-iteratedDeriv n boundaryStarKernel theta| ≤ C*d := by
  obtain ⟨C,hC,hbound⟩ := boundaryShiftKernel_angular_jet_index_lipschitz n hK hsub
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds]
      with d hdpos hdquarter
  intro theta ht
  have hd : 0 < d := hdpos
  have hindices := criticalBoundaryKernel_indices_linear_rate hd.le (by linarith)
  let am := realizationCriticalParameter d-Real.sqrt (1-realizationCriticalParameter d^2)
  let ap := realizationCriticalParameter d+Real.sqrt (1-realizationCriticalParameter d^2)
  have ham : -(1/4 : ℝ) ≤ am := by dsimp [am]; linarith [neg_le_abs (realizationCriticalParameter d-Real.sqrt (1-realizationCriticalParameter d^2))]
  have hap : -(1/4 : ℝ) ≤ ap := by
    dsimp [ap]
    linarith [Real.sqrt_nonneg (1-realizationCriticalParameter d^2),Real.sqrt_nonneg ((1-d)/2)]
  have hm := hbound am 0 ham (by norm_num) theta ht
  have hp := hbound ap (Real.sqrt 2) hap (by linarith [Real.sqrt_nonneg (2 : ℝ)]) theta ht
  simp only [sub_zero] at hm
  have hm' : |iteratedDeriv n (boundaryShiftKernel am) theta-iteratedDeriv n (boundaryShiftKernel 0) theta| ≤ C*d :=
    hm.trans (mul_le_mul_of_nonneg_left hindices.1 hC.le)
  have hp' : |iteratedDeriv n (boundaryShiftKernel ap) theta-iteratedDeriv n (boundaryShiftKernel (Real.sqrt 2)) theta| ≤ C*d :=
    hp.trans (mul_le_mul_of_nonneg_left hindices.2 hC.le)
  rw [boundaryArticleKernel_centered_iteratedDeriv n ⟨hd,by linarith⟩ (hsub ht).1 (hsub ht).2,
    boundaryStarKernel_iteratedDeriv n (hsub ht).1 (hsub ht).2]
  change |(1/2 : ℝ)*(_+_)-(1/2 : ℝ)*(_+_)| ≤ _
  have he : (1/2 : ℝ)*(iteratedDeriv n (boundaryShiftKernel am) theta+
      iteratedDeriv n (boundaryShiftKernel ap) theta)-
      (1/2 : ℝ)*(iteratedDeriv n (boundaryShiftKernel 0) theta+
        iteratedDeriv n (boundaryShiftKernel (Real.sqrt 2)) theta) =
      (1/2 : ℝ)*((iteratedDeriv n (boundaryShiftKernel am) theta-iteratedDeriv n (boundaryShiftKernel 0) theta)+
        (iteratedDeriv n (boundaryShiftKernel ap) theta-iteratedDeriv n (boundaryShiftKernel (Real.sqrt 2)) theta)) := by ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have ha := abs_add_le
    (iteratedDeriv n (boundaryShiftKernel am) theta-iteratedDeriv n (boundaryShiftKernel 0) theta)
    (iteratedDeriv n (boundaryShiftKernel ap) theta-iteratedDeriv n (boundaryShiftKernel (Real.sqrt 2)) theta)
  linarith

/-- In particular the ORIGINAL UNscaled boundary-force kernel derivative
converges at O(d), with no differentiated divergent zero mode remaining. -/
theorem boundaryArticleKernel_deriv_linear_rate
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ theta ∈ K,
      |deriv (boundaryArticleKernel (realizationCriticalParameter d)) theta-
        deriv boundaryStarKernel theta| ≤ C*d := by
  obtain ⟨C,hC,hbound⟩ := boundaryArticleKernel_centered_allOrders_linear_rate 1 hK hsub
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro theta ht
  simpa only [iteratedDeriv_one,deriv_sub_const] using hd theta ht

end SteklovLean.Realization.Finite


