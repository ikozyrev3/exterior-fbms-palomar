module

public import SteklovLean.Realization.Finite.BoundaryKernelSmoothLimit
public import SteklovLean.Realization.Finite.CriticalBackgroundLimits

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Compact uniform bounds for every genuine angular jet of the original
centered boundary kernel, deduced from its proved smooth limit. -/
theorem boundaryArticleKernel_centered_jets_eventually_bound (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t ∈ K,
      |iteratedDeriv n (fun u => boundaryArticleKernel (realizationCriticalParameter d) u-
        realizationCriticalParameter d/(2*d)) t| ≤ B := by
  have hc : ContinuousOn (fun t => |iteratedDeriv n boundaryStarKernel t|) K := by
    intro t ht
    have hm := (boundaryShiftKernel_iteratedDeriv_joint_continuousAt n
      (by norm_num : (-1 : ℝ) < 0) (hsub ht).1 (hsub ht).2).comp
      (f := fun u : ℝ => ((0 : ℝ),u)) (continuousAt_const.prodMk continuousAt_id)
    have hp := (boundaryShiftKernel_iteratedDeriv_joint_continuousAt n
      (show -1 < Real.sqrt 2 by linarith [Real.sqrt_nonneg (2 : ℝ)]) (hsub ht).1 (hsub ht).2).comp
      (f := fun u : ℝ => (Real.sqrt 2,u)) (continuousAt_const.prodMk continuousAt_id)
    have he : (fun u => iteratedDeriv n boundaryStarKernel u) =ᶠ[𝓝 t]
        (fun u => (1/2 : ℝ)*(iteratedDeriv n (boundaryShiftKernel 0) u+
          iteratedDeriv n (boundaryShiftKernel (Real.sqrt 2)) u)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hsub ht)] with u hu
      exact boundaryStarKernel_iteratedDeriv n hu.1 hu.2
    exact ((hm.add hp).const_mul (1/2 : ℝ)).congr he.symm |>.abs.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  refine ⟨max B 0+1,by positivity,?_⟩
  have he := (Metric.tendstoUniformlyOn_iff.mp
    (boundaryArticleKernel_critical_smooth_limit n hK hsub)) 1 (by norm_num)
  filter_upwards [he] with d hd
  intro t ht
  have hh := hd t ht
  rw [Real.dist_eq,abs_sub_comm] at hh
  have hb := hB (mem_image_of_mem _ ht)
  have ha := abs_add_le (iteratedDeriv n (fun u => boundaryArticleKernel (realizationCriticalParameter d) u-
    realizationCriticalParameter d/(2*d)) t-iteratedDeriv n boundaryStarKernel t)
    (iteratedDeriv n boundaryStarKernel t)
  simp only [sub_add_cancel] at ha
  linarith [le_max_left B 0]

/-- Every angular jet of the ORIGINAL scaled boundary kernel differs from
the literal height-limit constant by O(d), uniformly off the native pole. -/
theorem boundaryArticleKernel_scaled_allOrders_linear_rate (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t ∈ K,
      |iteratedDeriv n (fun u => d*boundaryArticleKernel (realizationCriticalParameter d) u-
        realizationCriticalParameter 0/2) t| ≤ A*d := by
  obtain ⟨B,hB,hbound⟩ := boundaryArticleKernel_centered_jets_eventually_bound n hK hsub
  refine ⟨B+1,by linarith,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hdpos hdhalf
  intro t ht
  have hd : 0 < d := hdpos
  have he : (fun u => d*boundaryArticleKernel (realizationCriticalParameter d) u-
      realizationCriticalParameter 0/2) = (fun u =>
      (realizationCriticalParameter d-realizationCriticalParameter 0)/2+
      d*(boundaryArticleKernel (realizationCriticalParameter d) u-realizationCriticalParameter d/(2*d))) := by
    funext u
    field_simp
    ring
  rw [he]
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero] at hb ⊢
    have hc := realizationCriticalParameter_sub_zero_bound hd.le hdhalf.le
    have ha := abs_add_le ((realizationCriticalParameter d-realizationCriticalParameter 0)/2)
      (d*(boundaryArticleKernel (realizationCriticalParameter d) t-realizationCriticalParameter d/(2*d)))
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_mul,abs_of_pos hd] at ha
    have hh := mul_le_mul_of_nonneg_left (hb t ht) hd.le
    nlinarith
  | succ n =>
    rw [iteratedDeriv_const_add (by omega : 0 < n+1),iteratedDeriv_const_mul_field,abs_mul,abs_of_pos hd]
    have hh := mul_le_mul_of_nonneg_left (hb t ht) hd.le
    nlinarith


end SteklovLean.Realization.Finite


