module

public import SteklovLean.Realization.Finite.BoundaryKernelAngularJets
public import SteklovLean.Realization.Finite.BoundaryKernelParameterLimit

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual iterated derivatives of an average of the ORIGINAL conditional
kernels; the required smoothness is proved for the full a,b>-1 range. -/
theorem boundaryShiftKernel_average_iteratedDeriv (n : ℕ) {a b theta : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    iteratedDeriv n (fun t => (1 / 2 : ℝ) * (boundaryShiftKernel a t + boundaryShiftKernel b t)) theta =
      (1 / 2 : ℝ) * (iteratedDeriv n (boundaryShiftKernel a) theta +
        iteratedDeriv n (boundaryShiftKernel b) theta) := by
  rw [iteratedDeriv_const_mul_field]
  change (1 / 2 : ℝ) * iteratedDeriv n (boundaryShiftKernel a + boundaryShiftKernel b) theta = _
  rw [iteratedDeriv_add ((boundaryShiftKernel_contDiffAt ha ht ht2).of_le (by simp))
    ((boundaryShiftKernel_contDiffAt hb ht ht2).of_le (by simp))]

theorem boundaryStarKernel_iteratedDeriv (n : ℕ) {theta : ℝ}
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    iteratedDeriv n boundaryStarKernel theta = (1 / 2 : ℝ) *
      (iteratedDeriv n (boundaryShiftKernel 0) theta +
        iteratedDeriv n (boundaryShiftKernel (Real.sqrt 2)) theta) := by
  exact boundaryShiftKernel_average_iteratedDeriv n (by norm_num)
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Real.sqrt_nonneg _)) ht ht2

/-- EVERY actual angular derivative of the centered SOURCE article kernel
is the corresponding average, with the genuine c(d) and exact divergent
constant canceled before differentiation, including derivative order zero. -/
theorem boundaryArticleKernel_centered_iteratedDeriv (n : ℕ) {d theta : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    iteratedDeriv n (fun t => boundaryArticleKernel (realizationCriticalParameter d) t -
      realizationCriticalParameter d / (2 * d)) theta =
      (1 / 2 : ℝ) *
        (iteratedDeriv n (boundaryShiftKernel (realizationCriticalParameter d -
          Real.sqrt (1 - realizationCriticalParameter d ^ 2))) theta +
         iteratedDeriv n (boundaryShiftKernel (realizationCriticalParameter d +
          Real.sqrt (1 - realizationCriticalParameter d ^ 2))) theta) := by
  have he : (fun t => boundaryArticleKernel (realizationCriticalParameter d) t -
      realizationCriticalParameter d / (2 * d)) = (fun t => (1 / 2 : ℝ) *
        (boundaryShiftKernel (realizationCriticalParameter d - Real.sqrt (1 - realizationCriticalParameter d ^ 2)) t +
         boundaryShiftKernel (realizationCriticalParameter d + Real.sqrt (1 - realizationCriticalParameter d ^ 2)) t)) := by
    funext t
    unfold boundaryArticleKernel
    rw [realizationCriticalParameter_criticality hd.2.le]
    ring
  rw [he]
  have hc := realizationCriticalParameter_mem_Ioo hd
  obtain ⟨hm,hp⟩ := boundaryShiftKernel_indices hc.1 hc.2
  exact boundaryShiftKernel_average_iteratedDeriv n hm hp ht ht2

/-- The full smooth boundary-kernel convergence AWAY FROM THE POLE in
source lem:kernellimit: for EVERY angular order, uniform convergence on
EVERY compact subset of (0,2pi), for the ORIGINAL centered article kernel.
The separate regular-diagonal and interior assertions are not premises. -/
theorem boundaryArticleKernel_critical_smooth_limit (n : ℕ) {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2 * Real.pi)) :
    TendstoUniformlyOn
      (fun d : ℝ => iteratedDeriv n (fun t => boundaryArticleKernel (realizationCriticalParameter d) t -
        realizationCriticalParameter d / (2 * d)))
      (iteratedDeriv n boundaryStarKernel) (𝓝[>] (0 : ℝ)) K := by
  have hc : Continuous realizationCriticalParameter := by unfold realizationCriticalParameter; fun_prop
  let am := fun d => realizationCriticalParameter d - Real.sqrt (1 - realizationCriticalParameter d ^ 2)
  let ap := fun d => realizationCriticalParameter d + Real.sqrt (1 - realizationCriticalParameter d ^ 2)
  have hm : Continuous am := by dsimp [am]; fun_prop
  have hp : Continuous ap := by dsimp [ap]; fun_prop
  let U := {d : ℝ | -1 < am d ∧ -1 < ap d}
  have hUopen : IsOpen U := (isOpen_lt continuous_const hm).inter (isOpen_lt continuous_const hp)
  have hUzero : (0 : ℝ) ∈ U := by
    change -1 < am 0 ∧ -1 < ap 0
    dsimp only [am,ap]
    rw [realizationCriticalParameter_zero_indices.1, realizationCriticalParameter_zero_indices.2]
    exact ⟨by norm_num, lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Real.sqrt_nonneg _)⟩
  let H := fun d t => (1 / 2 : ℝ) *
    (iteratedDeriv n (boundaryShiftKernel (am d)) t + iteratedDeriv n (boundaryShiftKernel (ap d)) t)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hC : ContinuousOn (fun p : ℝ × K => H p.1 p.2) (U ×ˢ (univ : Set K)) := by
    intro p hp'
    have htm := hsub p.2.property
    have hmapm : ContinuousAt (fun q : ℝ × K => (am q.1,(q.2 : ℝ))) p :=
      (hm.continuousAt.comp continuousAt_fst).prodMk
        (continuous_subtype_val.continuousAt.comp continuousAt_snd)
    have hm' := (boundaryShiftKernel_iteratedDeriv_joint_continuousAt n hp'.1.1 htm.1 htm.2).comp
      (f := fun q : ℝ × K => (am q.1,(q.2 : ℝ))) hmapm
    have hmapp : ContinuousAt (fun q : ℝ × K => (ap q.1,(q.2 : ℝ))) p :=
      (hp.continuousAt.comp continuousAt_fst).prodMk
        (continuous_subtype_val.continuousAt.comp continuousAt_snd)
    have hp'c := (boundaryShiftKernel_iteratedDeriv_joint_continuousAt n hp'.1.2 htm.1 htm.2).comp
      (f := fun q : ℝ × K => (ap q.1,(q.2 : ℝ))) hmapp
    exact ((hm'.add hp'c).const_mul (1 / 2 : ℝ)).continuousWithinAt
  have hlim : TendstoUniformlyOn H (H 0) (𝓝 (0 : ℝ)) K :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
      (hC.tendstoUniformly (hUopen.mem_nhds hUzero))
  have hlimstar : TendstoUniformlyOn H (iteratedDeriv n boundaryStarKernel) (𝓝 (0 : ℝ)) K := by
    apply hlim.congr_right
    intro t ht
    dsimp only [H,am,ap]
    rw [realizationCriticalParameter_zero_indices.1, realizationCriticalParameter_zero_indices.2]
    exact (boundaryStarKernel_iteratedDeriv n (hsub ht).1 (hsub ht).2).symm
  have hright : TendstoUniformlyOn H (iteratedDeriv n boundaryStarKernel) (𝓝[>] (0 : ℝ)) K :=
    fun v hv => (hlimstar v hv).filter_mono nhdsWithin_le_nhds
  apply hright.congr
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with d hd0 hd1
  intro t ht
  exact (boundaryArticleKernel_centered_iteratedDeriv n ⟨hd0,hd1⟩ (hsub ht).1 (hsub ht).2).symm

end SteklovLean.Realization.Finite


