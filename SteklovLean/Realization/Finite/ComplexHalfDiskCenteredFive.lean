module

public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.ComplexHalfDiskCentered

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- A local closed-side C⁵ germ with vanishing value and true first jet
has a quadratic scaled C^{k,α} norm for k≤4 on every small physical
half-annulus. This uses only its genuine within-domain derivatives. -/
theorem complexHalfPlane_centered_C5_closed_holder {f : ℂ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hf : ContDiffOn ℝ 5 f ({z : ℂ | 0 ≤ z.re} ∩ Metric.ball 0 δ))
    (hf0 : f 0 = 0)
    (hd0 : HasFDerivWithinAt f (0 : ℂ →L[ℝ] ℝ) {z : ℂ | 0 ≤ z.re} 0)
    (k : ℕ) (hk : k ≤ 4) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r f ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f ≤ C*r^2 := by
  let R := δ/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRδ : R < δ := by dsimp [R]; linarith
  let T := complexClosedHalfDisk R
  have hTconv : Convex ℝ T := complexClosedHalfDisk_convex R
  have hTU : UniqueDiffOn ℝ T := complexClosedHalfDisk_uniqueDiffOn hR
  have hTcompact : IsCompact T := by
    apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
    · exact isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re)
    · exact inter_subset_left
  have hTsub : T ⊆ {z : ℂ | 0 ≤ z.re} ∩ Metric.ball 0 δ := by
    intro z hz
    refine ⟨hz.2,?_⟩
    have hh : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hz.1
    simpa [Metric.mem_ball,dist_zero_right] using hh.trans_lt hRδ
  have hTf : ContDiffOn ℝ 5 f T := hf.mono hTsub
  have hT0 : (0:ℂ) ∈ T := by simp [T,complexClosedHalfDisk,hR.le]
  have hdT : HasFDerivWithinAt f (0 : ℂ →L[ℝ] ℝ) T 0 := hd0.mono (fun _ hx => hx.2)
  have hfd0 : fderivWithin ℝ f T 0 = 0 := hdT.fderivWithin (hTU 0 hT0)
  have hb (j : ℕ) (hj : j ≤ 5) : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ T,
      ‖iteratedFDerivWithin ℝ j f T z‖ ≤ B := by
    have hc : ContinuousOn (fun z : ℂ => ‖iteratedFDerivWithin ℝ j f T z‖) T :=
      (hTf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hTU).norm
    obtain ⟨B,hB⟩ := hTcompact.bddAbove_image hc
    refine ⟨max B 0+1,by positivity,?_⟩
    intro z hz
    exact (hB (mem_image_of_mem _ hz)).trans (by linarith [le_max_left B 0])
  obtain ⟨B,hB,hess⟩ := hb 2 (by norm_num)
  obtain ⟨D,hD,hthird⟩ := hb 3 (by norm_num)
  obtain ⟨E,hE,hfourth⟩ := hb 4 (by norm_num)
  obtain ⟨G,hG,hfifth⟩ := hb 5 (by norm_num)
  let M := B+D+E+G+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hessian : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ 2 f T z‖ ≤ M := by
    intro z hz
    exact (hess z hz).trans (by dsimp [M]; linarith)
  have h3 : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ 3 f T z‖ ≤ M := by
    intro z hz
    exact (hthird z hz).trans (by dsimp [M]; linarith)
  have h4 : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ 4 f T z‖ ≤ M := by
    intro z hz
    exact (hfourth z hz).trans (by dsimp [M]; linarith)
  have h5 : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ 5 f T z‖ ≤ M := by
    intro z hz
    exact (hfifth z hz).trans (by dsimp [M]; linarith)
  have hgrad : ∀ z ∈ T, ‖fderivWithin ℝ f T z‖ ≤ M*‖z‖ := by
    intro z hz
    have hdiff : DifferentiableOn ℝ (fderivWithin ℝ f T) T :=
      (hTf.fderivWithin hTU (m := 2) (by norm_num)).differentiableOn (by norm_num)
    have hbound (x : ℂ) (hx : x ∈ T) :
        ‖fderivWithin ℝ (fderivWithin ℝ f T) T x‖ ≤ M := by
      rw [← norm_iteratedFDerivWithin_one (fderivWithin ℝ f T) (hTU x hx),
        norm_iteratedFDerivWithin_fderivWithin hTU hx]
      exact hessian x hx
    have hh := hTconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound hT0 hz
    simpa [hfd0] using hh
  let ε := min (R/4) (1/4)
  let C := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*(9*M)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ε,C,lt_min (by positivity) (by norm_num),hC,?_⟩
  intro r hr hre
  have hrR : 3*r < R := by have hh := lt_of_lt_of_le hre (min_le_left (R/4) (1/4)); linarith
  have hr1 : r ≤ 1 := by have hh := lt_of_lt_of_le hre (min_le_right (R/4) (1/4)); linarith
  let V := complexClosedHalfDisk (3*r)
  let A := complexHalfAnnulus r (2*r)
  have hVconv : Convex ℝ V := complexClosedHalfDisk_convex (3*r)
  have hVU : UniqueDiffOn ℝ V := complexClosedHalfDisk_uniqueDiffOn (by positivity)
  have hVsub : V ⊆ T := by
    intro z hz
    refine ⟨?_,hz.2⟩
    have hh : ‖z‖ ≤ 3*r := by simpa [Metric.mem_closedBall,dist_zero_right] using hz.1
    simpa [Metric.mem_closedBall,dist_zero_right] using hh.trans hrR.le
  have hV0 : (0:ℂ) ∈ V := by simp [V,complexClosedHalfDisk,hr.le]
  have hVf : ContDiffOn ℝ 5 f V := hTf.mono hVsub
  have hVjet (j : ℕ) (hj : j ≤ 5) (z : ℂ) (hz : z ∈ V) :
      iteratedFDerivWithin ℝ j f V z = iteratedFDerivWithin ℝ j f T z :=
    iteratedFDerivWithin_subset hVsub hVU hTU (hTf.of_le (by exact_mod_cast hj)) hz
  have hVgrad (z : ℂ) (hz : z ∈ V) : ‖fderivWithin ℝ f V z‖ ≤ 3*M*r := by
    have hz' : ‖z‖ ≤ 3*r := by simpa [V,complexClosedHalfDisk,Metric.mem_closedBall,dist_zero_right] using hz.1
    have hn : ‖fderivWithin ℝ f V z‖ = ‖fderivWithin ℝ f T z‖ := by
      rw [fderivWithin_subset hVsub (hVU z hz) ((hTf (z) (hVsub hz)).differentiableWithinAt (by norm_num))]
    rw [hn]
    exact (hgrad z (hVsub hz)).trans (by nlinarith [mul_le_mul_of_nonneg_left hz' hM.le])
  have hVvalue (z : ℂ) (hz : z ∈ V) : ‖f z‖ ≤ 9*M*r^2 := by
    have hh := hVconv.norm_image_sub_le_of_norm_fderivWithin_le
      (hVf.differentiableOn (by norm_num)) hVgrad hV0 hz
    have hz' : ‖z‖ ≤ 3*r := by simpa [V,complexClosedHalfDisk,Metric.mem_closedBall,dist_zero_right] using hz.1
    rw [hf0,sub_zero,sub_zero] at hh
    nlinarith [mul_le_mul_of_nonneg_left hz' (show 0 ≤ 3*M*r by positivity)]
  have hA_U : UniqueDiffOn ℝ A := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hAsub : A ⊆ V := by
    intro z hz
    refine ⟨?_,hz.2⟩
    simpa [V,complexClosedHalfDisk,Metric.mem_closedBall,dist_zero_right] using (show ‖z‖ ≤ 3*r by linarith [hz.1.2])
  have hAf : ContDiffOn ℝ (k+1) f A := (hVf.mono hAsub).of_le (by exact_mod_cast (show k+1 ≤ 5 by omega))
  have hjets : ∀ j ≤ k+1, ∀ z ∈ A, r^j*‖iteratedFDerivWithin ℝ j f A z‖ ≤ 9*M*r^2 := by
    intro j hj z hz
    have hzV := hAsub hz
    have he := iteratedFDerivWithin_subset hAsub hA_U hVU
      (hVf.of_le (by exact_mod_cast (show j ≤ 5 by omega))) hz
    rw [he]
    have hj3 : j ≤ 5 := by omega
    interval_cases j
    · simpa [norm_iteratedFDerivWithin_zero] using hVvalue z hzV
    · have hh := hVgrad z hzV
      rw [norm_iteratedFDerivWithin_one f (hVU z hzV)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hr.le]
    · have hh := hessian z (hVsub hzV)
      rw [hVjet 2 (by norm_num) z hzV]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg r)]
    · have hh := h3 z (hVsub hzV)
      rw [hVjet 3 (by norm_num) z hzV]
      have hp : r^3 ≤ r^2 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg hr.le 3),mul_nonneg (sub_nonneg.mpr hp) hM.le]
    · have hh := h4 z (hVsub hzV)
      rw [hVjet 4 (by norm_num) z hzV]
      have hp : r^4 ≤ r^2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg hr.le 4),mul_nonneg (sub_nonneg.mpr hp) hM.le]
    · have hh := h5 z (hVsub hzV)
      rw [hVjet 5 (by norm_num) z hzV]
      have hp : r^5 ≤ r^2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg hr.le 5),mul_nonneg (sub_nonneg.mpr hp) hM.le]
  have hm := wide_halfAnnulus_scaled_holder_from_jets (Λ := 2) (k := k) (by norm_num)
    hα hα1 hr (show 0 ≤ 9*M*r^2 by positivity) hAf hjets
  refine ⟨hm.1,?_⟩
  dsimp [C]
  convert hm.2 using 1 <;> norm_num <;> ring


end SteklovLean.Realization.Finite
