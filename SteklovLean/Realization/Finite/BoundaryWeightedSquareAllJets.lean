module

public import SteklovLean.Realization.Finite.BoundaryDampedSquareScaledDerivatives
public import SteklovLean.Realization.Finite.BoundaryPoleGradient
public import SteklovLean.Realization.Finite.BoundaryPoleHalfDiskAsymptotics
public import SteklovLean.Realization.Finite.BoundarySquareSmoothCancellation
public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder
public import SteklovLean.Realization.Finite.SmoothGermScaledHolder

@[expose] public section

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual centered square series has the expected O(r log r) size
on the complete closed native half-plane near the pole. -/
theorem boundaryDampedSquareSeries_centered_native_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 ≤ q.1 →
      |boundaryDampedSquareSeries q.1 q.2-boundaryDampedSquareSeries 0 0| ≤
        C*‖q‖*(1+|Real.log ‖q‖|) := by
  obtain ⟨G,hG,hgerm,_,_,_⟩ := boundaryDampedSquareSeries_singular_cancellation_hessian_bounded
  obtain ⟨K,U,hU,hLip⟩ := (hG.contDiffAt.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  have hG0 : G 0 = boundaryDampedSquareSeries 0 0 := by
    have hh := (mem_of_mem_nhds hgerm) (by norm_num : 0 ≤ (0:ℝ × ℝ).1)
    simpa [boundaryPoleNativeHalfTail,ArticleHalfCorrectionBoundary.edgeCorrection] using hh
  let C : ℝ := (K:ℝ)+2+Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hgerm,hU,Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1/2)] with q hqg hqU hqsmall hside
  by_cases hq0 : q = 0
  · subst q
    simp
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hqsmall' : ‖q‖ < 1/2 := by simpa [Metric.mem_ball,dist_zero_right] using hqsmall
  have hflat : physicalRadiusFlatDisplacement q ≤ 1 := by
    have hh := (physicalRadiusFlatDisplacement_norm_bounds q).2
    linarith
  have hlog := euclidean_log_radius_le_product hqsmall'.le
  change |Real.log (Real.sqrt (q.1^2+q.2^2))| ≤ |Real.log ‖q‖| at hlog
  have hq1 : |q.1| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le q
  have htail := boundaryPoleNativeHalfTail_linear_bound q
  have hGinc : |G q-G 0| ≤ (K:ℝ)*‖q‖ := by
    have hh := hLip.dist_le_mul q hqU 0 (mem_of_mem_nhds hU)
    simpa [dist_eq_norm,Real.norm_eq_abs] using hh
  have he := hqg hside
  have he' : boundaryDampedSquareSeries q.1 q.2-boundaryDampedSquareSeries 0 0 =
      (G q-G 0)+q.1*Real.log (Real.sqrt (q.1^2+q.2^2))+boundaryPoleNativeHalfTail 1 q := by
    rw [hG0]
    linarith
  rw [he']
  have htri := abs_add_le (G q-G 0+q.1*Real.log (Real.sqrt (q.1^2+q.2^2))) (boundaryPoleNativeHalfTail 1 q)
  have htri' := abs_add_le (G q-G 0) (q.1*Real.log (Real.sqrt (q.1^2+q.2^2)))
  rw [abs_mul] at htri'
  have hmul := mul_le_mul hq1 hlog (abs_nonneg _) (norm_nonneg q)
  dsimp [C]
  nlinarith [mul_nonneg (norm_nonneg q) (abs_nonneg (Real.log ‖q‖)),
    mul_nonneg (show 0 ≤ (K:ℝ)+1+Real.pi by positivity) (mul_nonneg (norm_nonneg q) (abs_nonneg (Real.log ‖q‖)))]


/-- All actual scaled jets of the centered square series have the common
r(1+|log r|) size on the open native side, uniformly up to its edge. -/
theorem boundaryDampedSquareSeries_centered_weighted_jets (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.1 →
      ∀ j ≤ n, ‖q‖^j*‖iteratedFDeriv ℝ j
        (fun z : ℝ × ℝ => boundaryDampedSquareSeries z.1 z.2-boundaryDampedSquareSeries 0 0) q‖ ≤
          C*‖q‖*(1+|Real.log ‖q‖|) := by
  obtain ⟨A,hA,hval⟩ := boundaryDampedSquareSeries_centered_native_log_bound
  obtain ⟨B,hB,hgrad⟩ := boundaryDampedSquareSeries_joint_gradient_log_bound
  obtain ⟨ε,D,hε,hD,hjets⟩ := boundaryDampedSquareSeries_native_higher_jets_bound n
  let C := A+B+D+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hval,Metric.ball_mem_nhds (0:ℝ × ℝ) hε,
    Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1/2)] with q hqval hqε hqsmall hside j hj
  have hqnorm : 0 < ‖q‖ := by
    apply norm_pos_iff.mpr
    intro hq0
    have hh := congrArg Prod.fst hq0
    simp at hh
    linarith
  have hqε' : ‖q‖ ≤ ε := by
    have hh : ‖q‖ < ε := by simpa [Metric.mem_ball,dist_zero_right] using hqε
    exact hh.le
  have hqsmall' : ‖q‖ ≤ 1/2 := by
    have hh : ‖q‖ < 1/2 := by simpa [Metric.mem_ball,dist_zero_right] using hqsmall
    exact hh.le
  have hlog := euclidean_log_radius_le_product hqsmall'
  have hG := hgrad q hside (by linarith)
  have hG' : ‖fderiv ℝ (fun z : ℝ × ℝ => boundaryDampedSquareSeries z.1 z.2) q‖ ≤
      B*(1+|Real.log ‖q‖|) := hG.trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)
  let S : ℝ × ℝ → ℝ := fun z => boundaryDampedSquareSeries z.1 z.2
  let H : ℝ × ℝ → ℝ := fun z => S z-boundaryDampedSquareSeries 0 0
  have hS : ContDiffAt ℝ ∞ S q := boundaryDampedSquareSeries_joint_contDiffAt_allOrders hside
  have he (m : ℕ) (hm : m ≠ 0) : iteratedFDeriv ℝ m H q = iteratedFDeriv ℝ m S q := by
    change iteratedFDeriv ℝ m (S-(fun _ => boundaryDampedSquareSeries 0 0)) q = _
    rw [iteratedFDeriv_sub_apply (hS.of_le (by simp)) contDiffAt_const]
    have hzero : iteratedFDeriv ℝ m (fun _ : ℝ × ℝ => boundaryDampedSquareSeries 0 0) q = 0 := by
      simpa only [Pi.zero_apply] using congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ × ℝ) hm (boundaryDampedSquareSeries 0 0)) q
    rw [hzero,sub_zero]
  have hL : 1 ≤ 1+|Real.log ‖q‖| := by linarith [abs_nonneg (Real.log ‖q‖)]
  have hqL : 0 ≤ ‖q‖*(1+|Real.log ‖q‖|) := by positivity
  have hD0 : 0 ≤ D := by linarith
  by_cases hj0 : j = 0
  · subst j
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    calc
      _ ≤ A*‖q‖*(1+|Real.log ‖q‖|) := hqval hside.le
      _ = A*(‖q‖*(1+|Real.log ‖q‖|)) := by ring
      _ ≤ C*(‖q‖*(1+|Real.log ‖q‖|)) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hqL
      _ = C*‖q‖*(1+|Real.log ‖q‖|) := by ring
  · rw [he j hj0]
    by_cases hj1 : j = 1
    · subst j
      rw [pow_one,norm_iteratedFDeriv_one]
      have hh := mul_le_mul_of_nonneg_left hG' hqnorm.le
      dsimp [C]
      nlinarith [mul_nonneg hA.le hqL,mul_nonneg hD0 hqL]
    · have hj2 : 2 ≤ j := by omega
      let m := j-1
      have hm : 1 ≤ m := by dsimp [m]; omega
      have hmn : m ≤ n := by dsimp [m]; omega
      have hmp : m+1 = j := by dsimp [m]; omega
      have hh := hjets q hside hqε' m hm hmn
      rw [hmp] at hh
      have hp : ‖q‖^j = ‖q‖^m*‖q‖ := by rw [← hmp,pow_succ]
      rw [hp]
      have hh' := mul_le_mul_of_nonneg_right hh hqnorm.le
      dsimp [C]
      nlinarith [mul_nonneg hA.le hqL,mul_nonneg hB.le hqL,
        mul_nonneg hD0 (mul_nonneg hqnorm.le (abs_nonneg (Real.log ‖q‖)))]


/-- Every scaled derivative of a smooth coefficient vanishing at the pole
is uniformly linear in the distance, on one common small neighborhood. -/
theorem vanishing_smooth_coefficient_weighted_jets
    (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      ContDiffAt ℝ (n : ℕ∞ω) f q ∧ ∀ j ≤ n,
        ‖q‖^j*‖iteratedFDeriv ℝ j f q‖ ≤ C*‖q‖ := by
  obtain ⟨ε,B,hε,hB,hjets⟩ := smoothGerm_finite_jets_bound f hf n
  obtain ⟨K,U,hU,hLip⟩ := (hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  let C : ℝ := B+(K:ℝ)+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℝ) hε,hU,
    Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1)] with q hqε hqU hq1
  have hq1' : ‖q‖ ≤ 1 := by
    have hh : ‖q‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hq1
    exact hh.le
  have hqjets := hjets q hqε
  refine ⟨hqjets.1.of_le (by simp),?_⟩
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    have hh := hLip.dist_le_mul q hqU 0 (mem_of_mem_nhds hU)
    have hval : ‖f q‖ ≤ (K:ℝ)*‖q‖ := by simpa [dist_eq_norm,hf0] using hh
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact hval.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg q))
  · have hj1 : 1 ≤ j := by omega
    have hp : ‖q‖^j ≤ ‖q‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq1' hj1
    have hd := hqjets.2 j (by omega)
    calc
      _ ≤ ‖q‖*B := mul_le_mul hp hd (norm_nonneg _) (norm_nonneg q)
      _ ≤ C*‖q‖ := by dsimp [C]; nlinarith [norm_nonneg q]


/-- All weighted jets of the centered square series times a smooth
coefficient vanishing at the pole are quadratically small up to a logarithm. -/
theorem boundaryDampedSquareSeries_centered_vanishingWeight_allJets
    (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.1 →
      ContDiffAt ℝ (n : ℕ∞ω) (fun z => f z*(boundaryDampedSquareSeries z.1 z.2-boundaryDampedSquareSeries 0 0)) q ∧
      ∀ j ≤ n, ‖q‖^j*‖iteratedFDeriv ℝ j
        (fun z => f z*(boundaryDampedSquareSeries z.1 z.2-boundaryDampedSquareSeries 0 0)) q‖ ≤
          C*‖q‖^2*(1+|Real.log ‖q‖|) := by
  obtain ⟨A,hA,hfjets⟩ := vanishing_smooth_coefficient_weighted_jets f hf hf0 n
  obtain ⟨B,hB,hsjets⟩ := boundaryDampedSquareSeries_centered_weighted_jets n
  let C : ℝ := (2:ℝ)^n*A*B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hfjets,hsjets] with q hqf hqs hside
  let S : ℝ × ℝ → ℝ := fun z => boundaryDampedSquareSeries z.1 z.2-boundaryDampedSquareSeries 0 0
  have hS : ContDiffAt ℝ (n : ℕ∞ω) S q :=
    (boundaryDampedSquareSeries_joint_contDiffAt_allOrders hside).sub contDiffAt_const |>.of_le (by simp)
  refine ⟨hqf.1.mul hS,?_⟩
  intro j hj
  obtain ⟨u,hu,hfu⟩ := hqf.1.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨v,hv,hsv⟩ := hS.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨U,hUu,hUopen,hqU⟩ := _root_.mem_nhds_iff.mp hu
  obtain ⟨V,hVv,hVopen,hqV⟩ := _root_.mem_nhds_iff.mp hv
  let W := U ∩ V
  have hWopen : IsOpen W := hUopen.inter hVopen
  have hqW : q ∈ W := ⟨hqU,hqV⟩
  have hfW : ContDiffOn ℝ n f W := hfu.mono (fun _ h => hUu h.1)
  have hSW : ContDiffOn ℝ n S W := hsv.mono (fun _ h => hVv h.2)
  have hprod := ScaledHolder.weighted_jet_mul_le W hWopen.uniqueDiffOn n hfW hSW
    (norm_nonneg q) hj hqW
  simp only [iteratedFDerivWithin_of_isOpen _ hWopen hqW] at hprod
  have hsum : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
      (‖q‖^i*‖iteratedFDeriv ℝ i f q‖) * (‖q‖^(j-i)*‖iteratedFDeriv ℝ (j-i) S q‖)) ≤
      (2:ℝ)^j*(A*‖q‖)*(B*‖q‖*(1+|Real.log ‖q‖|)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
          (A*‖q‖)*(B*‖q‖*(1+|Real.log ‖q‖|)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hf' := hqf.2 i (hi'.trans hj)
        have hs' := hqs hside (j-i) (by omega)
        have hh := mul_le_mul hf' hs' (by positivity) (by positivity)
        have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ (j.choose i : ℝ) by positivity)
        simpa only [mul_assoc] using hh'
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.sum_mul]
        have hchoose : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2:ℝ)^j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hchoose]
  have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
  have hrest : 0 ≤ (A*‖q‖)*(B*‖q‖*(1+|Real.log ‖q‖|)) := by positivity
  have hlast := mul_le_mul_of_nonneg_right hpow hrest
  have hfinal : (2:ℝ)^j*(A*‖q‖)*(B*‖q‖*(1+|Real.log ‖q‖|)) ≤
      C*‖q‖^2*(1+|Real.log ‖q‖|) := by
    dsimp [C]
    nlinarith
  exact hprod.trans (hsum.trans hfinal)


end SteklovLean.Realization.Finite
