module

public import SteklovLean.Realization.Analytic.BoundaryPoleExtension
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfBoundaryPoleDiagonal

@[expose] public section

/-! The boundary pole field of lem:poles up to the edge: the logarithm `log |1 - z|` plus absolutely convergent series. The same
field is `π` times the Green kernel with its pole on the edge. -/

noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic
open Set Filter Complex Neck Holder

local instance localInstance_34af606e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The convergent part of `F_α`. -/
def lerchCorrection (α : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + α) : ℝ) : ℂ) * z ^ (n + 1)

theorem lerchCorrection_bound {α : ℝ} (hα : -1 < α) : ∃ C : ℝ, ∀ n : ℕ,
    |1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + α)| ≤ C * (1 / ((n : ℝ) + 1) ^ 2) := by
  refine ⟨|α| * (1 / min 1 (1 + α)), fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : 0 < min 1 (1 + α) := lt_min one_pos (by linarith)
  have h1 : min 1 (1 + α) * ((n : ℝ) + 1) ≤ (n : ℝ) + 1 + α := by
    have a1 := min_le_left (1 : ℝ) (1 + α)
    have a2 := min_le_right (1 : ℝ) (1 + α)
    nlinarith
  have hp : 0 < (n : ℝ) + 1 + α := by linarith
  have hp1 : 0 < (n : ℝ) + 1 := by linarith
  have e : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + α) = α * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + α))) := by
    field_simp
    ring
  rw [e, abs_mul, mul_assoc, abs_of_pos (by positivity : 0 < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + α)))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
  rw [one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith

theorem summable_inv_succ_sq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  exact h.congr fun n => by push_cast; rfl

theorem lerchCorrection_term_le {α : ℝ} {C : ℝ}
    (hC : ∀ n : ℕ, |1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + α)| ≤ C * (1 / ((n : ℝ) + 1) ^ 2)) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + α) : ℝ) : ℂ) * z ^ (n + 1)‖ ≤ C * (1 / ((n : ℝ) + 1) ^ 2) := by
  rw [norm_mul, norm_real, norm_pow, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans (hC n)

theorem hasSum_lerchCorrection {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => ((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + α) : ℝ) : ℂ) * z ^ (n + 1)) (lerchCorrection α z) := by
  obtain ⟨C, hC⟩ := lerchCorrection_bound hα
  exact ((summable_inv_succ_sq.mul_left C).of_norm_bounded fun n => lerchCorrection_term_le hC n hz).hasSum

theorem lerchCorrection_continuousOn {α : ℝ} (hα : -1 < α) : ContinuousOn (lerchCorrection α) {z | ‖z‖ ≤ 1} := by
  obtain ⟨C, hC⟩ := lerchCorrection_bound hα
  exact continuousOn_tsum (fun n => (by fun_prop : Continuous fun z : ℂ => _ * z ^ (n + 1)).continuousOn)
    (summable_inv_succ_sq.mul_left C) fun n z hz => lerchCorrection_term_le hC n hz

/-- `Re F_α = -log |1 - z| - Re corr_α` on the closed disc without `1`. -/
theorem articleLerch_re_eq {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ∈ articleLerchDomain) :
    (articleLerch α z).re = -Real.log ‖1 - z‖ - (lerchCorrection α z).re := by
  have hin : ∀ w : ℂ, ‖w‖ < 1 → (articleLerch α w).re = -Real.log ‖1 - w‖ - (lerchCorrection α w).re := fun w hw => by
    have h1 := articleLerch_hasSum hα hw
    have h2 := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hw)
    have h3 := h2.sub (hasSum_lerchCorrection hα hw.le)
    have h4 : articleLerch α w = -Complex.log (1 - w) - lerchCorrection α w := by
      refine h1.unique ?_
      convert h3 using 1
      · funext n
        have a1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
        have a2 : ((n : ℂ) + 1 + α) ≠ 0 := by
          have : (n : ℝ) + 1 + α ≠ 0 := by have := n.cast_nonneg (α := ℝ); linarith
          exact_mod_cast this
        push_cast
        field_simp
        ring
      · simp
    rw [h4, sub_re, neg_re, log_re]
  have hr : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
    have h : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * z)) :=
      (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * z).tendsto 1
    rw [ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ‖(r : ℂ) * z‖ < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    nlinarith [hr.1, hr.2, norm_nonneg z]
  have l1 : Tendsto (fun r : ℝ => (articleLerch α ((r : ℂ) * z)).re) (𝓝[<] (1 : ℝ)) (𝓝 (articleLerch α z).re) :=
    (continuous_re.tendsto _).comp
      (((articleLerch_hasDerivAt hα hz1).continuousAt.tendsto).comp hr)
  have l2 : Tendsto (fun r : ℝ => -Real.log ‖1 - (r : ℂ) * z‖) (𝓝[<] (1 : ℝ)) (𝓝 (-Real.log ‖1 - z‖)) :=
    (((tendsto_const_nhds.sub hr).norm).log (norm_ne_zero_iff.mpr (slitPlane_ne_zero hz1))).neg
  have l3 : Tendsto (fun r : ℝ => (lerchCorrection α ((r : ℂ) * z)).re) (𝓝[<] (1 : ℝ)) (𝓝 (lerchCorrection α z).re) :=
    (continuous_re.tendsto _).comp (((lerchCorrection_continuousOn hα) z hz).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hr, hball.mono fun _ h => h.le⟩))
  exact tendsto_nhds_unique (l1.congr' (hball.mono fun r h => hin _ h)) (l2.sub l3)

/-- **Closed form of the boundary pole up to the edge.** -/
theorem articleBoundaryPoleExtension_closed {a t θ : ℝ} (ha : 0 < a) (ht : a ≤ t) (hp : (t, θ) ∈ articlePoleDomain a) :
    articleBoundaryPoleExtension a t θ =
      Real.tanh t / (2 * (1 - 2 * Real.tanh a ^ 2)) + Real.log ‖1 - articlePoleVariable a t θ‖ +
        ((Real.tanh t - articlePoleExponentLow a) * (lerchCorrection (articlePoleExponentLow a) (articlePoleVariable a t θ)).re +
          (articlePoleExponentHigh a - Real.tanh t) * (lerchCorrection (articlePoleExponentHigh a) (articlePoleVariable a t θ)).re) /
          (2 * (Real.cosh a)⁻¹) := by
  have h1 : 0 < Real.tanh a := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr ha) (Real.cosh_pos a)
  have h2 : (Real.cosh a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh a)
  have h3 : 0 < (Real.cosh a)⁻¹ := inv_pos.mpr (Real.cosh_pos a)
  have hα : -1 < articlePoleExponentLow a := by unfold articlePoleExponentLow; linarith
  have hβ : -1 < articlePoleExponentHigh a := by unfold articlePoleExponentHigh; linarith
  have hz : ‖articlePoleVariable a t θ‖ ≤ 1 := by
    rw [articlePoleVariable_norm]; exact Real.exp_le_one_iff.mpr (by linarith)
  have e : articlePoleExponentHigh a - articlePoleExponentLow a = 2 * (Real.cosh a)⁻¹ := by
    unfold articlePoleExponentHigh articlePoleExponentLow; ring
  unfold articleBoundaryPoleExtension
  rw [articleLerch_re_eq hα hz hp, articleLerch_re_eq hβ hz hp, ← e]
  have e0 : articlePoleExponentHigh a - articlePoleExponentLow a ≠ 0 := by rw [e]; positivity
  field_simp
  ring

theorem lerchCorrection_re_angle (α θ : ℝ) (hα : -1 < α) :
    (lerchCorrection α (cexp ((θ : ℂ) * I))).re =
      Interface.articleBoundaryPoleKernelSeriesCorrection α (θ : AddCircle (2 * Real.pi)) := by
  have hn : ‖cexp ((θ : ℂ) * I)‖ ≤ 1 := (norm_exp_ofReal_mul_I θ).le
  have h := reCLM.hasSum (hasSum_lerchCorrection hα hn)
  refine h.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [circleCosine_nat_real (n + 1) θ, reCLM_apply, re_ofReal_mul, ← Complex.exp_nat_mul]
  have e : ((n + 1 : ℕ) : ℂ) * ((θ : ℂ) * I) = ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, exp_ofReal_mul_I_re]
  push_cast
  rfl

/-! ### The Green kernel with its pole on the edge -/

theorem filledHigherGreen_edge {k c d a s : ℝ} (hk : 1 < k) (hc : 0 < c) (hd : d = 1 - 2 * c ^ 2) (hw : zeroField a = c) (hs : a ≤ s) :
    filledHigherGreen k c d a a s = -(Real.exp (-k * (s - a)) * (k + zeroField s) / filledModeDenominator k c d) := by
  have hD : filledModeDenominator k c d ≠ 0 := by unfold filledModeDenominator; nlinarith [mul_pos hc (by linarith : 0 < k), sq_nonneg c]
  have hk1 : k ^ 2 - 1 ≠ 0 := by nlinarith
  have hk0 : k ≠ 0 := by linarith
  have e1 : |a - s| = s - a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have e2 : a + s - 2 * a = s - a := by ring
  unfold filledHigherGreen filledModeReflection
  rw [min_eq_left hs, max_eq_right hs, e1, e2, hw]
  field_simp
  unfold filledModeDenominator
  rw [hd]
  ring

theorem filledFirstGreen_edge {c a s : ℝ} (hc : 0 < c) (hw : zeroField a = c) (hs : a ≤ s) :
    filledFirstGreen c a a s = -(Real.exp (-1 * (s - a)) * (1 + zeroField s) / filledModeDenominator 1 c (1 - 2 * c ^ 2)) := by
  have hca := (Real.cosh_pos a).ne'
  have hcs := (Real.cosh_pos s).ne'
  have t1 (x : ℝ) : 1 + zeroField x = Real.exp x / Real.cosh x := by
    have := (Real.cosh_pos x).ne'
    unfold zeroField
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
    field_simp
  have hD : filledModeDenominator 1 c (1 - 2 * c ^ 2) = 2 * c * (Real.exp a / Real.cosh a) := by
    rw [← t1, hw]; unfold filledModeDenominator; ring
  have hF : filledFirstDenominator c a = 2 * c / Real.cosh a := by
    unfold filledFirstDenominator firstDerivative firstField
    rw [hw]; field_simp; ring
  have e : Real.exp (-1 * (s - a)) * Real.exp s = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  unfold filledFirstGreen
  rw [min_eq_left hs, max_eq_right hs, filledFirstRobin_boundary_value, hF, hD, t1, ← mul_div_assoc, e]
  unfold firstField
  have := (Real.exp_pos a).ne'
  field_simp

theorem filledZeroGreen_edge {c d a s : ℝ} (hd : d = 1 - 2 * c ^ 2) (hw : zeroField a = c) (hs : a ≤ s) :
    filledZeroGreen c d a a s = zeroField s / d := by
  unfold filledZeroGreen
  rw [min_eq_left hs, max_eq_right hs]
  unfold filledRadialField
  rw [show Real.tanh a = c from hw, hd]
  ring

/-- **The boundary pole is `π` times the Green kernel with its pole on the edge.** -/
theorem filledFullGreenKernel_edge {c d a s : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) (hd2 : d ≤ 1 / 2) (hd : d = 1 - 2 * c ^ 2)
    (hw : zeroField a = c) (hs : a < s) (θ φ : AddCircle (2 * Real.pi)) :
    filledFullGreenKernel c d a a s θ φ = articleDoublingBoundaryPoleField c d a s (θ - φ) / Real.pi := by
  have hc0 : 0 < c := by linarith
  have hterm (n : ℕ) : filledHigherGreen ((n + 2 : ℕ) : ℝ) c d a a s * circleCosine (2 * Real.pi) (n + 2) (θ - φ) =
      -(articleDoublingBoundaryPoleMode c d a s (n + 1) * circleCosine (2 * Real.pi) ((n + 1 : ℕ) + 1) (θ - φ)) := by
    rw [filledHigherGreen_edge (by push_cast; linarith [n.cast_nonneg (α := ℝ)]) hc0 hd hw hs.le, neg_mul]
    have e : ((n : ℤ) + 2) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e]
    rfl
  have hsum := summable_filledHigherGreen_quotient hc hc1 hd2 le_rfl hs.le hs.ne θ φ
  have hsum' : Summable fun n : ℕ => articleDoublingBoundaryPoleMode c d a s (n + 1) *
      circleCosine (2 * Real.pi) ((n + 1 : ℕ) + 1) (θ - φ) := by
    refine hsum.neg.congr fun n => ?_
    rw [hterm, neg_neg]
  have hall : Summable fun n : ℕ => articleDoublingBoundaryPoleMode c d a s n * circleCosine (2 * Real.pi) (n + 1) (θ - φ) :=
    (summable_nat_add_iff 1).mp hsum'
  have h0 : articleDoublingBoundaryPoleHigherSum c d a s (θ - φ) =
      articleDoublingBoundaryPoleMode c d a s 0 * circleCosine (2 * Real.pi) 1 (θ - φ) +
        ∑' n : ℕ, articleDoublingBoundaryPoleMode c d a s (n + 1) * circleCosine (2 * Real.pi) ((n + 1 : ℕ) + 1) (θ - φ) := by
    unfold articleDoublingBoundaryPoleHigherSum
    rw [hall.tsum_eq_zero_add]
    simp
  have h1 : filledFirstGreen c a a s = -articleDoublingBoundaryPoleMode c d a s 0 := by
    rw [filledFirstGreen_edge hc0 hw hs.le, ← hd]
    simp [articleDoublingBoundaryPoleMode]
  unfold filledFullGreenKernel articleDoublingBoundaryPoleField
  rw [h0, tsum_congr hterm, tsum_neg, h1, filledZeroGreen_edge hd hw hs.le]
  have := Real.pi_ne_zero
  field_simp
  ring

end Steklov.Realization.Analytic
