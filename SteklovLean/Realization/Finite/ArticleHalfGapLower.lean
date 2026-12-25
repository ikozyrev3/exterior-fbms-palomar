module

public import SteklovLean.Realization.Finite.ArticleBridgeEdgePositivity
public import SteklovLean.Realization.Finite.ArticleInitialErrorScale
public import SteklovLean.Realization.Finite.VerticalGapLeading

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Positivity on the two matching half-annuli from the scaled remainder
of the half-gap expansion. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

private theorem point_bound {S : Set ℂ} {r α : ℝ} {f : ℂ → ℝ}
    (h : MemScaledHolder S 4 α r f) {z : ℂ} (hz : z ∈ S) :
    |f z| ≤ scaledHolderNorm S 4 α r f := by
  have H := (mul_le_mul' (le_refl (ENNReal.ofReal (r^0)))
    (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ 0 f S) z hz)).trans
      (weighted_jet_sup_le_eScaledHolderNorm S 4 0 α r f (by decide))
  have he := ENNReal.toReal_mono h.2.2.2.2.ne H
  simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs,scaledHolderNorm] using he

theorem principal_upper {a c K : ℝ} (ha : 0 < a) (hK : 0 < K) (hc : |c| ≤ K*a)
    {z : ℂ} (hz : 0 ≤ z.re) (hp : 0 < ‖z‖) (hsmall : (3+K)*‖z‖ ≤ 1) :
    articleHalfGapPrincipal a c z ≤ ‖z‖ + a := by
  have hlog : a * Real.log (2/a*‖z‖) ≤ ‖z‖ := by
    rw [div_mul_eq_mul_div, mul_div_assoc,Real.log_mul (by norm_num) (by positivity)]
    have h : Real.log 2 + Real.log (‖z‖/a) ≤ ‖z‖/a := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
        Real.log_le_sub_one_of_pos (show 0 < ‖z‖/a by positivity)]
    exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (mul_div_cancel₀ _ ha.ne')
  have hA := articleBridgeHalfA_abs_le_half_angle z.arg
    (Complex.abs_arg_le_pi_div_two_iff.mpr hz)
  have hlin : |c*z.im| ≤ K*a*‖z‖ := by
    rw [abs_mul]
    exact mul_le_mul hc (Complex.abs_im_le_norm z) (abs_nonneg _) (by positivity)
  unfold articleHalfGapPrincipal articleCatenoidLogTail articleBridgeHalfTailCorrection
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hA).2 (show 0 ≤ a*‖z‖ by positivity),
    (abs_le.mp hlin).2,mul_le_mul_of_nonneg_left hsmall ha.le]

theorem principal_lower {a c K : ℝ} (ha : 0 < a) (hK : 0 < K) (hc : |c| ≤ K*a)
    {z : ℂ} (hz : 0 ≤ z.re) (hlog : Real.exp 3 * a ≤ 2*‖z‖)
    (hsmall : (3+K)*‖z‖ ≤ 1) :
    2*a ≤ articleHalfGapPrincipal a c z := by
  have H : Real.exp 3 ≤ 2/a*‖z‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]; exact hlog
  have hL : 3 ≤ Real.log (2/a*‖z‖) := by
    simpa using Real.log_le_log (Real.exp_pos 3) H
  have hA := articleBridgeHalfA_abs_le_half_angle z.arg
    (Complex.abs_arg_le_pi_div_two_iff.mpr hz)
  have hlin : |c*z.im| ≤ K*a*‖z‖ := by
    rw [abs_mul]
    exact mul_le_mul hc (Complex.abs_im_le_norm z) (abs_nonneg _) (by positivity)
  unfold articleHalfGapPrincipal articleCatenoidLogTail articleBridgeHalfTailCorrection
  linarith [mul_le_mul_of_nonneg_left hL ha.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hA).1 (show 0 ≤ a*‖z‖ by positivity),
    (abs_le.mp hlin).1,mul_le_mul_of_nonneg_left hsmall ha.le]

def halfGapEstimate (K t a c α : ℝ) (v : ℂ → ℝ) :=
  ∀ r ∈ Icc (Real.sqrt t) (2*Real.sqrt t),
    let Q := fun z => v z - articleHalfGapPrincipal a c z
    MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
    scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
      K*a*|Real.log t|^2*r^2

theorem eventually_gap_size {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a c α : ℝ) (v : ℂ → ℝ),
      0 < a → a ≤ K*t → |c| ≤ K*a → halfGapEstimate K t a c α v →
      ∀ z ∈ complexHalfAnnulus (Real.sqrt t) (4*Real.sqrt t), a ≤ v z ∧ v z ≤ ‖z‖ + 2*a := by
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have hlog : Tendsto (fun t => Real.log t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  filter_upwards [self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (show 0 < 2/(Real.exp 3*K) by positivity)),
    hlim.eventually (gt_mem_nhds (show 0 < 1/(4*(3+K)) by positivity)),
    (hlog.pow 2).eventually (gt_mem_nhds (show (0:ℝ)^2 < 1/(4*K) by
      rw [zero_pow (by decide : 2 ≠ 0)]; positivity))]
    with t ht h1 h2 h3 a c α v ha haw hc hv z hz
  change 0 < t at ht
  have hp := Real.sqrt_pos.mpr ht
  have hsq := Real.sq_sqrt ht.le
  change Real.sqrt t < _ at h1 h2
  change (Real.log t * Real.sqrt t)^2 < _ at h3
  have H := (lt_div_iff₀ (by positivity : 0 < Real.exp 3*K)).mp h1
  have Hlog : Real.exp 3*a ≤ 2*‖z‖ := by
    rw [← hsq] at haw
    linarith [mul_le_mul_of_nonneg_left haw (Real.exp_pos 3).le,
      mul_lt_mul_of_pos_left H hp,hz.1.1]
  have Hsmall : (3+K)*‖z‖ ≤ 1 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 4*(3+K))).mp h2,
      mul_le_mul_of_nonneg_left hz.1.2 (show 0 ≤ 3+K by positivity)]
  obtain ⟨r,hr,hrz⟩ : ∃ r ∈ Icc (Real.sqrt t) (2*Real.sqrt t),
      z ∈ complexHalfAnnulus r (2*r) := by
    rcases le_total ‖z‖ (2*Real.sqrt t) with h | h
    · exact ⟨_,⟨le_rfl,by linarith⟩,⟨hz.1.1,h⟩,hz.2⟩
    · exact ⟨_,⟨by linarith,le_rfl⟩,⟨h,by linarith [hz.1.2]⟩,hz.2⟩
  have he := (point_bound (hv r hr).1 hrz).trans (hv r hr).2
  have hbig : K*a*|Real.log t|^2*r^2 ≤ a := by
    have h4 := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp h3
    have h5 := pow_le_pow_left₀ (hp.le.trans hr.1) hr.2 2
    rw [sq_abs]
    linarith [mul_le_mul_of_nonneg_left h5
      (show 0 ≤ K*a*(Real.log t)^2 by positivity),mul_lt_mul_of_pos_left h4 ha]
  constructor
  · linarith [(abs_le.mp (he.trans hbig)).1,principal_lower ha hK hc hz.2 Hlog Hsmall]
  · linarith [(abs_le.mp (he.trans hbig)).2,principal_upper ha hK hc hz.2 (hp.trans_le hz.1.1) Hsmall]

theorem eventually_gap_lower {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a c α : ℝ) (v : ℂ → ℝ),
      0 < a → a ≤ K*t → |c| ≤ K*a → halfGapEstimate K t a c α v →
      ∀ z ∈ complexHalfAnnulus (Real.sqrt t) (4*Real.sqrt t), a ≤ v z := by
  filter_upwards [eventually_gap_size hK] with t H a c α v ha haw hc hv z hz
  exact (H a c α v ha haw hc hv z hz).1

/-- Direct transfer from the matching-window estimate with L = 5/2.
The entire closed radial interval is covered, including both edge rays. -/
theorem halfGapEstimate_of_window {K E t a c α U : ℝ} {v : ℂ → ℝ}
    (ht : 0 < t) (ha : 0 < a) (hK : E * (4+2*Real.log (5/2)) ≤ K)
    (hu : (5/2)*articleInitialErrorMatchingRadius t ≤ U)
    (h : ∀ r, articleInitialErrorMatchingRadius t / (5/2) ≤ r → r ≤ U →
      let Q := fun z => v z - articleHalfGapPrincipal a c z
      MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
        E*a*((4+2*Real.log (5/2))*|Real.log t|^2)*r^2) :
    halfGapEstimate K t a c α v := by
  intro r hr
  unfold articleInitialErrorMatchingRadius articleInitialErrorRho at hu h
  have hh := h r (by linarith [hr.1]) (by linarith [hr.2,Real.sqrt_pos.mpr ht])
  refine ⟨hh.1,hh.2.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ a*|Real.log t|^2*r^2 by positivity)]

def gapPlane (v : ℂ → ℝ) (x : ℝ × ℝ) := v ⟨x.1,x.2⟩


end SteklovLean.Realization.Finite.BridgeScale
