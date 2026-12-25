module

public import SteklovLean.Realization.Finite.ArticleForcedFullCollar
public import SteklovLean.Realization.Finite.BridgeFullPrincipal
public import SteklovLean.Realization.Finite.PhysicalRadiusLogarithm

@[expose] public section

/-! Separation from the full gap expansion on the matching annulus. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

theorem fullGraph_point_bound {n : ℕ} {S : Set (ℝ × ℝ)} {r α : ℝ} {f : ℝ × ℝ → ℝ}
    (h : MemScaledHolder S n α r f) {z : ℝ × ℝ} (hz : z ∈ S) :
    |f z| ≤ scaledHolderNorm S n α r f := by
  have H := (mul_le_mul' (le_refl (ENNReal.ofReal (r^0)))
    (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ 0 f S) z hz)).trans
      (weighted_jet_sup_le_eScaledHolderNorm S n 0 α r f (by simp))
  have he := ENNReal.toReal_mono h.2.2.2.2.ne H
  simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs,scaledHolderNorm] using he

theorem full_principal_lower {a b c K : ℝ} (ha : 0 < a)
    (hc : |b|+|c| ≤ K*a) {x : ℝ × ℝ}
    (hlog : Real.exp 3 * a ≤ 2*physicalRadiusFlatDisplacement x)
    (hsmall : (3+K)*physicalRadiusFlatDisplacement x ≤ 1) :
    2*a ≤ fullGapPrincipal a b c x := by
  have H : Real.exp 3 ≤ 2/a*physicalRadiusFlatDisplacement x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]; exact hlog
  have hL : 3 ≤ Real.log (2/a*physicalRadiusFlatDisplacement x) := by
    simpa using Real.log_le_log (Real.exp_pos 3) H
  let r := physicalRadiusFlatDisplacement x
  have hp : 0 ≤ r := physicalRadiusFlatDisplacement_nonneg x
  have h := (physicalRadiusFlatDisplacement_norm_bounds x).1
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hlin : |b*x.1+c*x.2| ≤ K*a*r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul_of_nonneg_left (max_le_iff.mp h).1 (abs_nonneg b),
      mul_le_mul_of_nonneg_left (max_le_iff.mp h).2 (abs_nonneg c),
      mul_le_mul_of_nonneg_right hc hp]
  unfold fullGapPrincipal articleCatenoidLogTail
  linarith [mul_le_mul_of_nonneg_left hL ha.le,(abs_le.mp hlin).1,
    mul_le_mul_of_nonneg_left hsmall ha.le,mul_nonneg ha.le hp]

def fullGapEstimate (K t a b c α : ℝ) (v : ℝ × ℝ → ℝ) :=
  ∀ r ∈ Icc (Real.sqrt t) (2*Real.sqrt t),
    let Q := fun z => v z - fullGapPrincipal a b c z
    MemScaledHolder (tangentRing r) 4 α r Q ∧
    scaledHolderNorm (tangentRing r) 4 α r Q ≤
      K*a*|Real.log t|^2*r^2

set_option maxHeartbeats 650000 in
theorem eventually_full_gap_size {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c α : ℝ) (v : ℝ × ℝ → ℝ),
      0 < a → a ≤ K*t → |b|+|c| ≤ K*a → fullGapEstimate K t a b c α v →
      ∀ z ∈ fullAnnulus (Real.sqrt t), a ≤ v z ∧ v z ≤ 2*physicalRadiusFlatDisplacement z + a := by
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
    with t ht h1 h2 h3 a b c α v ha haw hc hv z hz
  change 0 < t at ht
  have hp := Real.sqrt_pos.mpr ht
  have hsq := Real.sq_sqrt ht.le
  change Real.sqrt t < _ at h1 h2
  change (Real.log t * Real.sqrt t)^2 < _ at h3
  have hzr : physicalRadiusFlatDisplacement z ∈ Icc (Real.sqrt t) (4*Real.sqrt t) :=
    ⟨(Real.le_sqrt hp.le ((sq_nonneg _).trans hz.1)).mpr hz.1,
      Real.sqrt_le_iff.mpr ⟨by positivity,hz.2⟩⟩
  have H := (lt_div_iff₀ (by positivity : 0 < Real.exp 3*K)).mp h1
  have Hlog : Real.exp 3*a ≤ 2*physicalRadiusFlatDisplacement z := by
    rw [← hsq] at haw
    linarith [mul_le_mul_of_nonneg_left haw (Real.exp_pos 3).le,
      mul_lt_mul_of_pos_left H hp,hzr.1]
  have Hsmall : (3+K)*physicalRadiusFlatDisplacement z ≤ 1 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 4*(3+K))).mp h2,
      mul_le_mul_of_nonneg_left hzr.2 (show 0 ≤ 3+K by positivity)]
  obtain ⟨r,hr,hrz⟩ : ∃ r ∈ Icc (Real.sqrt t) (2*Real.sqrt t),
      z ∈ tangentRing r := by
    rcases le_total (physicalRadiusFlatDisplacement z) (2*Real.sqrt t) with h | h
    · exact ⟨_,⟨le_rfl,by linarith⟩,hzr.1,h⟩
    · exact ⟨_,⟨by linarith,le_rfl⟩,h,by linarith [hzr.2]⟩
  have he := (fullGraph_point_bound (hv r hr).1 hrz).trans (hv r hr).2
  have hbig : K*a*|Real.log t|^2*r^2 ≤ a := by
    have h4 := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp h3
    have h5 := pow_le_pow_left₀ (hp.le.trans hr.1) hr.2 2
    rw [sq_abs]
    linarith [mul_le_mul_of_nonneg_left h5
      (show 0 ≤ K*a*(Real.log t)^2 by positivity),mul_lt_mul_of_pos_left h4 ha]
  constructor
  · linarith [(abs_le.mp (he.trans hbig)).1,full_principal_lower ha hc Hlog Hsmall]
  have hnorm := (physicalRadiusFlatDisplacement_norm_bounds z).1
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hnorm
  have hlin : b*z.1+c*z.2 ≤ a := by
    apply (le_abs_self _).trans
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hpos := hp.trans_le hzr.1
    linarith [mul_le_mul_of_nonneg_left (max_le_iff.mp hnorm).1 (abs_nonneg b),
      mul_le_mul_of_nonneg_left (max_le_iff.mp hnorm).2 (abs_nonneg c),
      mul_le_mul_of_nonneg_right hc hpos.le,mul_le_mul_of_nonneg_left Hsmall ha.le,
      mul_pos ha hpos]
  have hpos := hp.trans_le hzr.1
  have htail := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < 2/a*physicalRadiusFlatDisplacement z by positivity)) ha.le
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ ha.ne'] at htail
  have hupper : v z - fullGapPrincipal a b c z ≤ a := (abs_le.mp (he.trans hbig)).2
  unfold fullGapPrincipal articleCatenoidLogTail at hupper
  linarith

theorem eventually_full_gap_lower {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c α : ℝ) (v : ℝ × ℝ → ℝ),
      0 < a → a ≤ K*t → |b|+|c| ≤ K*a → fullGapEstimate K t a b c α v →
      ∀ z ∈ fullAnnulus (Real.sqrt t), a ≤ v z := by
  filter_upwards [eventually_full_gap_size hK] with t H a b c α v ha haw hc hv z hz
  exact (H a b c α v ha haw hc hv z hz).1


theorem fullGapEstimate_continuous {K t a b c α : ℝ} {v : ℝ × ℝ → ℝ}
    (ht : 0 < t) (ha : 0 < a) (hv : fullGapEstimate K t a b c α v) :
    ContinuousOn v (fullAnnulus (Real.sqrt t)) := by
  let ρ := Real.sqrt t
  have hp : 0 < ρ := Real.sqrt_pos.mpr ht
  have closed (r : ℝ) : IsClosed (tangentRing r) :=
    isClosed_Icc.preimage physicalRadiusFlatDisplacement_continuous
  have cont (r : ℝ) (hr : r ∈ Icc ρ (2*ρ)) : ContinuousOn v (tangentRing r) := by
    have H := (hv r hr).1.2.2.2.1.continuousOn
    have hP : ContinuousOn (fullGapPrincipal a b c) (tangentRing r) := by
      intro x hx
      have hn := hp.trans_le (hr.1.trans hx.1)
      have hL := (continuous_const.mul physicalRadiusFlatDisplacement_continuous).continuousAt
        (x := x) |>.log (show 2/a * physicalRadiusFlatDisplacement x ≠ 0 by positivity)
      unfold fullGapPrincipal articleCatenoidLogTail
      apply ContinuousAt.continuousWithinAt
      exact (continuousAt_const.mul hL).add (by fun_prop)
    exact (H.add hP).congr (fun x _ => (sub_add_cancel _ _).symm)
  apply ((cont ρ ⟨le_rfl,by linarith⟩).union_of_isClosed
    (cont (2*ρ) ⟨by linarith,le_rfl⟩) (closed _) (closed _)).mono
  intro x hx
  have h : physicalRadiusFlatDisplacement x ∈ Icc ρ (4*ρ) :=
    ⟨(Real.le_sqrt hp.le ((sq_nonneg _).trans hx.1)).mpr hx.1,
      Real.sqrt_le_iff.mpr ⟨by positivity,hx.2⟩⟩
  rcases le_total (physicalRadiusFlatDisplacement x) (2*ρ) with e | e
  · exact Or.inl ⟨h.1,e⟩
  · exact Or.inr ⟨e,by linarith [h.2]⟩


end SteklovLean.Realization.Finite.BridgeScale
