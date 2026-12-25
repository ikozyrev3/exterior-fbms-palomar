module

public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.BoundarySquareEdgeAllJets

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000


/-- A pointwise all-order quadratic-log estimate is uniform on the wider
physical half-annulus used for the edge limit. -/
theorem halfPlane_allJets_wide_scaled_bound (P : ℂ → ℝ) (n : ℕ) (C : ℝ) (hC : 0 < C)
    (hjet : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
      ContDiffAt ℝ n P z ∧ ∀ j ≤ n,
        ‖z‖^j*‖iteratedFDeriv ℝ j P z‖ ≤ C*‖z‖^2*(1+|Real.log ‖z‖|)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε → ∀ w : ℂ,
      0 < w.re → r/2 ≤ ‖w‖ → ‖w‖ ≤ 3*r →
      ContDiffAt ℝ n P w ∧ ∀ j ≤ n,
        r^j*‖iteratedFDeriv ℝ j P w‖ ≤
          (9*(2:ℝ)^n*C*(2+|Real.log 2|))*r^2*(1+|Real.log r|) := by
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp hjet
  let ε := min (δ/3) (1/3)
  refine ⟨ε,lt_min (by positivity) (by norm_num),?_⟩
  intro r hr hre w hw hlo hhi
  have hrδ : 3*r < δ := by have hh := lt_of_lt_of_le hre (min_le_left (δ/3) (1/3)); linarith
  have hr1 : 3*r < 1 := by have hh := lt_of_lt_of_le hre (min_le_right (δ/3) (1/3)); linarith
  have hwδ : dist w 0 < δ := by simpa [dist_zero_right] using hhi.trans_lt hrδ
  have hj := hlocal hwδ hw
  have hwpos : 0 < ‖w‖ := (half_pos hr).trans_le hlo
  have hw1 : ‖w‖ ≤ 1 := (hhi.trans_lt hr1).le
  have hlw : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hw1
  have hlr : Real.log r ≤ 0 := Real.log_nonpos hr.le (by linarith)
  have hlog : |Real.log ‖w‖| ≤ |Real.log r|+|Real.log 2| := by
    have hh := Real.log_le_log (half_pos hr) hlo
    rw [Real.log_div hr.ne' (by norm_num : (2:ℝ) ≠ 0)] at hh
    rw [abs_of_nonpos hlw,abs_of_nonpos hlr]
    linarith [le_abs_self (Real.log 2)]
  have hweight : 1+|Real.log ‖w‖| ≤ (2+|Real.log 2|)*(1+|Real.log r|) := by
    nlinarith [hlog,abs_nonneg (Real.log r),abs_nonneg (Real.log 2),mul_nonneg (abs_nonneg (Real.log 2)) (abs_nonneg (Real.log r))]
  have hsq : ‖w‖^2 ≤ 9*r^2 := by nlinarith [sq_nonneg (3*r-‖w‖),norm_nonneg w]
  refine ⟨hj.1,?_⟩
  intro j hjn
  have hpow : r^j ≤ (2:ℝ)^n*‖w‖^j := by
    calc
      _ ≤ (2*‖w‖)^j := pow_le_pow_left₀ hr.le (by linarith) _
      _ = (2:ℝ)^j*‖w‖^j := mul_pow _ _ _
      _ ≤ (2:ℝ)^n*‖w‖^j := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjn) (pow_nonneg hwpos.le _)
  have hprod : ‖w‖^2*(1+|Real.log ‖w‖|) ≤
      (9*r^2)*((2+|Real.log 2|)*(1+|Real.log r|)) :=
    mul_le_mul hsq hweight (by positivity) (by positivity)
  calc
    _ ≤ ((2:ℝ)^n*‖w‖^j)*‖iteratedFDeriv ℝ j P w‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (2:ℝ)^n*(C*‖w‖^2*(1+|Real.log ‖w‖|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hj.2 j hjn) (by positivity)
    _ ≤ (2:ℝ)^n*(C*((9*r^2)*((2+|Real.log 2|)*(1+|Real.log r|)))) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hC.le) (show 0 ≤ (2:ℝ)^n by positivity)
    _ = _ := by ring

/-- All open-side scaled jets and finite smoothness up to the edge imply
the full scaled Hölder estimate on the closed physical half-annulus. -/
theorem halfPlane_allJets_closed_holder {P : ℂ → ℝ} {C α : ℝ} (k : ℕ)
    (hC : 0 < C) (hα : 0 < α) (hα1 : α < 1)
    (hjet : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
      ContDiffAt ℝ (k+1) P z ∧ ∀ j ≤ k+1,
        ‖z‖^j*‖iteratedFDeriv ℝ j P z‖ ≤ C*‖z‖^2*(1+|Real.log ‖z‖|))
    (hsmooth : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ContDiffOn ℝ (k+1) P (complexHalfAnnulus (r/2) (3*r))) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r P ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P ≤
        K*r^2*(1+|Real.log r|) := by
  obtain ⟨ε₁,hε₁,hwide⟩ := halfPlane_allJets_wide_scaled_bound P (k+1) C hC hjet
  obtain ⟨ε₂,hε₂,hs⟩ := hsmooth
  let ε := min ε₁ ε₂
  let K := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*(9*(2:ℝ)^(k+1)*C*(2+|Real.log 2|))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨ε,K,lt_min hε₁ hε₂,hK,?_⟩
  intro r hr hre
  have hr₁ : r < ε₁ := lt_of_lt_of_le hre (min_le_left _ _)
  have hr₂ : r < ε₂ := lt_of_lt_of_le hre (min_le_right _ _)
  let S := complexHalfAnnulus (r/2) (3*r)
  let T := complexHalfAnnulus r (2*r)
  let B := (9*(2:ℝ)^(k+1)*C*(2+|Real.log 2|))*r^2*(1+|Real.log r|)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS : ContDiffOn ℝ (k+1) P S := hs r hr hr₂
  have hsub : T ⊆ S := by
    intro z hz
    rcases hz with ⟨⟨hz1,hz2⟩,hz3⟩
    exact ⟨⟨by linarith,by linarith⟩,hz3⟩
  have hUT : UniqueDiffOn ℝ T := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hUS : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn (half_pos hr) (by linarith)
  have hT : ContDiffOn ℝ (k+1) P T := hS.mono hsub
  have hjets : ∀ j ≤ k+1, ∀ z ∈ T, r^j*‖iteratedFDerivWithin ℝ j P T z‖ ≤ B := by
    intro j hj z hz
    have hzS : z ∈ S := hsub hz
    have hzlo : r/2 < ‖z‖ := by have hh := hz.1.1; linarith
    have hzhi : ‖z‖ < 3*r := by have hh := hz.1.2; linarith
    have hboundz : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re →
        ContDiffAt ℝ (k+1) P w ∧ ∀ j ≤ k+1,
          r^j*‖iteratedFDeriv ℝ j P w‖ ≤ B := by
      filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds hzlo),
        continuous_norm.continuousAt.eventually (eventually_lt_nhds hzhi)] with w hwlo hwhi hwpos
      exact hwide r hr hr₁ w hwpos hwlo.le hwhi.le
    have heqz : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re → P w = P w := Filter.Eventually.of_forall (by simp)
    have hb := halfAnnulus_within_jets_from_open (half_pos hr) (by linarith : r/2 < 3*r)
      (k+1) hzS hzlo hzhi hS heqz hboundz j hj
    rw [iteratedFDerivWithin_subset hsub hUT hUS (hS.of_le (by exact_mod_cast hj)) hz]
    exact hb
  have hm := wide_halfAnnulus_scaled_holder_from_jets (Λ := 2) (k := k)
    (by norm_num) hα hα1 hr hB hT (by simpa using hjets)
  refine ⟨hm.1,?_⟩
  have hh := hm.2
  dsimp [B,K] at *
  convert hh using 1 <;> norm_num <;> ring


end SteklovLean.Realization.Finite
