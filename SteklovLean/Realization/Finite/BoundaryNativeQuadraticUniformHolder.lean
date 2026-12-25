module

public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.BoundaryNativeQuadraticUniformPhysical
public import SteklovLean.Realization.Finite.BoundarySquareEdgeAllJets
public import SteklovLean.Realization.Finite.BridgeAnnulusHolderFromJets

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Uniform transfer including both straight edges. The native first jet
has already been subtracted before the change of coordinates. -/
theorem nativeQuadraticFamily_criticalBranch_closed_holder
    (U : ℝ → Real.Angle → ℝ × ℝ → ℝ)
    (hF : ∀ n : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.1 →
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
        ContDiffAt ℝ n (U d φ) q ∧ ∀ j ≤ n,
          ‖q‖^j*‖iteratedFDeriv ℝ j (U d φ) q‖ ≤ A*‖q‖^2*(1+|Real.log ‖q‖|))
    (hs : ∀ n : ℕ, ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
        ContDiffWithinAt ℝ n (U d φ) {x | 0 ≤ x.1} q)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let F := U d φ
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let P := fun z : ℂ => F (W (z.re,z.im))
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      ∀ r : ℝ, 0 < r → r < δ →
        MemScaledHolder (complexHalfAnnulus r (2*r)) k α r P ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P ≤ K*r^2*(1+|Real.log r|) := by
  obtain ⟨R,ε,C,hR,hε,hC,hfamily⟩ := nativeQuadraticFamily_criticalBranch_physical_uniform_jets U hF (k+1)
  obtain ⟨η,hη,hlocal⟩ := Metric.mem_nhds_iff.mp (hs (k+1))
  let δ := min (ε/4) (min (η/16) (1/4))
  let N := 9*(4:ℝ)^(k+1)*C*(2+|Real.log 4|)
  let K := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨R,δ,K,hR,hδ,by dsimp [K]; positivity,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let F := U d φ
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let L : ℂ →L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM.toContinuousLinearMap
  let P := (F ∘ W) ∘ L
  have hW := hfamily d hd hdhalf φ
  have hδε : δ ≤ ε/4 := min_le_left _ _
  refine ⟨?_,?_⟩
  · intro x hx
    have hh := hW x (Metric.closedBall_subset_closedBall (show δ ≤ ε by linarith) hx)
    exact ⟨hh.1,hh.2.1⟩
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    simpa [L,Prod.norm_def,Real.norm_eq_abs] using
      (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
  have hLnorm (z : ℂ) : ‖L z‖ ≤ ‖z‖ := by
    exact (L.le_opNorm z).trans (by nlinarith [norm_nonneg z])
  have hLlower (z : ℂ) : ‖z‖ ≤ 2*‖L z‖ := by
    have hr : |z.re| ≤ ‖L z‖ := by simpa [L,Real.norm_eq_abs] using norm_fst_le (L z)
    have hi : |z.im| ≤ ‖L z‖ := by simpa [L,Real.norm_eq_abs] using norm_snd_le (L z)
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  intro r hr hre
  have hrη : δ ≤ η/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : δ ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  let S := complexHalfAnnulus (r/2) (3*r)
  let T := complexHalfAnnulus r (2*r)
  let B := N*r^2*(1+|Real.log r|)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hx (z : ℂ) (hz : ‖z‖ ≤ 3*r) : L z ∈ Metric.closedBall (0:ℝ × ℝ) ε := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [hLnorm z]
  have hS : ContDiffOn ℝ (k+1) P S := by
    intro z hz
    have hh := hW (L z) (hx z hz.1.2)
    have hq : ‖W (L z)‖ ≤ 4*‖L z‖ := hh.2.1
    have hne : W (L z) ≠ 0 := by
      intro he
      have h0 : H (W 0) = 0 ∧ ‖W 0‖ ≤ 4*‖(0:ℝ × ℝ)‖ :=
        ⟨(hW 0 (mem_closedBall_self hε.le)).1,(hW 0 (mem_closedBall_self hε.le)).2.1⟩
      have he0 : W 0 = 0 := norm_le_zero_iff.mp (by simpa using h0.2)
      have hez : L z = 0 := by
        calc
          _ = H (W (L z)) := hh.1.symm
          _ = H (W 0) := by rw [he,he0]
          _ = _ := h0.1
      have hl := hLlower z
      rw [hez,norm_zero] at hl
      linarith [hz.1.1]
    have hsmall : W (L z) ∈ Metric.ball (0:ℝ × ℝ) η := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith [hLnorm z,hz.1.2]
    have hf := hlocal hsmall hne (hh.2.2.2.1.mpr hz.2) d hd hdhalf φ
    have hw : ContDiffAt ℝ (k+1) W (L z) := hh.2.2.1
    have hm : MapsTo (W ∘ L) S {x | 0 ≤ x.1} :=
      fun y hy => (hW (L y) (hx y hy.1.2)).2.2.2.1.mpr hy.2
    change ContDiffWithinAt ℝ (k+1) (F ∘ (W ∘ L)) S z
    exact hf.comp z (hw.comp z L.contDiff.contDiffAt).contDiffWithinAt hm
  have hwide (w : ℂ) (hw : 0 < w.re) (hlo : r/2 ≤ ‖w‖) (hhi : ‖w‖ ≤ 3*r) :
      ContDiffAt ℝ (k+1) P w ∧ ∀ j ≤ k+1, r^j*‖iteratedFDeriv ℝ j P w‖ ≤ B := by
    have hj := (hW (L w) (hx w hhi)).2.2.2.2 hw
    have hf : ContDiffAt ℝ (k+1) (F ∘ W) (L w) := hj.1
    have hlow : r/4 ≤ ‖L w‖ := by linarith [hLlower w]
    have hhi' := (hLnorm w).trans hhi
    have hlw := Real.log_nonpos (norm_nonneg (L w)) (show ‖L w‖ ≤ 1 by linarith)
    have hlr := Real.log_nonpos hr.le (show r ≤ 1 by linarith)
    have hlog := Real.log_le_log (by positivity : 0 < r/4) hlow
    rw [Real.log_div hr.ne' (by norm_num : (4:ℝ) ≠ 0)] at hlog
    have hweight : 1+|Real.log ‖L w‖| ≤ (2+|Real.log 4|)*(1+|Real.log r|) := by
      rw [abs_of_nonpos hlw,abs_of_nonpos hlr]
      nlinarith [le_abs_self (Real.log 4),abs_nonneg (Real.log 4),
        mul_nonneg (abs_nonneg (Real.log 4)) (neg_nonneg.mpr hlr)]
    have hsq : ‖L w‖^2 ≤ 9*r^2 := by nlinarith [sq_nonneg (3*r-‖L w‖),norm_nonneg (L w)]
    refine ⟨hf.comp w L.contDiff.contDiffAt,?_⟩
    intro j hjn
    have hpow : r^j ≤ (4:ℝ)^(k+1)*‖L w‖^j := by
      calc
        _ ≤ (4*‖L w‖)^j := pow_le_pow_left₀ hr.le (by linarith) _
        _ = (4:ℝ)^j*‖L w‖^j := mul_pow _ _ _
        _ ≤ (4:ℝ)^(k+1)*‖L w‖^j := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjn) (pow_nonneg (norm_nonneg _) _)
    have hprod : ‖L w‖^2*(1+|Real.log ‖L w‖|) ≤
        (9*r^2)*((2+|Real.log 4|)*(1+|Real.log r|)) :=
      mul_le_mul hsq hweight (by positivity) (by positivity)
    have hp := BridgeScale.finite_linear_pullback_jet_bound L j w (hf.of_le (by exact_mod_cast hjn))
    have hb : ‖iteratedFDeriv ℝ j P w‖ ≤ ‖iteratedFDeriv ℝ j (F ∘ W) (L w)‖ :=
      hp.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))
    calc
      _ ≤ r^j*‖iteratedFDeriv ℝ j (F ∘ W) (L w)‖ := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ ((4:ℝ)^(k+1)*‖L w‖^j)*‖iteratedFDeriv ℝ j (F ∘ W) (L w)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ (4:ℝ)^(k+1)*(C*‖L w‖^2*(1+|Real.log ‖L w‖|)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hj.2 j hjn) (by positivity)
      _ ≤ (4:ℝ)^(k+1)*(C*((9*r^2)*((2+|Real.log 4|)*(1+|Real.log r|)))) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hC.le) (show 0 ≤ (4:ℝ)^(k+1) by positivity)
      _ = _ := by dsimp [B,N]; ring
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
      exact hwide w hwpos hwlo.le hwhi.le
    have heqz : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re → P w = P w := Filter.Eventually.of_forall (by simp)
    have hb := halfAnnulus_within_jets_from_open (half_pos hr) (by linarith : r/2 < 3*r)
      (k+1) hzS hzlo hzhi hS heqz hboundz j hj
    rw [iteratedFDerivWithin_subset hsub hUT hUS (hS.of_le (by exact_mod_cast hj)) hz]
    exact hb
  have hm := wide_halfAnnulus_scaled_holder_from_jets (Λ := 2) (k := k)
    (by norm_num) hα hα1 hr hB hT (by simpa using hjets)
  refine ⟨hm.1,?_⟩
  change scaledHolderNorm T k α r P ≤ K*r^2*(1+|Real.log r|)
  have hh := hm.2
  dsimp [B,K] at hh ⊢
  convert hh using 1 <;> norm_num <;> ring


end SteklovLean.Realization.Finite
