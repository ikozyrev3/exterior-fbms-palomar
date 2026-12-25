module

public import SteklovLean.Realization.Finite.BoundaryCubicCenteredJets
public import SteklovLean.Realization.Finite.BoundarySquarePhysicalClosedHolder
public import SteklovLean.Realization.Finite.ScaledHolderOpenRestriction
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- Multiplication by any smooth coefficient preserves the genuine
 quadratic-logarithmic weighted open-side jets. -/
theorem smoothGerm_mul_quadraticLog_open_jets (Q P : ℂ → ℝ)
    (hQ : ContDiffAt ℝ ∞ Q 0) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hP : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → ContDiffAt ℝ n P z ∧ ∀ j ≤ n,
      ‖z‖^j*‖iteratedFDeriv ℝ j P z‖ ≤ B*‖z‖^2*(1+|Real.log ‖z‖|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
      ContDiffAt ℝ n (fun x => Q x*P x) z ∧ ∀ j ≤ n,
        ‖z‖^j*‖iteratedFDeriv ℝ j (fun x => Q x*P x) z‖ ≤ C*‖z‖^2*(1+|Real.log ‖z‖|) := by
  obtain ⟨ε,A,hε,hA,hQjets⟩ := smoothGerm_finite_jets_bound Q hQ n
  let C : ℝ := (2:ℝ)^n*A*B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hP,Metric.ball_mem_nhds (0:ℂ) hε,
    Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hzP hzQ hz1 hside
  have hz1' : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa [Metric.mem_ball,dist_zero_right] using hz1).le
  have hq := hQjets z hzQ
  have hp := hzP hside
  have hQs : ContDiffAt ℝ n Q z := hq.1.of_le (by simp)
  refine ⟨hQs.mul hp.1,?_⟩
  intro j hj
  obtain ⟨u,hu,hfu⟩ := hQs.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨v,hv,hsv⟩ := hp.1.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨U,hUu,hUopen,hzU⟩ := _root_.mem_nhds_iff.mp hu
  obtain ⟨V,hVv,hVopen,hzV⟩ := _root_.mem_nhds_iff.mp hv
  let W := U ∩ V
  have hWopen : IsOpen W := hUopen.inter hVopen
  have hzW : z ∈ W := ⟨hzU,hzV⟩
  have hfW : ContDiffOn ℝ n Q W := hfu.mono (fun _ h => hUu h.1)
  have hPW : ContDiffOn ℝ n P W := hsv.mono (fun _ h => hVv h.2)
  have hprod := ScaledHolder.weighted_jet_mul_le W hWopen.uniqueDiffOn n hfW hPW
    (norm_nonneg z) hj hzW
  simp only [iteratedFDerivWithin_of_isOpen _ hWopen hzW] at hprod
  have hsum : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
      (‖z‖^i*‖iteratedFDeriv ℝ i Q z‖) * (‖z‖^(j-i)*‖iteratedFDeriv ℝ (j-i) P z‖)) ≤
      (2:ℝ)^j*A*(B*‖z‖^2*(1+|Real.log ‖z‖|)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
          A*(B*‖z‖^2*(1+|Real.log ‖z‖|)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hQi : ‖z‖^i*‖iteratedFDeriv ℝ i Q z‖ ≤ A := by
          calc
            _ ≤ 1*A := mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1')
              (hq.2 i (by omega)) (norm_nonneg _) (by norm_num)
            _ = A := one_mul _
        have hPi := hp.2 (j-i) (by omega)
        have hh := mul_le_mul hQi hPi (by positivity) hA.le
        have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ (j.choose i : ℝ) by positivity)
        simpa only [mul_assoc] using hh'
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.sum_mul]
        have hchoose : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2:ℝ)^j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hchoose]
  have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
  have hrest : 0 ≤ A*(B*‖z‖^2*(1+|Real.log ‖z‖|)) := by positivity
  have hlast := mul_le_mul_of_nonneg_right hpow hrest
  have hfinal : (2:ℝ)^j*A*(B*‖z‖^2*(1+|Real.log ‖z‖|)) ≤
      C*‖z‖^2*(1+|Real.log ‖z‖|) := by dsimp [C]; nlinarith
  exact hprod.trans (hsum.trans hfinal)

/-- A smooth coefficient preserves a quadratic-log scaled Holder bound
 on complete closed physical half-annuli at every finite order. -/
theorem smoothGerm_mul_quadraticLog_closed_holder (Q P : ℂ → ℝ)
    (hQ : ContDiffAt ℝ ∞ Q 0) (k : ℕ) {α B : ℝ} (hα : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hP : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → ContDiffAt ℝ (k+1) P z ∧ ∀ j ≤ k+1,
      ‖z‖^j*‖iteratedFDeriv ℝ j P z‖ ≤ B*‖z‖^2*(1+|Real.log ‖z‖|))
    (hs : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ContDiffOn ℝ (k+1) P (complexHalfAnnulus (r/2) (3*r))) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (fun z => Q z*P z) ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (fun z => Q z*P z) ≤
        C*r^2*(1+|Real.log r|) := by
  obtain ⟨C,hC,hjets⟩ := smoothGerm_mul_quadraticLog_open_jets Q P hQ (k+1) hB hP
  obtain ⟨ε,D,hε,hD,hQs⟩ := smoothGerm_finite_jets_bound Q hQ (k+1)
  obtain ⟨δ,hδ,hPs⟩ := hs
  have hproduct : ∃ t : ℝ, 0 < t ∧ ∀ r : ℝ, 0 < r → r < t →
      ContDiffOn ℝ (k+1) (fun z => Q z*P z) (complexHalfAnnulus (r/2) (3*r)) := by
    refine ⟨min (ε/3) δ,lt_min (by positivity) hδ,?_⟩
    intro r hr hrsmall
    have hrε : 3*r < ε := by have hh := hrsmall.trans_le (min_le_left (ε/3) δ); linarith
    have hrδ : r < δ := hrsmall.trans_le (min_le_right (ε/3) δ)
    have hq : ContDiffOn ℝ (k+1) Q (complexHalfAnnulus (r/2) (3*r)) := by
      intro z hz
      have hzε : z ∈ Metric.ball 0 ε := by
        have hh : ‖z‖ < ε := lt_of_le_of_lt hz.1.2 hrε
        simpa [Metric.mem_ball,dist_zero_right] using hh
      exact ((hQs z hzε).1.of_le (by simp)).contDiffWithinAt
    exact hq.mul (hPs r hr hrδ)
  exact halfPlane_allJets_closed_holder k hC hα hα1 hjets hproduct

/-- Exact decomposition of the actual inverse-cubic Robin contribution
 into its centered singular part and an explicit smooth first-order model. -/
theorem boundaryCubicPrincipalMode_centered_decomposition (c h φ : ℝ) :
    -boundaryCubicPrincipalCoefficient c (Real.artanh c+h) * boundaryDampedCosinePowerSeries 3 h φ =
      -boundaryCubicPrincipalCoefficient c (Real.artanh c+h) * boundaryCubicCenteredPrincipal (h,φ) +
      (-boundaryCubicPrincipalCoefficient c (Real.artanh c+h)) *
        (boundaryDampedCosinePowerSeries 3 0 0-boundaryDampedSquareSeries 0 0*h) := by
  dsimp [boundaryCubicCenteredPrincipal]
  ring


/-- The centered remainder of a smooth physical germ has quadratic scaled
 Holder norm on every sufficiently small closed physical half-annulus. -/
theorem smoothGerm_centered_closed_halfAnnulus_holder (Q : ℂ → ℝ)
    (hQ : ContDiffAt ℝ ∞ Q 0) (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (centeredAffineRemainder Q) ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (centeredAffineRemainder Q) ≤ C*r^2 := by
  obtain ⟨ε,C,hε,hC,hball⟩ := smoothGerm_scaledHolder_centered_quadratic Q hQ k hα hα1
  refine ⟨ε/3,9*C,by positivity,by positivity,?_⟩
  intro r hr hre
  have hrε : 3*r < ε := by linarith
  have hb := hball (3*r) (by positivity) hrε
  let S := complexHalfAnnulus r (2*r)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hsub : S ⊆ Metric.ball (0:ℂ) (3*r) := by
    intro z hz
    have hn : ‖z‖ ≤ 2*r := hz.1.2
    simpa [Metric.mem_ball,dist_zero_right] using (show ‖z‖ < 3*r by linarith)
  have hm := ScaledHolder.memScaledHolder_subset huniq Metric.isOpen_ball.uniqueDiffOn hsub hb.1
  have hn := (ScaledHolder.scaledHolderNorm_subset_le huniq Metric.isOpen_ball.uniqueDiffOn hsub hb.1).trans hb.2
  have hm' := hm.change_radius hr
  have hn' := ScaledHolder.scaledHolderNorm_radius_le hm hr (Λ := 1) le_rfl (by linarith : r ≤ 1*(3*r))
  refine ⟨hm',?_⟩
  calc
    _ ≤ scaledHolderNorm S k α (3*r) (centeredAffineRemainder Q) := by simpa using hn'
    _ ≤ C*(3*r)^2 := hn
    _ = (9*C)*r^2 := by ring

/-- The centered cubic mode has zero actual first jet at the pole. -/
theorem boundaryCubicCenteredPrincipal_center_hasFDerivWithinAt :
    HasFDerivWithinAt boundaryCubicCenteredPrincipal (0 : (ℝ × ℝ) →L[ℝ] ℝ)
      {q : ℝ × ℝ | 0 ≤ q.1} 0 := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ := -boundaryDampedSquareSeries 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hh := boundaryDampedCosinePowerSeries_three_center_hasFDerivWithinAt.sub
    ((hasFDerivWithinAt_const (𝕜 := ℝ) (boundaryDampedCosinePowerSeries 3 0 0) (0:ℝ × ℝ) {q | 0 ≤ q.1}).add
      L.hasFDerivAt.hasFDerivWithinAt)
  convert hh using 1
  · funext q
    simp [boundaryCubicCenteredPrincipal,L]
    ring
  · simp [L]


end SteklovLean.Realization.Finite
