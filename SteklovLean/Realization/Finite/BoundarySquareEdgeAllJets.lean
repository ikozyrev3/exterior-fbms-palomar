module

public import SteklovLean.Realization.Finite.BoundaryDampedSquareScaledDerivatives
public import SteklovLean.Realization.Finite.BoundaryGapClosedJets
public import SteklovLean.Realization.Finite.BoundarySquareSmoothCancellation
public import SteklovLean.Realization.Finite.ScaledHolderIsometry

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- Bounds for every finite genuine jet on the open side pass to the
within-domain jets on the straight edge of a closed half-annulus. -/
theorem halfAnnulus_within_jets_from_open
    {ρ R r B : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {F P : ℂ → ℝ} {z : ℂ} (n : ℕ)
    (hz : z ∈ complexHalfAnnulus ρ R) (hlo : ρ < ‖z‖) (hhi : ‖z‖ < R)
    (hF : ContDiffOn ℝ n F (complexHalfAnnulus ρ R))
    (heq : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re → F w = P w)
    (hbound : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re →
      ContDiffAt ℝ n P w ∧ ∀ j ≤ n, r^j*‖iteratedFDeriv ℝ j P w‖ ≤ B) :
    ∀ j ≤ n, r^j*‖iteratedFDerivWithin ℝ j F (complexHalfAnnulus ρ R) z‖ ≤ B := by
  let S := complexHalfAnnulus ρ R
  have hU : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hρ hρR
  have hnorm : ∀ᶠ w : ℂ in 𝓝 z, ρ < ‖w‖ ∧ ‖w‖ < R :=
    (continuous_norm.continuousAt.eventually (eventually_gt_nhds hlo)).and
      (continuous_norm.continuousAt.eventually (eventually_lt_nhds hhi))
  have hopen : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re →
      w ∈ S ∧ ∀ j ≤ n, r^j*‖iteratedFDerivWithin ℝ j F S w‖ ≤ B := by
    filter_upwards [hnorm,heq.eventually_nhds,hbound] with w hw he hb hpos
    have hwS : w ∈ S := ⟨⟨hw.1.le,hw.2.le⟩,hpos.le⟩
    have heq' : F =ᶠ[𝓝 w] P := by
      filter_upwards [he,(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos] with y hy hypos
      exact hy hypos
    have hPw := hb hpos
    have hFw : ContDiffAt ℝ n F w := hPw.1.congr_of_eventuallyEq heq'
    refine ⟨hwS,?_⟩
    intro j hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (hFw.of_le (by exact_mod_cast hj)) hwS,
      (heq'.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hPw.2 j hj
  intro j hj
  have hjcont : ContinuousWithinAt
      (fun w : ℂ => r^j*‖iteratedFDerivWithin ℝ j F S w‖) S z := by
    exact continuousWithinAt_const.mul ((hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hU z hz).norm)
  apply halfPlane_limit_le_of_open_side hz.2 hjcont continuousAt_const
  filter_upwards [hopen] with w hw hpos
  exact ⟨(hw hpos).1,(hw hpos).2 j hj⟩

/-- Away from the pole, the actual damped square series has an ambient
smooth germ agreeing with it on the closed physical side. -/
theorem boundaryDampedSquareSeries_edge_smooth_germ :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, q.1 = 0 → q.2 ≠ 0 →
      ∃ F : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ F q ∧
        ∀ᶠ x : ℝ × ℝ in 𝓝 q, 0 ≤ x.1 → F x = boundaryDampedSquareSeries x.1 x.2 := by
  obtain ⟨hR,hgerm⟩ := boundaryDampedSquareSeries_smooth_residual_germ
  filter_upwards [hgerm.eventually_nhds] with q hq hq1 hq2
  let σ : ℝ := if 0 < q.2 then 1 else -1
  let F : ℝ × ℝ → ℝ := fun x => boundaryDampedSquareSeries 0 0 +
    x.1*Real.log (Real.sqrt (x.1^2+x.2^2)) +
    ArticleHalfCorrectionBoundary.edgeCorrection 1 σ x.1 x.2 +
    x.2^2/4-x.1^2/4 + boundarySquareSmoothRemainder x
  have hp : 0 < q.1^2+q.2^2 := by positivity
  have hr : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => Real.sqrt (x.1^2+x.2^2)) q :=
    (show ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => x.1^2+x.2^2) q by fun_prop).sqrt hp.ne'
  have hF : ContDiffAt ℝ ∞ F q := by
    dsimp [F]
    exact ((((contDiffAt_const.add (contDiffAt_fst.mul (hr.log (Real.sqrt_pos.mpr hp).ne'))).add
      (ArticleHalfCorrectionBoundary.edgeCorrection_contDiffAt 1 σ q hq2)).add
      ((contDiffAt_snd.pow 2).div_const 4)).sub ((contDiffAt_fst.pow 2).div_const 4)).add hR.contDiffAt
  refine ⟨F,hF,?_⟩
  have hsign : ∀ᶠ x : ℝ × ℝ in 𝓝 q, (if 0 < x.2 then (1:ℝ) else -1) = σ := by
    by_cases hp : 0 < q.2
    · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with x hx
      simp [σ,hp,hx]
    · have hn : q.2 < 0 := lt_of_le_of_ne (le_of_not_gt hp) hq2
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hn] with x hx
      have hx' : ¬ 0 < x.2 := not_lt_of_ge hx.le
      simp [σ,hp,hx']
  filter_upwards [hq,hsign] with x hx hs hside
  have he := hx hside
  dsimp [F]
  simpa only [boundaryPoleNativeHalfTail,hs] using he.symm

/-- The literal series is smooth within the closed physical half-plane at
all sufficiently near nonzero points, including both boundary rays. -/
theorem boundaryDampedSquareSeries_punctured_halfPlane_contDiffWithin :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ContDiffWithinAt ℝ ∞ (fun x : ℝ × ℝ => boundaryDampedSquareSeries x.1 x.2)
        {x : ℝ × ℝ | 0 ≤ x.1} q := by
  filter_upwards [boundaryDampedSquareSeries_edge_smooth_germ] with q hq hne hside
  by_cases hpos : 0 < q.1
  · exact (boundaryDampedSquareSeries_joint_contDiffAt_allOrders hpos).contDiffWithinAt
  · have hq1 : q.1 = 0 := le_antisymm (le_of_not_gt hpos) hside
    have hq2 : q.2 ≠ 0 := by
      intro h
      apply hne
      exact Prod.ext hq1 h
    obtain ⟨F,hF,he⟩ := hq hq1 hq2
    apply hF.contDiffWithinAt.congr_of_eventuallyEq_of_mem
    · filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hs
      exact (hx hs).symm
    · exact hside

/-- Multiplying the centered actual square series by any smooth coefficient
preserves all finite one-sided jets on the punctured physical half-plane. -/
theorem boundaryDampedSquareSeries_weighted_punctured_halfPlane_contDiffWithin
    (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ContDiffWithinAt ℝ n
        (fun x : ℝ × ℝ => f x*(boundaryDampedSquareSeries x.1 x.2-boundaryDampedSquareSeries 0 0))
        {x : ℝ × ℝ | 0 ≤ x.1} q := by
  obtain ⟨U,hU,hfU⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨V,hVU,hVopen,h0V⟩ := _root_.mem_nhds_iff.mp hU
  filter_upwards [hVopen.mem_nhds h0V, boundaryDampedSquareSeries_punctured_halfPlane_contDiffWithin] with q hqV hq hne hside
  have hfq : ContDiffAt ℝ n f q := (hfU q (hVU hqV)).contDiffAt (Filter.mem_of_superset (hVopen.mem_nhds hqV) hVU)
  exact hfq.contDiffWithinAt.mul ((hq hne hside).of_le (by simp) |>.sub contDiffWithinAt_const)


end SteklovLean.Realization.Finite
