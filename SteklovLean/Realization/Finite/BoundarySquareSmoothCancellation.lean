module

public import SteklovLean.CompactParameterSmoothIntegral
public import SteklovLean.Realization.Finite.BoundaryDampedSquareTwoVariable

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
local instance squareSmoothCancellationHessianNormedAddCommGroup :
    NormedAddCommGroup ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A smooth global angular truncation of the literal centered log
correction, equal to it on the angular unit interval. -/
def boundarySquareCorrectionCutoff : ℝ × ℝ → ℝ := fun q =>
  (show ContDiffBump (0:ℝ) from ⟨1,2,by norm_num,by norm_num⟩) q.2 *
    smoothLogarithmicPoleCorrection q

/-- The angular truncation avoids all nonphysical singularities while
retaining the exact correction on the unit strip. -/
theorem boundarySquareCorrectionCutoff_smooth : ContDiff ℝ ∞ boundarySquareCorrectionCutoff := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : |q.2| < (5/2:ℝ)
  · have hc := smoothLogarithmicPoleCorrection_contDiffAt_physical_strip q (by linarith [Real.pi_gt_three])
    have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => b q.2) q := b.contDiff.contDiffAt.comp q contDiffAt_snd
    exact hb.mul (hc.of_le (by simp))
  · have hq' : (2:ℝ) < |q.2| := by linarith
    have he : boundarySquareCorrectionCutoff =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [(isOpen_lt (continuous_const : Continuous (fun _ : ℝ × ℝ => (2:ℝ)))
        (continuous_snd.abs)).mem_nhds hq'] with x hx
      have hb : b x.2 = 0 := by
        apply b.zero_of_le_dist
        simpa [b,Real.dist_eq] using hx.le
      simp [boundarySquareCorrectionCutoff,b,hb]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- The fixed-domain integral is a genuine globally smooth function. -/
def boundarySquareSmoothRemainder (q : ℝ × ℝ) : ℝ :=
  q.1 * ∫ t in Icc (0:ℝ) 1, boundarySquareCorrectionCutoff (t*q.1,q.2)

/-- The exact residual after the logarithm and half-tail has a global smooth
extension near the marked point, rather than just a quadratic bound. -/
theorem boundaryDampedSquareSeries_smooth_residual_germ :
    ContDiff ℝ ∞ boundarySquareSmoothRemainder ∧
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 ≤ q.1 →
      boundaryDampedSquareSeries q.1 q.2 = boundaryDampedSquareSeries 0 0 +
        q.1*Real.log (Real.sqrt (q.1^2+q.2^2)) + boundaryPoleNativeHalfTail 1 q +
        q.2^2/4-q.1^2/4 + boundarySquareSmoothRemainder q := by
  have hF : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
      boundarySquareCorrectionCutoff (p.2*p.1.1,p.1.2)) := by
    apply boundarySquareCorrectionCutoff_smooth.comp
    fun_prop
  have hI := SteklovLean.CompactParameterSmoothIntegral.contDiff_integral (K := Icc (0:ℝ) 1)
    isCompact_Icc hF
  have hR : ContDiff ℝ ∞ boundarySquareSmoothRemainder := contDiff_fst.mul hI
  refine ⟨hR,?_⟩
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 0, |q.2| < 1 := by
    exact continuous_snd.continuousAt.abs.eventually (eventually_lt_nhds (by norm_num : |(0:ℝ × ℝ).2| < 1))
  filter_upwards [hnear] with q hq hqpos
  have hcut (t : ℝ) : boundarySquareCorrectionCutoff (t*q.1,q.2) =
      smoothLogarithmicPoleCorrection (t*q.1,q.2) := by
    let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    have hb : b q.2 = 1 := b.one_of_mem_closedBall (by
      simpa [b,mem_closedBall,Real.dist_eq] using hq.le)
    simp [boundarySquareCorrectionCutoff,b,hb]
  have hi : (∫ t in Icc (0:ℝ) 1, boundarySquareCorrectionCutoff (t*q.1,q.2)) =
      ∫ t in Icc (0:ℝ) 1, smoothLogarithmicPoleCorrection (t*q.1,q.2) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact hcut t
  have hscale := intervalIntegral.smul_integral_comp_mul_right
    (fun t : ℝ => smoothLogarithmicPoleCorrection (t,q.2)) (a := (0:ℝ)) (b := 1) q.1
  have hscale' : q.1*(∫ t in Icc (0:ℝ) 1, smoothLogarithmicPoleCorrection (t*q.1,q.2)) =
      ∫ t in (0:ℝ)..q.1, smoothLogarithmicPoleCorrection (t,q.2) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simpa [smul_eq_mul] using hscale
  have he := boundaryDampedSquareSeries_twoVariable_exact hqpos hq.le
  dsimp [boundarySquareSmoothRemainder]
  rw [hi,hscale']
  exact he

/-- The actual square-series residual after its radial logarithm and
half-tail has a smooth one-sided germ and bounded full Hessian up to the
punctured edge. -/
theorem boundaryDampedSquareSeries_singular_cancellation_hessian_bounded :
    let R : ℝ × ℝ → ℝ := fun q => boundaryDampedSquareSeries q.1 q.2 -
      q.1*Real.log (Real.sqrt (q.1^2+q.2^2)) - boundaryPoleNativeHalfTail 1 q
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 ≤ q.1 → G q = R q) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.1 →
        ContDiffAt ℝ 2 R q ∧ ‖fderiv ℝ (fderiv ℝ R) q‖ ≤ C := by
  dsimp only
  let R : ℝ × ℝ → ℝ := fun q => boundaryDampedSquareSeries q.1 q.2 -
    q.1*Real.log (Real.sqrt (q.1^2+q.2^2)) - boundaryPoleNativeHalfTail 1 q
  let G : ℝ × ℝ → ℝ := fun q => boundaryDampedSquareSeries 0 0 +
    q.2^2/4-q.1^2/4 + boundarySquareSmoothRemainder q
  obtain ⟨hR,hgerm⟩ := boundaryDampedSquareSeries_smooth_residual_germ
  have hG : ContDiff ℝ ∞ G := by
    dsimp [G]
    exact (((contDiff_const.add ((contDiff_snd.pow 2).div_const 4)).sub
      ((contDiff_fst.pow 2).div_const 4)).add hR)
  have heq : ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 ≤ q.1 → G q = R q := by
    filter_upwards [hgerm] with q hq hpos
    have hh := hq hpos
    dsimp [G,R]
    linarith
  let C := ‖fderiv ℝ (fderiv ℝ G) 0‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hH : ContinuousAt (fderiv ℝ (fderiv ℝ G)) 0 :=
    ((hG.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 0) (by simp)).continuous.continuousAt
  have hbound : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖fderiv ℝ (fderiv ℝ G) q‖ ≤ C :=
    (hH.norm.eventually (eventually_lt_nhds (show ‖fderiv ℝ (fderiv ℝ G) 0‖ < C by dsimp [C]; linarith))).mono
      (fun _ hh => hh.le)
  refine ⟨G,hG,heq,C,hC,?_⟩
  filter_upwards [heq.eventually_nhds,hbound] with q hq hb hpos
  have hlocal : G =ᶠ[𝓝 q] R := by
    filter_upwards [hq,(isOpen_lt continuous_const continuous_fst).mem_nhds hpos] with x hx hxpos
    exact hx hxpos.le
  have hlocalD : fderiv ℝ G =ᶠ[𝓝 q] fderiv ℝ R := by
    filter_upwards [hlocal.eventually_nhds] with x hx
    have hx' : G =ᶠ[𝓝 x] R := hx
    exact hx'.fderiv_eq (𝕜 := ℝ)
  have hHess := hlocalD.fderiv_eq (𝕜 := ℝ)
  refine ⟨(hG.contDiffAt.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).congr_of_eventuallyEq hlocal.symm,?_⟩
  rw [← hHess]
  exact hb


end SteklovLean.Realization.Finite
