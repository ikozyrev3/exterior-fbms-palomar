module

public import SteklovLean.Realization.Analytic.LogPoleCartesianSeed
public import SteklovLean.Realization.Analytic.PeriodizedSmoothJet

@[expose] public section

/-! The logarithmic seed with its own pole removed. It is a smooth function with compact support, it agrees with the seed
at distance at least `ρ` from the pole, and it is even with respect to the boundary line. -/

noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem filledRadialCutoffProfile_inner {r : ℝ} (hr : |r| ≤ 1) : filledRadialCutoffProfile r = 1 := by
  apply filledRadialCutoffProfile.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, filledRadialCutoffProfile] using hr

theorem filledRadialCutoffProfile_outer {r : ℝ} (hr : 2 ≤ r) : filledRadialCutoffProfile r = 0 := by
  apply filledRadialCutoffProfile.zero_of_le_dist
  simpa only [Real.dist_eq, sub_zero, filledRadialCutoffProfile] using hr.trans (le_abs_self r)

theorem logPoleComplexSeed_radial (z : ℂ) (hz : z ≠ 0) : logPoleComplexSeed z = logPoleRadialSeed ‖z‖ := by
  have he : realPolarPoint ‖z‖ z.arg = Complex.equivRealProdCLM z :=
    Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)
  unfold logPoleComplexSeed
  rw [← he, logPoleCartesianSeed_polar (norm_pos_iff.mpr hz)]

/-- The seed with the pole removed at distance `ρ`. -/
def logPoleSmoothedSeed (ρ : ℝ) (z : ℂ) : ℝ :=
  (1 - filledRadialCutoffProfile (2 / ρ * ‖z‖)) * (filledRadialCutoffProfile ‖z‖ * Real.log ‖z‖)

theorem logPoleSmoothedSeed_eq {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ρ ≤ ‖z‖) :
    logPoleSmoothedSeed ρ z = logPoleComplexSeed z := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hρ.trans_le hz)
  have h1 : (2 : ℝ) ≤ 2 / ρ * ‖z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    linarith
  unfold logPoleSmoothedSeed
  rw [filledRadialCutoffProfile_outer h1, sub_zero, one_mul, logPoleComplexSeed_radial z hz0]
  rfl

theorem logPoleSmoothedSeed_outer (ρ : ℝ) {z : ℂ} (hz : 2 ≤ ‖z‖) : logPoleSmoothedSeed ρ z = 0 := by
  unfold logPoleSmoothedSeed
  rw [filledRadialCutoffProfile_outer hz, zero_mul, mul_zero]

theorem contDiff_logPoleSmoothedSeed {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ 3 (logPoleSmoothedSeed ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · have h : logPoleSmoothedSeed ρ =ᶠ[nhds z] fun _ => 0 := by
      rw [hz]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hρ)] with w hw
      rw [mem_ball_zero_iff] at hw
      have h1 : |2 / ρ * ‖w‖| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hρ]
        linarith
      unfold logPoleSmoothedSeed
      rw [filledRadialCutoffProfile_inner h1, sub_self, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have hn : ContDiffAt ℝ 3 (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have h1 : ContDiffAt ℝ 3 (fun w : ℂ => filledRadialCutoffProfile (2 / ρ * ‖w‖)) z :=
      (filledRadialCutoffProfile.contDiff.contDiffAt).comp z (contDiffAt_const.mul hn)
    have h2 : ContDiffAt ℝ 3 (fun w : ℂ => filledRadialCutoffProfile ‖w‖) z :=
      (filledRadialCutoffProfile.contDiff.contDiffAt).comp z hn
    exact (contDiffAt_const.sub h1).mul (h2.mul (hn.log (norm_ne_zero_iff.mpr hz)))

/-- On the boundary line the normal derivative vanishes, since the seed is even. -/
theorem logPoleSmoothedSeed_normal {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z.re = 0) :
    planeDirectional 1 (logPoleSmoothedSeed ρ) z = 0 := by
  have hd : HasFDerivAt (logPoleSmoothedSeed ρ) (fderiv ℝ (logPoleSmoothedSeed ρ) z) z :=
    ((contDiff_logPoleSmoothedSeed hρ).differentiable (by norm_num) z).hasFDerivAt
  have hsym : ∀ w : ℂ, ‖(⟨-w.re, w.im⟩ : ℂ)‖ = ‖w‖ := by
    intro w
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    simp
  have h1 : HasDerivAt (fun x : ℝ => logPoleSmoothedSeed ρ (z + (x : ℂ)))
      (planeDirectional 1 (logPoleSmoothedSeed ρ) z) 0 := by
    have hl : HasDerivAt (fun x : ℝ => z + (x : ℂ)) 1 0 := (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add z
    have hd0 : HasFDerivAt (logPoleSmoothedSeed ρ) (fderiv ℝ (logPoleSmoothedSeed ρ) z) (z + ((0 : ℝ) : ℂ)) := by
      simpa using hd
    exact hd0.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun x : ℝ => logPoleSmoothedSeed ρ (z + (x : ℂ)))
      (-planeDirectional 1 (logPoleSmoothedSeed ρ) z) 0 := by
    have h3 : HasDerivAt (fun x : ℝ => logPoleSmoothedSeed ρ (z + ((-x : ℝ) : ℂ)))
        (planeDirectional 1 (logPoleSmoothedSeed ρ) z * -1) 0 := by
      have h1' : HasDerivAt (fun x : ℝ => logPoleSmoothedSeed ρ (z + (x : ℂ)))
          (planeDirectional 1 (logPoleSmoothedSeed ρ) z) (-(0 : ℝ)) := by rwa [neg_zero]
      exact h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have he : (fun x : ℝ => logPoleSmoothedSeed ρ (z + ((-x : ℝ) : ℂ))) =
        fun x : ℝ => logPoleSmoothedSeed ρ (z + (x : ℂ)) := by
      funext x
      have hn : ‖z + ((-x : ℝ) : ℂ)‖ = ‖z + (x : ℂ)‖ := by
        rw [← hsym (z + (x : ℂ))]
        congr 1
        apply Complex.ext <;> simp [hz]
      unfold logPoleSmoothedSeed
      rw [hn]
    rw [he] at h3
    simpa using h3
  have h4 := h1.unique h2
  linarith


end Steklov.Realization.Analytic
