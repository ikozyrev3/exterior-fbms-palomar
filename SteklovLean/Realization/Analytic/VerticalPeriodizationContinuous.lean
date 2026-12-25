module

public import SteklovLean.Realization.Analytic.VerticalPeriodization

@[expose] public section

/-! Continuity and exact angular periodicity of the genuine compact-source
periodization, proved using the uniform local finite-sum formula. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

theorem verticalPeriodization_periodic (L : ℝ) (f : ℂ → ℝ) :
    Function.Periodic (verticalPeriodization L f) ((L : ℂ)*Complex.I) := by
  intro z
  let g : ℤ → ℝ := fun n => f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
  have he (n : ℤ) : f ((z+(L : ℂ)*Complex.I)+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=g (n+1) := by
    dsimp only [g]
    congr 1
    push_cast
    ring
  unfold verticalPeriodization
  simp_rw [he]
  exact (Equiv.addRight (1:ℤ)).tsum_eq g

theorem continuous_verticalPeriodization {L B : ℝ} (hL : 0<L)
    (f : ℂ → ℝ) (hc : Continuous f) (hf : ∀ z, B≤‖z‖ → f z=0) :
    Continuous (verticalPeriodization L f) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z0
  obtain ⟨N,hN⟩ := vertical_periodization_uniform_finite_support (a := ‖z0‖+1) hL f hf
  let t := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let F : ℂ → ℝ := fun z => ∑ n∈t, f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
  have hF : Continuous F := by
    apply continuous_finset_sum
    intro n hn
    exact hc.comp (continuous_id.add continuous_const)
  have he : verticalPeriodization L f =ᶠ[nhds z0] F := by
    filter_upwards [Metric.ball_mem_nhds z0 (by norm_num : (0:ℝ)<1)] with z hz
    have hzn : ‖z‖≤‖z0‖+1 := by
      have h := norm_sub_norm_le z z0
      have hd : ‖z-z0‖<1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
      linarith
    apply tsum_eq_sum
    intro n hn
    exact hN z hzn n hn
  exact hF.continuousAt.congr_of_eventuallyEq he

end Steklov.Realization.Analytic
