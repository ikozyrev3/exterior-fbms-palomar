module

public import SteklovLean.Realization.Analytic.FilledRadialCutoff

@[expose] public section

/-! Genuine cutoff plateaux and vanishing jets, with exact restriction of
all Holder coordinates to interior unit charts. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledRadialCutoffDerivative_zero_inside {x : ℝ} (hx : |x| < 1)
    (n : ℕ) (hn : 0 < n) : filledRadialCutoffDerivative n x=0 := by
  have he := filledRadialCutoffProfile.eventuallyEq_one_of_mem_ball
    (show x ∈ Metric.ball (0 : ℝ) 1 from by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  have hd := (he.iteratedDeriv n).self_of_nhds
  change iteratedDeriv n (filledRadialCutoffProfile : ℝ → ℝ) x = iteratedDeriv n (fun _ : ℝ => (1 : ℝ)) x at hd
  simpa only [filledRadialCutoffDerivative,iteratedDeriv_const,if_neg (Nat.ne_of_gt hn)] using hd

theorem filledRadialCutoffDerivative_zero_outside {x : ℝ} (hx : 2 < |x|)
    (n : ℕ) : filledRadialCutoffDerivative n x=0 := by
  have ht : x ∉ tsupport (filledRadialCutoffProfile : ℝ → ℝ) := by
    rw [filledRadialCutoffProfile.tsupport_eq]
    simpa [Metric.mem_closedBall,Real.dist_eq,filledRadialCutoffProfile] using (not_le.mpr hx)
  have he := notMem_tsupport_iff_eventuallyEq.mp ht
  have hd := (he.iteratedDeriv n).self_of_nhds
  simpa only [filledRadialCutoffDerivative,iteratedDeriv_const_zero] using hd


end Steklov.Realization.Analytic
