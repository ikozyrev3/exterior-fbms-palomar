module

public import SteklovLean.Realization.Finite.ScaledHolderDerivative

@[expose] public section

/-! Smooth functions on bounded balls have finite original scaled norms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric
open scoped ENNReal ContDiff
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction of a globally smooth map to an open ball has finite
scaled norm. The highest-jet Holder bound follows from the next true
derivative on the convex ball. -/
theorem memScaledHolder_smooth_ball (f : E → F) (hf : ContDiff ℝ ∞ f)
    (p : E) (R : ℝ) (k : ℕ) {a r : ℝ} (hR : 0 < R) (ha : 0 < a)
    (ha1 : a < 1) (hr : 0 < r) :
    MemScaledHolder (ball p R) k a r f := by
  let s := ball p R
  have hs : IsOpen s := isOpen_ball
  have hsq := hs.uniqueDiffOn (𝕜 := ℝ)
  have hsub : s ⊆ closedBall p R := ball_subset_closedBall
  have he (j : ℕ) : EqOn (iteratedFDerivWithin ℝ j f s) (iteratedFDeriv ℝ j f) s :=
    iteratedFDerivWithin_of_isOpen j hs
  have hj (j : ℕ) : eSupNormOn s (iteratedFDerivWithin ℝ j f s) < ⊤ := by
    have hc : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
      (hf.continuous_iteratedFDeriv (by exact_mod_cast (show (j : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))).norm
    obtain ⟨B,hB⟩ := (isCompact_closedBall p R).bddAbove_image hc.continuousOn
    have hle : eSupNormOn s (iteratedFDerivWithin ℝ j f s) ≤ ENNReal.ofReal B := by
      apply iSup_le
      intro x
      change ENNReal.ofReal ‖iteratedFDerivWithin ℝ j f s x‖ ≤ _
      rw [he j x.property]
      exact ENNReal.ofReal_le_ofReal (hB ⟨x, hsub x.property, rfl⟩)
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hd : 0 < 2*R := by positivity
  have hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*R := by
    intro x hx y hy
    have hx' : dist x p ≤ R := (mem_ball.mp hx).le
    have hy' : dist p y ≤ R := by simpa only [dist_comm p y] using (mem_ball.mp hy).le
    linarith [dist_triangle x p y]
  have hc : ContDiff ℝ (k+1) f := hf.of_le (by exact_mod_cast (show ((k+1 : ℕ) : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  have htop : eHolderSeminormOn s a (iteratedFDerivWithin ℝ k f s) < ⊤ :=
    (lower_jet_holder_bound s (convex_ball _ _) hsq hc.contDiffOn
      (Nat.lt_succ_self k) ha1.le hd hdiam (hj (k+1))).trans_lt ENNReal.ofReal_lt_top
  exact (memScaledHolder_iff_components s f k a r).mpr
    ⟨ha,ha1,hr,hf.of_le (by exact_mod_cast (show (k : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)) |>.contDiffOn,
      fun j _ => hj j,htop⟩

end SteklovLean.Realization.Finite.ScaledHolder


