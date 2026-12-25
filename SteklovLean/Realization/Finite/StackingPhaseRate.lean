module

public import SteklovLean.Realization.Finite.StackingNormalizedHeightCoordinates

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual joint smoothness yields a linear phase-displacement estimate
in d and ORIGINAL forces, relative to the actual limiting phases. -/
theorem stackingSmoothFamily_phase_rate (n : ℕ → ℕ) (m : ℕ)
    (psi : (ℝ × StackingFinitePhases n m) → (StackingFinitePhases n m × StackingHeightVariables n m))
    (hs : ContDiffAt ℝ ∞ psi 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0 : ℝ × StackingFinitePhases n m),
      ‖(psi t).1-(psi 0).1‖ ≤ K*(|t.1|+‖t.2‖) := by
  have hd : DifferentiableAt ℝ (fun t => (psi t).1) 0 := hs.fst.differentiableAt (by simp)
  obtain ⟨K,hK,hbound⟩ := hd.isBigO_sub.exists_pos
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound.bound] with t ht
  simp only [sub_zero,Prod.norm_def,Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)) hK.le)


end SteklovLean.Realization.Finite
