module

public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open Set
namespace SteklovLean.Realization.Finite


/-- Every actual joint derivative of the centered logarithmic correction is
bounded on a compact radial window of the physical strip. The constant may
depend on the derivative order and window, but not on a pole or doubling
parameter: this correction is already expressed in relative coordinates. -/
theorem exists_smoothLogarithmicPoleCorrection_iteratedFDeriv_bound_on_compact_strip
    (n : ℕ) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ × ℝ,
      |x.1| ≤ A → |x.2| ≤ Real.pi →
        ‖iteratedFDeriv ℝ n smoothLogarithmicPoleCorrection x‖ ≤ C := by
  let K : Set (ℝ × ℝ) := Set.Icc (-A) A ×ˢ Set.Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn
      (fun x : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ n smoothLogarithmicPoleCorrection x‖) K := by
    intro x hx
    have hxθ : |x.2| ≤ Real.pi := abs_le.mpr ⟨hx.2.1, hx.2.2⟩
    have hpointwise : ContDiffAt ℝ ⊤ smoothLogarithmicPoleCorrection x :=
      smoothLogarithmicPoleCorrection_contDiffAt_physical_strip x hxθ
    exact (hpointwise.continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.bddAbove_image hcont
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro x hxA hxθ
  have hxK : x ∈ K := ⟨abs_le.mp hxA, abs_le.mp hxθ⟩
  exact (hB (mem_image_of_mem _ hxK)).trans (by
    linarith [le_max_left B 0])


end SteklovLean.Realization.Finite


