module

public import SteklovLean.Realization.Analytic.DoublingSurfaceFamily

@[expose] public section

/-! **The necks of the doublings become long**: for every `S₀` all necks of the doublings of the family are longer than `S₀` if `d` is small. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem doubling_necks_long (γ b : ℕ) [NeZero γ] [NeZero b] (S₀ : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ e, S₀ ≤ neckLen γ b hd F e := by
  obtain ⟨k, hk⟩ := normalized_of_paths (γ := γ) (b := b) (P := fun _ _ q => ∀ e, S₀ ≤ q.len e) (fun _ _ _ _ _ _ h => h) fun D y w h hw => by
    refine ⟨0, ?_⟩
    set E := max |Real.log (5 / (2 * (1 / 4 : ℝ)))| |Real.log (5 / (2 * (2 : ℝ)))| + Real.log 2 with hE
    filter_upwards [eventually_waist_ratio (scaleWaists h hw), (articleDoublingReferenceLogScale_tendsto_atTop (scaleOffsets h hw)).eventually (eventually_ge_atTop (max 1 (4 * E + 2 * |S₀|)))] with d hW hs e
    have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have a0 := abs_nonneg S₀
    have E0 : 0 ≤ E := add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (Real.log_nonneg (by norm_num))
    have s1 := (le_max_left _ _).trans hs
    have s2 := (le_max_right _ _).trans hs
    have k : |articleDoublingReferenceNeckLength (scaleOffsets h hw) (scaleWaists h hw) d e - articleDoublingReferenceLogScale (scaleOffsets h hw) d / 2| ≤ E := stackingCutLength_offset_bound (by norm_num) (hW e) (by linarith)
    change S₀ ≤ articleDoublingReferenceNeckLength (scaleOffsets h hw) (scaleWaists h hw) d e
    linarith [(abs_le.mp k).1, le_abs_self S₀, abs_nonneg S₀]
  filter_upwards [hk] with d h hd F hF e
  exact h.2 F hF e


end Steklov.Realization.Analytic
