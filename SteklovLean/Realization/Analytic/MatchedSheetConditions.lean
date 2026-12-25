module

public import SteklovLean.Realization.Analytic.HalfCutContinuity

@[expose] public section

/-! **The sheets of the constructed doubling satisfy the conditions of the continuity theorems.** The sheets of `matchedCharts` are glued sheets (`IsGluedSheet`) with the collars `ZF`, `ZH` (`HasCollars`), and the half cuts satisfy
`CutEndsFlat` for small `d`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_3e9cd995_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) {F : IndependentDoublingForces γ b}
  {z : AdmissibleCriticalDoublingCoordinates γ b d} (hz : z.val = input γ b (branchRadius γ b) d F) {r₃ : ℝ} (h : fullGraphs (referenceData γ b d z) (referenceWaist γ b d) d)
  (a : collarAtlas (referenceData γ b d z) (referenceWaist γ b d) d r₃) (χ ψ : ℝ → ℝ) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ)
  (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient) (κ) (G)
include hz

/-- The sheets of the constructed doubling are glued sheets. -/
theorem matchedCharts_isGluedSheet {α Kf Kh CZ : ℝ} (dF : ∀ i, fullMatchedData (referenceData γ b d z) (referenceWaist γ b d) d α Kf i (B i) (gap i))
    (dH : ∀ j, forcedHalfData (referenceData γ b d z) (referenceWaist γ b d) d α Kh j (P j) (v j))
    (gF : ∀ r j, IsFullCollarGraph hc hc1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) CZ (ZF r j))
    (gH : ∀ r j, IsHalfCollarGraph a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) CZ (ZH r j)) (r : Bool) :
    IsGluedSheet hc hc1 r CZ F ((matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).X r) :=
  ⟨z, hz, r₃, h, a, α, Kf, Kh, B, gap, P, v, ZF r, ZH r, dF, dH, gF r, gH r, rfl⟩

/-- Their collars are `ZF` and `ZH`. -/
theorem matchedCharts_hasCollars (r : Bool) :
    HasCollars d (sideSheet (endSign r)) F ((matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).X r) (Sum.elim (ZF r) (ZH r)) := ⟨z, hz, rfl⟩
end

/-- **The conditions at the ends of the half cuts** hold for all collars close to the catenoid, uniformly for the forces of the ball. -/
theorem doubling_cutEndsFlat (γ b : ℕ) [NeZero γ] [NeZero b] {CH : ℝ} (hCH : 0 ≤ CH) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → ∀ (θ : ℝ) (Z : ℂ → ExteriorAmbient),
    HalfPiece (1 / 20) (CH * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)|)) (realizationCriticalParameter d) θ (5 / 2 * Real.sqrt (referenceWaist γ b d)) Z →
      CutEndsFlat (cutChart (5 / 2 * Real.sqrt (referenceWaist γ b d)) Z) := by
  obtain ⟨ε₀, hε₀, flat⟩ := HalfPiece.cutEndsFlat
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [win, waist_eventually gp (root_log_small (show (0 : ℝ) < min (1 / 100) (ε₀ / (CH + 1)) by positivity)), self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d win small hd hd1 F hF z hz θ Z hZ
  change 0 < d at hd
  obtain ⟨c0, c1⟩ : realizationCriticalParameter d ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  obtain ⟨s1, s2⟩ := small _ (win F hF z hz).1
  have e1 : Real.sqrt (referenceWaist γ b d) ≤ 1 / 100 := s1.trans (min_le_left _ _)
  have e2 : Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| ≤ ε₀ / (CH + 1) := s2.1.trans (min_le_right _ _)
  refine flat _ _ _ _ _ _ (by norm_num) (realizationCriticalParameter_ge_half hd1.le) c1 (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)) (by linarith) (by positivity) ?_ hZ
  rw [le_div_iff₀ (by positivity)] at e2
  have : 0 ≤ Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| := by positivity
  linarith


end Steklov.Realization.Analytic
