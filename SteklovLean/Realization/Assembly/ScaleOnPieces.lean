module

public import SteklovLean.Realization.Assembly.GlobalHeightOn

@[expose] public section

/-! **The scale of the flux stream compared with the pieces.** `ScaleUpper`: the scale `s` is at most `K` times the conformal factor `a cosh σ` on the necks, at most `K λ(t)` on the sheets and at most `K ϱ λ(t)` at the distance `ϱ` from a centre. `ScaleUpper.compared`: then `ScaleCompared` holds with `μ = 4 B K / m`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_ce2ed5b0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


/-- The radii of the height norm are radii in the sense of `SheetRadii`. -/
theorem sheetRadii_of_height {T : ReferenceSheet} {R K : ℝ} (h : SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ K) (high : ∀ j, filledDoublingA T.d + 1 < (T.tF j).val) : SheetRadii T R where
  above := h.above
  one := h.le_one
  sep := h.disjoint
  far := fun j => by linarith [h.le_one (.inl j), high j]

/-- Upper bounds of the scale `s` on the pieces. -/
structure ScaleUpper (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R K : ℝ) (s : ExteriorAmbient → ℝ) : Prop where
  posF : ∀ e, ∀ q : Pl, |q.1| ≤ SF e → 0 < s (G.pF e + G.qF e (G.YF e q))
  posH : ∀ e, ∀ q ∈ halfBox (SH e), 0 < s (0 + G.qH e (G.YH e q))
  posX : ∀ i, ∀ q ∈ closedOutside (T i) R, 0 < s (G.X i q)
  neckF : ∀ e, ∀ q : Pl, |q.1| ≤ SF e → s (G.pF e + G.qF e (G.YF e q)) ≤ K * (G.aF e * Real.cosh q.1)
  neckH : ∀ e, ∀ q ∈ halfBox (SH e), s (0 + G.qH e (G.YH e q)) ≤ K * (G.aH e * Real.cosh q.1)
  sheet : ∀ i, ∀ q ∈ closedOutside (T i) R, s (G.X i q) ≤ K * filledDoublingScale (T i).d q.1
  centre : ∀ i, ∀ q ∈ closedOutside (T i) R, ∀ j, holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q ≤ (T i).κ j → s (G.X i q) ≤ K * (holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q * filledDoublingScale (T i).d q.1)

/-- `b B / (m l) ≤ μ / s` for `b ≤ 4` and `s ≤ K l`. -/
theorem quotient_compared {b B K m l s μ : ℝ} (b4 : b ≤ 4) (hB : 0 ≤ B) (hm : 0 < m) (hl : 0 < l) (hs : 0 < s) (h : s ≤ K * l) (hμ : 4 * B * K / m ≤ μ) : b * B / (m * l) ≤ μ / s := by
  rw [div_le_div_iff₀ (mul_pos hm hl) hs]
  rw [div_le_iff₀ hm] at hμ
  calc b * B * s ≤ 4 * B * s := by gcongr
    _ ≤ 4 * B * (K * l) := by gcongr
    _ = (4 * B * K) * l := by ring
    _ ≤ (μ * m) * l := mul_le_mul_of_nonneg_right hμ hl.le
    _ = _ := by ring

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem ScaleUpper.compared {G : SurfaceCharts EF EH I T} {K m B μ : ℝ} {s : ExteriorAmbient → ℝ} (h : ScaleUpper G SF SH R K s) (hR : 0 < R) (hm : 0 < m) (hB : 0 ≤ B) (aF : ∀ e, 0 < G.aF e) (aH : ∀ e, 0 < G.aH e) (hμ : 4 * B * K / m ≤ μ) : ScaleCompared G SF SH R m B μ s where
  neckF := fun e q hq => quotient_compared (by norm_num) hB hm (mul_pos (aF e) (Real.cosh_pos _)) (h.posF e q hq) (h.neckF e q hq) hμ
  neckH := fun e q hq => quotient_compared (by norm_num) hB hm (mul_pos (aH e) (Real.cosh_pos _)) (h.posH e q hq) (h.neckH e q hq) hμ
  sheet := fun i q hq => ⟨quotient_compared le_rfl hB hm (sheetScale_pos _ _) (h.posX i q hq) (h.sheet i q hq) hμ, fun j hj => by
    have h0 : 0 < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q := (div_pos hR (sheetScale_pos (T i) _)).trans_le (hq.2 j)
    rw [div_div, mul_left_comm]
    exact quotient_compared le_rfl hB hm (mul_pos h0 (sheetScale_pos _ _)) (h.posX i q hq) (h.centre i q hq j hj) hμ⟩


end Steklov.Realization.Nonlinear
