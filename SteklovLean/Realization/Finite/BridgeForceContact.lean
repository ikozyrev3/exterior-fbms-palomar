module

public import SteklovLean.Realization.Finite.BridgeForceBound

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1500000

theorem forced_exterior {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c σ φ : ℝ} (ha : 0 < a) (hk : a*(10+|k|/4) ≤ 1/2) (hb : |c| ≤ 1/8)
    (B : ℝ → ℝ → ℝ) (hσ : a*Real.cosh σ < 1/2) (hφ : |φ| < Real.pi/2) :
    1 < ‖sphereChart (forcedHalf χ a k c B σ φ)‖ := by
  let Y := forcedHalf χ a k c B σ φ
  obtain ⟨hl,hu⟩ := forced_factor_bounds hc he hs hn hm ha hk hb hφ.le
  have hp : 0 < forcedFactor χ a k c σ φ :=
    lt_of_lt_of_le (by positivity) hl
  have hx : 0 < Y.ofLp 0 := by
    rw [show Y.ofLp 0 = _ from forced_first χ a k c B σ φ]
    exact mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)) hp
  have h1 : Y.ofLp 0 < 1 := by
    rw [show Y.ofLp 0 = _ from forced_first χ a k c B σ φ]
    exact (mul_le_of_le_one_left hp.le (Real.cos_le_one _)).trans_lt (by linarith)
  have hd : 0 < sphereChartDenom Y := by
    unfold sphereChartDenom
    linarith [sq_nonneg ‖Y‖]
  have h := sphereChart_norm_sq_sub_one Y hd.ne'
  change 1 < ‖sphereChart Y‖
  nlinarith [norm_nonneg (sphereChart Y),div_pos (mul_pos two_pos hx) hd]


end SteklovLean.Realization.Finite.BridgeScale


