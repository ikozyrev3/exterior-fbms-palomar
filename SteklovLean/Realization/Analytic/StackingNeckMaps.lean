module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.StackingCut

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! **prop:operator, the necks of the stacking.** The plateau graphs `B ± gap` of the half bridges of the stacking satisfy the Neumann condition on the edge, so the operator and the
derivative traces of the actual half necks are bounded on the spaces of def:broken and close to the catenoid model. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter Holder Neck Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

/-- **The plateau of a half bridge of the stacking satisfies the edge condition**, uniformly in the forces and the phases. -/
theorem stacking_plateau_neumann {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A r₀ : ℝ, 0 < r₀ → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput N M),
      0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d → stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M + 2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M + 2 → ∀ (j) (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Pl → Pl) (B : ℝ → ℝ → ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) →
        (∀ y ∈ ball (0 : Pl) r₀, ‖X y‖ < κ ∧ middleSurface W (((stackMiddle a u i j, stackMiddleSlope a u i j), ((α i + α (i + 1)) / 2, (middleWeight s i (M + 2), ψ))), X y) = (y, uncurry B y)) →
        let v := stackGap W (M + 2) a s α i j
        halfInnerData A r₀ τ (s i j) (stackGapSlope (M + 2) a s α i j) β B v →
          ∀ sign y : ℝ, Real.sqrt τ < |y| → |y| < 4 * Real.sqrt τ → edgeNeumann (fun x => uncurry B x + sign * gapPlane v x) y := by
  have d3 : 0 < min d 3 := lt_min hd (by norm_num)
  have mids (i : Fin (M + 2)) := middle_graph_neumann (J := middlePoles (stackingHeightSourceCount N) i.val) hW d3 (show 2 * Real.pi - min d 3 < 2 * Real.pi by linarith)
  choose ε hε mids using mids
  let κ := Finset.univ.inf' Finset.univ_nonempty ε
  have hκ : 0 < κ := (Finset.lt_inf'_iff _).mpr fun i _ => hε i
  have κε (i : Fin (M + 2)) : κ ≤ ε i := Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨κ, hκ, fun A r₀ hr₀ => ?_⟩
  obtain ⟨rg, hrg, gapN⟩ := stackGap_neumann hW hd
  obtain ⟨S₁, hS₁, slope⟩ := stack_slope_bound N M hd
  obtain ⟨S₂, hS₂, fac⟩ := stackFactor_log N M
  obtain ⟨Km, rm, hKm, -, small⟩ := stack_middle_graph_small hW N M hd hκ
  have pos5 : 0 < min (min (rg / 4) (r₀ / 4)) (min (κ / (Km + 1)) (1 / 2)) := by positivity
  filter_upwards [small, root_log_small pos5, self_mem_nhdsWithin] with τ small rl ht
  have ht : 0 < τ := ht
  intro w q z hq hq1 hz sep data α a s u i hi j ψ X B hψ gr v inner sign y y1 y2
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨r1, r2, r3⟩ := rl
  simp only [le_min_iff] at r1 r2
  obtain ⟨⟨r11, r12⟩, r14, r16⟩ := r1
  obtain ⟨-, r24, r26⟩ := r2
  have tl : τ * |Real.log τ| = Real.sqrt τ * (Real.sqrt τ * |Real.log τ|) := by rw [← mul_assoc, sq]
  obtain ⟨⟨k, η, mid⟩, -⟩ := inner
  have mid := mid β hβ hβ1
  have sB (y : Pl) (hy : y ∈ ball (0 : Pl) r₀) : ContDiffAt ℝ ∞ (uncurry B) y := mid.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨b1, b2, b3, b4⟩, -⟩, -⟩ := small w q z hq hq1 hz sep data i hi j
  have kl : Km * (τ * |Real.log τ|) < κ := by
    rw [le_div_iff₀ (by positivity)] at r24
    have e1 : τ * |Real.log τ| ≤ 1 / 2 * (Real.sqrt τ * |Real.log τ|) := by rw [tl]; exact mul_le_mul_of_nonneg_right r16 (by positivity)
    have e2 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
    nlinarith
  have wn : ‖middleWeight s i (M + 2)‖ < κ := ((pi_norm_le_iff_of_nonneg (by positivity)).mpr b4).trans_lt kl
  let I : Fin (M + 2) := ⟨i, hi.2⟩
  have nB : ∀ t : ℝ, |t| < r₀ → fderiv ℝ (uncurry B) (0, t) (1, 0) = 0 :=
    mids I (stackMiddle a u i j) (stackMiddleSlope a u i j) ((α i + α (i + 1)) / 2) (middleWeight s i (M + 2)) ψ (b1.trans_le (κε I)) (b2.trans_le (κε I)) ((b3.trans_lt kl).trans_le (κε I))
      (wn.trans_le (κε I)) hψ (uncurry B) X r₀ (fun y hy => ⟨(gr y hy).1.trans_le (κε I), (gr y hy).2⟩) sB
  have y3 : |y| < r₀ := by linarith
  have y4 : |y| < rg := by linarith
  have y0 : y ≠ 0 := fun h => by rw [h, abs_zero] at y1; linarith
  have e1 : edgeNeumann (uncurry B) y := ⟨_, (sB (0, y) (by rw [mem_ball_zero_iff]; simpa [Prod.norm_def] using y3)).of_le (by simp), EventuallyEq.rfl, nB y y3⟩
  exact e1.add ((edgeNeumann.const sign).mul (gapN N M w z s α sep i hi j y y0 y4))


end Steklov.Realization.Analytic.Jets
