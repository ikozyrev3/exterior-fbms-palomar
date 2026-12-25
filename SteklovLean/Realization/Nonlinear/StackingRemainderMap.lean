module

public import SteklovLean.Realization.Nonlinear.SheetNonlinear
public import SteklovLean.Realization.Nonlinear.StackingSheetNonlinear

@[expose] public section

/-! **lem:nonlinear on the sheets of the constructed stacking, in the spaces of def:broken.** `stacking_remainder_map`: for the sheets of the reference operator and the charts of `stackingCharts`, the remainder is a map
from the ball `‖u‖ ≤ ρ₀ √τ` of the height space of the sheet to its source space, with the quadratic estimate with the constant `A Xᴺ/√τ`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.Realization.Finite.ForceBallField
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Holder Analytic.Neck Analytic.Collar
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
local instance localInstance_bb11f141_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The estimate depends on the family of centres only up to its order. -/
theorem SheetQuadratic.reindex {ι J : Type} (e : ι ≃ J) {β : Phase × ℝ → Phase} {α δ a K μ ρ₀ K₀ : ℝ} {τ c Sh : J → ℝ} {lam : ℝ → ℝ} {ρ : ℝ × ℝ → ℝ} {X : ℝ × ℝ → ExteriorAmbient}
    (h : SheetQuadratic β α δ a τ c Sh lam ρ K μ ρ₀ K₀ X) : SheetQuadratic β α δ a (fun i => τ (e i)) (fun i => c (e i)) (fun i => Sh (e i)) lam ρ K μ ρ₀ K₀ X := by
  have o : openSheet a (fun i => τ (e i)) (fun i => c (e i)) (fun i => Sh (e i)) = openSheet a τ c Sh := by
    ext p
    exact ⟨fun h => ⟨h.1, fun j => by have := h.2 (e.symm j); simpa only [e.apply_symm_apply] using this⟩, fun h => ⟨h.1, fun i => h.2 (e i)⟩⟩
  intro p hp
  rw [o] at hp
  obtain ⟨r, h1, h2, h3, h4⟩ := h p hp
  exact ⟨r, ⟨h1.pos, h1.le_one, fun i => h1.le_dist (e i)⟩, h2, h3, fun E e1 e2 e3 e4 => h4 E e1 e2 e3 fun v hv => by rw [← o]; exact e4 v hv⟩

/-- **lem:nonlinear on the sheets of the constructed stacking.** `O` is a sheet of the reference operator, `Z` are the collar charts. The constants `ρ₀`, `A`, `N` do not depend on `τ` and on the forces. -/
theorem stacking_remainder_map {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (n : ℕ → ℕ) (m : ℕ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ d C Λ0 c0 K1 ρ₁ K₁ : ℝ} (N0 : ℕ) (hδ0 : 0 < δ) (hδ : δ < 1) (hd : 0 < d)
    (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) (hρ₁ : 0 < ρ₁) (hK₁ : 0 ≤ K₁) :
    ∃ (A ρ₀ : ℝ) (N : ℕ), 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      ∀ i : Fin (m + 2), let θ := markAngle (ell := m + 2) (k := i.val + 1) a
        ∀ (C₁ : ℝ) (Z : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient), (∀ j, CollarPiece (1 / 20) C₁ τ (θ j) (u (i.val + 1)) (Z j)) →
        (∀ j, ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) T₀ (4 / 5) T₀ (4 / 5) (5 / 2 * Real.sqrt τ) (Z j)) →
        ∀ (O : SheetOperatorData) (κ) (G) {K r1 Kκ X : ℝ}, O.α = α → O.δ = δ → O.c0 = c0 → O.R = stackingRadius |Real.log τ| →
          O.T = (stackingSheetData hα hα1 hδ0 hδ (stackingRadius |Real.log τ|) (stackHoles n m i) (stackAngles v z.2.1 i)).toSheet κ G → O.Admissible C Λ0 K r1 Kκ →
          1 / |O.T.d| ≤ X → r1⁻¹ ≤ K1 * X ^ N0 → K ≤ K1 * X ^ N0 →
          ∃ Q : O.Space → O.src.Space, Q 0 = 0 ∧
            (∀ w, ‖w‖ ≤ ρ₀ * Real.sqrt τ → ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun (Q w) (sheetJetPoint (filledDoublingA O.T.d) p) =
              O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * Nonlinear.chartRemainder flow (stackChart τ θ (u (i.val + 1)) Z) 1 (O.toFun w) p) ∧
            ∀ w w', ‖w‖ ≤ ρ₀ * Real.sqrt τ → ‖w'‖ ≤ ρ₀ * Real.sqrt τ → ‖Q w - Q w'‖ ≤ A * X ^ N / Real.sqrt τ * ((‖w‖ + ‖w'‖) * ‖w - w'‖) := by
  obtain ⟨ρ₂, K₂, hρ₂, hK₂, quad⟩ := stacking_chart_quadratic fl hflow hη hV n m hd hρ₁ hK₁
  obtain ⟨A, N, hA, main⟩ := exists_remainder_map hα hα1.le N0 hδ0.le hδ.le hC hΛ0 hc0 hK1
  refine ⟨A * K₂ * 1000, ρ₂ / (217600 * 2000), N, by positivity, by positivity, ?_⟩
  filter_upwards [quad, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ quad ht ht1
  change 0 < τ at ht
  change τ < 1 at ht1
  intro v q z hq hq1 hz sep data β a s u i θ C₁ Z hZ hZ2 O κ G K r1 Kκ X e1 e2 e3 e4 e5 h hX hr hK
  have hR := stackingRadius_abs_log ht ht1
  have sq0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr ht1.le
  obtain ⟨⟨T, R, pos, α', δ'⟩, c0', 𝔯, h𝔯⟩ := O
  dsimp only at e1 e2 e3 e4 e5
  subst e1 e2 e3 e4 e5
  let T := (stackingSheetData hα hα1 hδ0 hδ (stackingRadius |Real.log τ|) (stackHoles n m i) (stackAngles v z.2.1 i)).toSheet κ G
  let e : Fin T.γ ⊕ Fin T.β ≃ stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) := (Equiv.emptySum (Fin 0) _).trans (holeMark n m i)
  have hA0 : filledDoublingA T.d = T₀ := filledDoublingA_stacking
  have hl : filledDoublingScale T.d = annulusRadius (4 / 5) := filledDoublingScale_stacking
  have eτ : sheetTau T.tF = fun j => (fun _ : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) => T₀) (e j) := by
    funext j
    match j with
    | .inl j => exact j.elim0
    | .inr j => exact hA0
  have eS : sheetHole (stackingRadius |Real.log τ|) T.tF = fun j => (fun _ : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) => 5 / 2 * Real.sqrt τ / (4 / 5)) (e j) := by
    funext j
    match j with
    | .inl j => exact j.elim0
    | .inr j =>
      change stackingRadius |Real.log τ| / filledDoublingScale T.d (filledDoublingA T.d) = _
      rw [filledDoublingScale_boundary T.pole.le T.le_half, show filledDoublingC T.d = 4 / 5 from filledDoublingC_stacking, hR]
  have ec : mixAngle T.θF T.θH = fun i => θ (e i) := by
    funext j
    match j with
    | .inl j => exact j.elim0
    | .inr j => exact stackAngles_holeMark v z i j
  obtain ⟨Q, q0, q1, q2⟩ := main _ (β := flow) (Y := stackChart τ θ (u (i.val + 1)) Z) (μ := Real.sqrt τ / 1000) (ρ₀ := ρ₂) (K₀ := K₂) rfl rfl rfl h hX hr hK (by positivity) hρ₂ hK₂ stackChart_periodic (fun K' ρ hK' hρ => by
    change ∀ p ∈ openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole (stackingRadius |Real.log τ|) T.tF), _ at hρ
    change SheetQuadratic flow _ _ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole (stackingRadius |Real.log τ|) T.tF) (filledDoublingScale T.d) _ _ _ _ _ _
    rw [hA0, eτ, eS, ec] at hρ ⊢
    rw [hl]
    refine SheetQuadratic.reindex e (quad v q z hq hq1 hz sep data (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) C₁ Z hZ hZ2 _ _ K' ρ hα.le hα1.le hδ0.le hδ.le hK' fun p hp => ?_)
    obtain ⟨h1, h2⟩ := hρ p ⟨hp.1, fun i => hp.2 (e i)⟩
    exact ⟨h1, fun j => by have := h2 (e.symm j); simpa only [e.apply_symm_apply] using this⟩)
  have small {x : ℝ} (hx : x ≤ ρ₂ / (217600 * 2000) * Real.sqrt τ) : 217600 * x < ρ₂ * min 1 (Real.sqrt τ / 1000) := by
    rw [min_eq_right (by linarith)]
    have : 0 < ρ₂ * Real.sqrt τ := by positivity
    calc 217600 * x ≤ 217600 * (ρ₂ / (217600 * 2000) * Real.sqrt τ) := by linarith
      _ = ρ₂ * Real.sqrt τ / 2000 := by ring
      _ < ρ₂ * Real.sqrt τ / 1000 := by linarith
      _ = _ := by ring
  refine ⟨Q, q0, fun w hw => q1 w (small hw), fun w w' hw hw' => (q2 w w' (small hw) (small hw')).trans (le_of_eq ?_)⟩
  field_simp


end Steklov.Realization.Nonlinear
