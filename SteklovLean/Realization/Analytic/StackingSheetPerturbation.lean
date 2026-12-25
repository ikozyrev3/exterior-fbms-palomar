module

public import SteklovLean.Realization.Analytic.ReferenceSheetPerturbation
public import SteklovLean.Realization.Analytic.StackingSheetComparison

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator on one sheet of the constructed stacking.** `stacking_sheet_perturbation`: on the reference sheet of the stacking with the marks of the sheet `k` the difference of the reference
operator and of the operator of the actual sheet with its collars maps heights of norm `M` to sources of norm at most `A √τ |log τ|² M`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Interface Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_19d3a741_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

theorem filledDoublingA_stacking : filledDoublingA (-(7 / 25)) = T₀ := by unfold filledDoublingA; rw [filledDoublingC_stacking]

theorem filledDoublingScale_stacking : filledDoublingScale (-(7 / 25)) = annulusRadius (4 / 5) := by
  funext t
  unfold filledDoublingScale
  rw [filledDoublingC_stacking]
  rfl

/-- The comparison depends on the family of centres only up to its order. -/
theorem SheetChartComparison.reindex {ι J : Type} (e : ι ≃ J) {α δ a : ℝ} {τ c Sh : J → ℝ} {lam : ℝ → ℝ} {ρ : ℝ × ℝ → ℝ} {K ε : ℝ} {Y Y' : ℝ × ℝ → ExteriorAmbient}
    (h : SheetChartComparison α δ a τ c Sh lam ρ K ε Y Y') : SheetChartComparison α δ a (fun i => τ (e i)) (fun i => c (e i)) (fun i => Sh (e i)) lam ρ K ε Y Y' := by
  have o : openSheet a (fun i => τ (e i)) (fun i => c (e i)) (fun i => Sh (e i)) = openSheet a τ c Sh := by
    ext p
    exact ⟨fun h => ⟨h.1, fun j => by have := h.2 (e.symm j); simpa only [e.apply_symm_apply] using this⟩, fun h => ⟨h.1, fun i => h.2 (e i)⟩⟩
  intro p hp
  rw [o] at hp
  obtain ⟨r, h1, h2, h3⟩ := h p hp
  exact ⟨r, ⟨h1.pos, h1.le_one, fun i => h1.le_dist (e i)⟩, h2, fun E e1 e2 e3 e4 => h3 E e1 e2 e3 fun v hv => by rw [← o]; exact e4 v hv⟩

/-- **prop:operator on a sheet of the stacking**, without a hypothesis on the charts: `Z` are the collars of the marks (`stack_pieces`), `C₁` is their constant. The reference sheet `T` has only half
holes, whose angles are those of the marks of the sheet `k`. -/
theorem stacking_sheet_perturbation (n : ℕ → ℕ) (m : ℕ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ d C₁ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hd : 0 < d)
    (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      ∀ k ∈ Finset.Icc 1 (m + 2), let θ := markAngle (ell := m + 2) (k := k) a
        ∀ Z : stackMarks (m + 2) (stackingHeightSourceCount n) k → ℂ → ExteriorAmbient, (∀ j, CollarPiece (1 / 20) C₁ τ (θ j) (u k) (Z j)) →
        ∀ (T : ReferenceSheet), T.d = -(7 / 25) → T.γ = 0 → ∀ e : Fin T.γ ⊕ Fin T.β ≃ stackMarks (m + 2) (stackingHeightSourceCount n) k, (∀ i, mixAngle T.θF T.θH i = θ (e i)) →
        let R := 5 / 2 * Real.sqrt τ
        ∀ {Kκ r1 K Y M : ℝ} (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
          (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) {w : ℝ × ℝ → ℝ},
          4 * R * Kκ ≤ 1 → SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Kκ → 1 / |T.d| ≤ Y → 0 < r1 → r1 ≤ 1 → 1 ≤ K →
          r1⁻¹ ≤ K1 * Y ^ N0 → K ≤ K1 * Y ^ N0 →
          IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯 →
          0 ≤ M → (∀ p, T.outside R p → RegularAt (filledDoublingA T.d) w p) → (∀ t θ, w (t, θ + 2 * Real.pi) = w (t, θ)) →
          SheetHeightBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ (filledDoublingT T.d + 12) w M →
          ∃ g : (T.sourceData R α δ c0 𝔯 h𝔯).Space, ‖g‖ ≤ A * Y ^ N * (Real.sqrt τ * |Real.log τ| ^ 2) * M ∧ ∀ p, filledDoublingA T.d < p.1 → T.outside R p →
            (T.sourceData R α δ c0 𝔯 h𝔯).toFun g (sheetJetPoint (filledDoublingA T.d) p) = 𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2 *
              (filledDoublingNativeGlobalConjugatedJacobi T.pole.le T.le_half w p - chartJacobi (stackChart τ θ (u k) Z) w p) := by
  obtain ⟨C₂, hC₂, comp⟩ := stacking_chart_comparison n m hα.le hα1 hδ0 hδ hd hC₁
  obtain ⟨A, N, hA, main⟩ := ReferenceSheet.exists_source_of_scaled_perturbation (α := α) hα hα1 N0 hδ0 hδ.le hC hΛ0 hc0 hK1
  refine ⟨A * C₂, N, by positivity, ?_⟩
  filter_upwards [comp, self_mem_nhdsWithin] with τ comp ht
  have ht : 0 < τ := ht
  intro v q z hq hq1 hz sep data β a s u k hk θ Z hZ T hTd hTγ e he R Kκ r1 K Y M 𝔯 h𝔯 w hRK hr hY hr0 hr1 hK hrY hKY hs hM hreg hper hb
  have hR : 0 < R := by positivity
  obtain ⟨-, comp⟩ := comp v q z hq hq1 hz sep data k hk
  have comp := comp Z hZ
  have none (j : Fin T.γ) : False := by rw [hTγ] at j; exact j.elim0
  have hA0 : filledDoublingA T.d = T₀ := by rw [hTd, filledDoublingA_stacking]
  have hl : filledDoublingScale T.d = annulusRadius (4 / 5) := by rw [hTd, filledDoublingScale_stacking]
  have hC0 : filledDoublingC T.d = 4 / 5 := by rw [hTd, filledDoublingC_stacking]
  have eτ : sheetTau T.tF = fun i => (fun _ : stackMarks (m + 2) (stackingHeightSourceCount n) k => T₀) (e i) := by
    funext i
    match i with
    | .inl j => exact (none j).elim
    | .inr j => exact hA0
  have eS : sheetHole R T.tF = fun i => (fun _ : stackMarks (m + 2) (stackingHeightSourceCount n) k => R / (4 / 5)) (e i) := by
    funext i
    match i with
    | .inl j => exact (none j).elim
    | .inr j =>
      change R / filledDoublingScale T.d (filledDoublingA T.d) = R / (4 / 5)
      rw [filledDoublingScale_boundary T.pole.le T.le_half, hC0]
  have ec : mixAngle T.θF T.θH = fun i => θ (e i) := funext he
  obtain ⟨g, g1, g2⟩ := main T (ε := C₂ * (Real.sqrt τ * |Real.log τ| ^ 2)) (Y' := stackChart τ θ (u k) Z) 𝔯 h𝔯 hR hRK (fun j => (none j).elim) (fun j => (none j).elim) hr hY hr0 hr1 hK hrY hKY hs hM
    (by positivity) hreg hper hb stackChart_periodic (fun K' ρ hK' hρ => by
      rw [hA0, eτ, eS, ec] at hρ ⊢
      rw [hl, hC0]
      refine SheetChartComparison.reindex e (comp K' ρ hK' fun p hp => ?_)
      obtain ⟨h1, h2⟩ := hρ p ⟨hp.1, fun i => hp.2 (e i)⟩
      exact ⟨h1, fun j => by have := h2 (e.symm j); simpa only [e.apply_symm_apply] using this⟩)
  exact ⟨g, g1.trans_eq (by ring), g2⟩


end Steklov.Realization.Analytic
