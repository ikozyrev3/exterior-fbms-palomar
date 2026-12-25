module

public import SteklovLean.Realization.Nonlinear.HalfNeckFamilies

@[expose] public section

/-! **lem:nonlinear, first assertion: the half bridges of the stacking.** The half bridges of every surface with the data of the construction satisfy `HalfEdgeData`: they are regular, and the middle graph and both collars satisfy the Neumann conditions. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- **The edge conditions for the half bridges of the stacking.** -/
theorem stacking_half_edgeData (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ δ₀ β A₁ : ℝ} {W : ℝ × ℝ → ℝ × ℝ} {χ : ℝ → ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hW : marksInverse W δ₀) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (y : StackingNormalizedHeightInput n m),
      ‖y.2.2‖ < C → stackingPhaseMetricSeparated n m v y.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| y →
      let α := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ),
        let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m + 2) a s α i j) (E i j) (stackGap W (m + 2) a s α i j) (O i j)
        (∀ i ∈ Finset.Ioo 0 (m + 2), ∀ j, (D i j).valid ρ ∧ (D i j).patchHeights ρ (stackingHalfGapHeight α i + A * τ) ∧ (D i j).hasNormal ρ) →
        (∀ i ∈ Finset.Ioo 0 (m + 2), ∀ j,
          (stackMiddleGraph W (m + 2) r₀ a s α (o i j) (p i j) i j (E i j) ∧
            halfInnerData A r₀ τ (s i j) (stackGapSlope (m + 2) a s α i j) β (E i j) (stackGap W (m + 2) a s α i j) ∧
            halfOuterData A₁ τ β (E i j) (stackGap W (m + 2) a s α i j) (O i j)) ∧
          ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (m + 2) ρ i) g₁ (O i j (-1)) ∧
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i + 1)) (stackBase a (m + 2) ρ (i + 1)) g₂ (O i j 1)) →
        ∀ i ∈ Finset.Ioo 0 (m + 2), ∀ j, HalfEdgeData (D i j) ρ := by
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [stacking_data_neumann n m (A := A) (A₁ := A₁) (χ := χ) hq hq1 hC hd hr₀ hβ hβ1 hW, hrt.eventually_lt_const (show 0 < r₀ / 4 by positivity), self_mem_nhdsWithin]
    with τ neu hρ₀ ht v y hY sep data α a s u o p ρ E O D V T i hi j
  change 0 < τ at ht
  change ρ < _ at hρ₀
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨n1, n2⟩ := neu v y hY sep data E O V T i hi j
  obtain ⟨⟨-, ⟨⟨k, t', mg⟩, -⟩, -⟩, -⟩ := T i hi j
  exact ⟨(V i hi j).1, heightsRegular_of ρ0 (by linarith) (mg β hβ hβ1) (V i hi j).2.2, n1, n2⟩


end Steklov.Realization.Nonlinear
