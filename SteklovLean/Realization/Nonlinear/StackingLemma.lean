module

public import SteklovLean.Realization.Nonlinear.StackingEdgeCharts
public import SteklovLean.Realization.Nonlinear.SurfaceFreeBoundary

@[expose] public section

/-! **lem:nonlinear for the stackings**, both assertions for one constructed surface; see `MatchedLemma`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Nonlinear
open Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_fa538735_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

open SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **The first assertion of lem:nonlinear for the stacking**, for every surface with the data of the construction. `ρ` does not depend on `τ`, the phases and the heights. -/
theorem stacking_freeBoundary {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (n : ℕ → ℕ) (m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {q d Ch : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    {A A₁ r₀ δ₀ CZ C₁ δ₁ C₀ : ℝ} (hA : 0 < A) (hr₀ : 0 < r₀) (hδ₁ : 0 < δ₁) (hδ₁' : δ₁ ≤ 1 / 8) {W : ℝ × ℝ → ℝ × ℝ} (hW : marksInverse W δ₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m),
      z.1 = 1 / |Real.log τ| → ‖z.2.2‖ < Ch → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      ∀ (hR : 0 < stackingRadius |Real.log τ|) (hF : ∀ e : Empty, neckDNThreshold ≤ (e.elim : ℝ)) (hH : ∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)),
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      ∀ (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ),
        let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) a s β i j
        let D := fun i j => halfBridgeOf χ.χ (s i j) (stackGapSlope (m + 2) a s β i j) (E i j) (gap i j) (O i j)
        (∀ i ∈ Finset.Ioo 0 (m + 2), ∀ j, (D i j).valid (Real.sqrt τ) ∧ (D i j).patchHeights (Real.sqrt τ) (stackingHalfGapHeight β i + A * τ) ∧ (D i j).hasNormal (Real.sqrt τ)) →
        (∀ i ∈ Finset.Ioo 0 (m + 2), ∀ j,
          (stackMiddleGraph W (m + 2) r₀ a s β (o i j) (p i j) i j (E i j) ∧
            halfInnerData A r₀ τ (s i j) (stackGapSlope (m + 2) a s β i j) α (E i j) (stackGap W (m + 2) a s β i j) ∧
            halfOuterData A₁ τ α (E i j) (stackGap W (m + 2) a s β i j) (O i j)) ∧
          ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
            stackSheetGraph (a i j) (o i j) (p i j) (Real.sqrt τ) (u i) (stackBase a (m + 2) (Real.sqrt τ) i) g₁ (O i j (-1)) ∧
            stackSheetGraph (a i j) (o i j) (p i j) (Real.sqrt τ) (u (i + 1)) (stackBase a (m + 2) (Real.sqrt τ) (i + 1)) g₂ (O i j 1)) →
        let N := stackSurface a o p (m + 2) (Real.sqrt τ) u D
        (∀ X ∈ N, 1 ≤ ‖X‖) →
        (∃ (sc : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
          (∀ i ∈ Finset.Ioo 0 (m + 2), ∀ j, (D i j).placedScale (Real.sqrt τ) (a i j) (o i j) (p i j) (sc i j)) ∧
          stackingScale a o p (m + 2) (Real.sqrt τ) δ₁ u D sc R ∧ stackingScaleEnds a o p (m + 2) (Real.sqrt τ) δ₁ C₀ u R) →
        ∀ Z : StackBridge n m × Bool → ℂ → ExteriorAmbient, IsStackingChartFamily v z q τ CZ E gap O Z →
          (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (a (x.1.1.val + 1) x.1.2).toReal (u ((endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
          ∀ κ G, (∀ i j, κ i j ≤ 1) →
          let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ hδ1 v z τ i).toSheet (κ i) (G i)
          ∀ x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ ρ * τ → (stackingCharts hα hα1 hδ hδ1 v z q τ χ.χ ψ E gap O Z κ G).HasFreeBoundary hF hH hR δ flow x := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨μ, hμ, edges⟩ := stacking_edgeCharts n m χ hψ h0 h1 hM hα hα1 hδ hδ1 (A₁ := A₁) (CZ := CZ) (C₁ := C₁) hq hq1 hCh hd hA hr₀ hW
  obtain ⟨c, hc0, aux⟩ := stacking_data_auxiliary n m (A₁ := A₁) (δ₁ := δ₁) (C₀ := C₀) hq hq1.le hCh hd hA hr₀ hα hα1 hδ₁ hδ₁' hW χ.smooth χ.even χ.tsupport_subset χ.nonneg hm
  have hk : 0 < 1 / A := by positivity
  refine ⟨edgeRadius c μ (1 / A), edgeRadius_pos hc0 hμ hk, ?_⟩
  have ht0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [edges, aux, self_mem_nhdsWithin, ht0.eventually_lt_const one_pos, ht0.eventually_lt_const (show 0 < η / c by positivity)]
    with τ edges aux ht ht1 ht2 v z z1 hz sep data hR hF hH β a s u o p E O gap D V' T' N out scales Z zc zp κ G hκ T x hx
  change 0 < τ at ht
  obtain ⟨sc, R, e1, e2, e3⟩ := scales
  have sq := Real.mul_self_sqrt ht.le
  have s0 := Real.sqrt_nonneg τ
  have s1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr ht1.le
  have t1 : τ ≤ Real.sqrt τ := by nlinarith
  have au : auxiliaryGraphs N τ c := fun {η V b} fl sm => aux v z hz sep data E O V' T' sc R e1 e2 e3 out fl sm
  refine (edges v z z1 hz sep data hH E O V' T' out Z zc zp κ G).free_boundary hF hH hR δ hμ hk ht ht1.le ?_ (fun e => e.elim) (fun e => ?_) hκ
    (fun i => ?_) hδ.le hδ1.le out hc0 au fl hflow hV (by rw [lt_div_iff₀ hc0] at ht2; linarith) x hx
  · rw [stackingRadius_abs_log ht ht1]; linarith
  · obtain ⟨-, -, h2, -⟩ := (T' (e.1.val + 1) (Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩) e.2).1.2.1
    change 1 / A * τ ≤ s (e.1.val + 1) e.2
    rw [one_div_mul_eq_div, div_le_iff₀ hA]
    exact h2.trans_eq (mul_comm _ _)
  · change 1 / 2 ≤ filledDoublingScale (-(7 / 25)) (filledDoublingA (-(7 / 25)))
    rw [filledDoublingScale_stacking, filledDoublingA_stacking, annulusRadius_side]
    norm_num


end Steklov.Realization.Nonlinear
