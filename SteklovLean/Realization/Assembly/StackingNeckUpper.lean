module

public import SteklovLean.Realization.Assembly.NeckScaleUpper
public import SteklovLean.Realization.Assembly.StackingHalfSources

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! **The scale on the necks and the sheets of a stacking.** -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_76076c3b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
private abbrev Plane := ℝ × ℝ
private abbrev E3 := ExteriorAmbient

/-- **The scale on the half necks**, for every surface that contains the placed half bridge. -/
theorem stacking_necks_upper {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0)
    (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} {A r : ℝ} (hr : 0 < r) (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfInnerData A r τ a c α B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      let D := halfBridgeOf χ a c B v outer
      HalfEdgeData D (Real.sqrt τ) → ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ (Q : E3 ≃ₗᵢ[ℝ] E3) (N : Set E3), Q '' range (D.rectangle (Real.sqrt τ)) ⊆ N → ∀ {R : E3 → ℝ}, (∀ Y ∈ N, 0 < R Y) → D.hasScale (Real.sqrt τ) (R ∘ Q) →
        ∀ x ∈ neckInterior true S, R (Q (stackingHalfNeck τ χ ψ S a c B v outer x)) ≤ 10 * (a * Real.cosh x.1) := by
  let N₀ := max 1 A
  let N := 28 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n2' : A ≤ N₀ := le_max_right _ _
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  have main := half_neck_upper hc he hs hn hm hψ h0 h1 hM hN hr ha ha1
  filter_upwards [main, half_interpolant_eq hc he hs hn hm (α := (α : ℝ)) hN hr, self_mem_nhdsWithin] with τ main ident ht
  change 0 < τ at ht
  intro a c B v ⟨⟨k, t, mid⟩, hp, _, h2, h3, hgap, _⟩ outer D E S hS hcut Q M' hQ
  have mid := mid α ha ha1
  have ek : articleBridgeMiddleGraphTraceFreeCoefficient B = k := traceFree_eq (ρ := 1) one_pos (fun _ _ => rfl) mid
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht (by linarith : 0 ≤ N₀) hp ha ha1 (halfGapEstimate_mono n2' hp hgap)
  have hat := h2.trans (mul_le_mul_of_nonneg_right n2 ht.le)
  have hbc : |(0 : ℝ)| + |c| ≤ N * a := by rw [abs_zero, zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right n2 hp.le)
  have mid' := middleGraph_mono n2 mid
  rw [← ek] at mid'
  intro R hR sc
  exact main D t _ S (uncurry B) v
    { cutoff := rfl, valid := E.valid, regular := E.regular, middleNeumann := E.middleNeumann, collarNeumann := E.neumann, waist := hat, slope := hbc, middle := fun _ _ => rfl, graph := mid', gapMem := mQ, gapNorm := nQ
      collar := fun sign hsg F T T2 x x1 x2 x3 => ident a c _ t _ B (uncurry B) v F hp hat hbc (fun _ _ => rfl) mid' sign hsg outer T T2 x x1 x2 (x3 rfl)
      pos := hS, cut := hcut } Q M' hQ hR sc

/-- **The scale on the half necks of a stacking.** -/
theorem stacking_half_upper (gamma B m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {W : Plane → Plane} {δ₀ : ℝ} (hW : marksInverse W δ₀) {q Ch d A A₁ r₀ δ K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    (hr₀ : 0 < r₀) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) y V O sc R, y.1 = 1 / |Real.log τ| → stackCase gamma B m v χ.χ W q Ch d A A₁ r₀ α δ K τ y V O sc R →
      let n := stackingPhaseCountExcess gamma B
      let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
      let N := caseSurface gamma B m v χ.χ W q τ y V O
      (∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) → (∀ X ∈ N, 1 ≤ ‖X‖) →
      ∀ (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient) κ₀ g₀ (e : StackBridge n m),
        let G := stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀
        let S := stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)
        G.aH e * Real.cosh S = 5 / 2 * Real.sqrt τ ∧ ∀ x ∈ neckInterior true S, R (0 + G.qH e (G.YH e x)) ≤ 10 * (G.aH e * Real.cosh x.1) := by
  let n := stackingPhaseCountExcess gamma B
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have neck := stacking_necks_upper χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (A := A) hr₀ hα hα1
  filter_upwards [neck, stacking_half_edgeData n m (A := A) (A₁ := A₁) (χ := χ.χ) hq hq1.le hCh hd hr₀ hα hα1 hW, stacking_cosh_cut n m hq hq1 hCh, self_mem_nhdsWithin]
    with τ neck edge cosh (ht : 0 < τ) v y V O sc R hy1 hcase n' h gap N hH ext Z κ₀ g₀ e G S
  obtain ⟨⟨hY, sep, data⟩, VV, TT, PP, hsc, hRs⟩ := hcase
  have hi : e.1.val + 1 ∈ Finset.Ioo 0 (m + 2) := Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩
  let i := e.1.val + 1
  let j : Fin (stackingHeightSourceCount n i) := e.2
  let a := stackingPhysicalAngle n m v y
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ y) h
  let L := stackFrame (a i j) (stackMiddle a u i j) (stackMiddleSlope a u i j)
  have E : HalfEdgeData (stackBridge n m v q τ y W χ.χ V O i j) (Real.sqrt τ) := edge v y hY sep data V O VV TT i hi j
  have inP : L '' range ((stackBridge n m v q τ y W χ.χ V O i j).rectangle (Real.sqrt τ)) ⊆ N := fun X hX => .inr (mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iUnion.mpr ⟨j, hX⟩⟩)
  have pt : (stackBridge n m v q τ y W χ.χ V O i j).hasScale (Real.sqrt τ) (R ∘ L) :=
    hasScale_congr E.valid (Real.sqrt_pos.mpr ht) (hasScale_of_placed (hsc i hi j)) fun Y hY => hRs.2.1 i hi j _ (mem_image_of_mem _ hY)
  have inner := (TT i hi j).1.2.1
  have key := neck (stackingPhysicalWaist n m v q τ y i j) (stackGapSlope (m + 2) a (stackingPhysicalWaist n m v q τ y) h i j) (V i j) (gap i j) inner (O i j) E S (neckDN_pos (hH e)) (cosh v y hy1 hY e) L N
    inP (fun Y hY => (hRs.1 Y hY).2) pt
  refine ⟨cosh v y hy1 hY e, fun x hx => ?_⟩
  rw [zero_add]
  exact key x hx


end SteklovLean.Realization.Assembly
