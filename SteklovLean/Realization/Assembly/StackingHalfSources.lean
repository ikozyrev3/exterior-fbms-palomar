module

public import SteklovLean.Realization.Analytic.MatchedGlued
public import SteklovLean.Realization.Assembly.StackCase
public import SteklovLean.Realization.Nonlinear.HalfNeckSources
public import SteklovLean.Realization.Nonlinear.StackingHalfEdges

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! **The initial error of the stackings on the half necks**: an element of the source space with norm at most `E B`, where `B` is the bound of `q = Ω R² H` on the surface. -/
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
local instance localInstance_72f5b288_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W₀" => articleAuxiliaryRadialOmegaAmbient
private abbrev Plane := ℝ × ℝ
private abbrev E3 := ExteriorAmbient

/-- A scale on the placed bridge, read on the bridge. -/
theorem hasScale_of_placed {D : StackHalfBridge} {ρ : ℝ} {θ : Real.Angle} {b p : ℝ} {s : E3 → ℝ} (h : D.placedScale ρ θ b p s) : D.hasScale ρ (s ∘ stackFrame θ b p) := by
  let L := stackFrame θ b p
  obtain ⟨h1, h2, h3, h4⟩ := h
  have rad (X : E3) : stackRadius θ b p (L X) = flatRadius (chartPlane X) := congrArg (fun Y => flatRadius (chartPlane Y)) (L.symm_apply_apply X)
  refine ⟨fun X hX => ?_, fun X hX q => ?_, fun x hx => ⟨?_, (h3 x hx).2⟩, h4⟩
  · obtain ⟨k1, k2⟩ := h1 (L X) (mem_image_of_mem _ hX)
    have k3 := k1.isometry L.symm
    have e : L.symm '' D.patch ρ θ b p = range (D.rectangle ρ) := by
      change L.symm '' (L '' range (D.rectangle ρ)) = _
      rw [← image_comp]
      simp
    rw [e, L.symm_apply_apply] at k3
    refine ⟨k3, ?_⟩
    rw [rad] at k2
    exact k2
  · have k := h2 (L X) (mem_image_of_mem _ hX)
    rw [rad] at k
    exact k q
  · obtain ⟨Y, hY, e⟩ := (h3 x hx).1
    rw [← L.injective e]
    exact hY

/-- **The initial error on the half necks**, for every surface that contains the placed half bridge. -/
theorem stacking_necks_source {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0)
    (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} {A r : ℝ} (hr : 0 < r) (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfInnerData A r τ a c α B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      let D := halfBridgeOf χ a c B v outer
      HalfEdgeData D (Real.sqrt τ) → ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ (Q : E3 ≃ₗᵢ[ℝ] E3) (N : Set E3), Q '' range (D.rectangle (Real.sqrt τ)) ⊆ N → ∀ {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η₀ V β →
      (∀ x n : E3, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : E3 → E3} {H R : E3 → ℝ}, unitNormalOn N ν → (∀ Y ∈ N, curvatureAt N (ν Y) Y (H Y)) → (∀ Y ∈ N, 1 ≤ ‖Y‖) →
      (∀ Y ∈ N, 0 < R Y) → D.hasScale (Real.sqrt τ) (R ∘ Q) → ∀ {b₀ : ℝ}, 0 ≤ b₀ → (∀ X ∈ Q '' range (D.rectangle (Real.sqrt τ)), sourceBoundAt N (R X) α κ b₀ (fun Y => W₀ Y * R Y ^ 2 * H Y) X) →
        ∃ g : HalfAngularSource S α, (∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 →
          values g p = chartCurvature β (fun x => Q (stackingHalfNeck τ χ ψ S a c B v outer x)) (a * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)) ∧ ‖g‖ ≤ C * b₀ := by
  let N₀ := max 1 A
  let N := 28 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n2' : A ≤ N₀ := le_max_right _ _
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨C, hC, main⟩ := half_neck_source hc he hs hn hm hψ h0 h1 hM hN hr ha ha1 rfl hκ
  refine ⟨C, hC, ?_⟩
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
  intro η₀ V β fl hV ν H R hν hH ext hR sc b₀ hb src
  exact main D t _ S (uncurry B) v
    { cutoff := rfl, valid := E.valid, regular := E.regular, middleNeumann := E.middleNeumann, collarNeumann := E.neumann, waist := hat, slope := hbc, middle := fun _ _ => rfl, graph := mid', gapMem := mQ, gapNorm := nQ
      collar := fun sign hsg F T T2 x x1 x2 x3 => ident a c _ t _ B (uncurry B) v F hp hat hbc (fun _ _ => rfl) mid' sign hsg outer T T2 x x1 x2 (x3 rfl)
      pos := hS, cut := hcut } Q M' hQ fl hV hν hH ext hR sc hb src

/-- The lengths of the necks of a stacking: `s_e cosh S_e = (5/2) √τ`. -/
theorem stacking_cosh_cut (n : ℕ → ℕ) (m : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {Ch : ℝ} (hCh : 0 < Ch) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m), z.1 = 1 / |Real.log τ| → ‖z.2.2‖ < Ch → ∀ e : StackBridge n m,
      stackingPhysicalWaist n m v q τ z (e.1.val + 1) e.2 * Real.cosh (stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) = 5 / 2 * Real.sqrt τ := by
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hrt.eventually_lt_const (show (0 : ℝ) < 1 / 10 by norm_num), lt.eventually_ge_atTop (max 1 (max (4 * Ch) (Ch + 1))), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ r2 hs (ht : 0 < τ) (ht1 : τ < 1) v z z1 hz e
  have g1 : 1 ≤ |Real.log τ| := (le_max_left _ _).trans hs
  have g2 : 4 * Ch ≤ |Real.log τ| := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have g3 : Ch + 1 ≤ |Real.log τ| := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hl : 0 < |Real.log τ| := by linarith
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have wts := bridgeWeight_mem v (s := |Real.log τ|) (C := Ch) (p := z) (tau := τ) hq hq1 hl g2
    fun i j => stackingPhysicalWaist_relative_error_large_s n m v q τ |Real.log τ| Ch hq.ne' ht.ne' hl (by linarith) z z1 hz.le i j
  have w0 : 0 < bridgeWeight v q τ z e := lt_of_lt_of_le (by positivity) (wts e).1
  have := cosh_stackingCutLength ht w0 (by nlinarith only [(wts e).2, r2, hsq])
  rw [← this, abs_of_neg (Real.log_neg ht ht1)]
  congr 1
  exact (mul_div_cancel₀ _ ht.ne').symm

/-- **The initial error on the half necks of a stacking.** -/
theorem stacking_half_sources (gamma B m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {W : Plane → Plane} {δ₀ : ℝ} (hW : marksInverse W δ₀) {q Ch d A A₁ r₀ δ K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    (hr₀ : 0 < r₀) {κ : ℝ} (hκ : 0 < κ) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) y V O sc R, y.1 = 1 / |Real.log τ| → stackCase gamma B m v χ.χ W q Ch d A A₁ r₀ α δ K τ y V O sc R →
      let n := stackingPhaseCountExcess gamma B
      let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
      let N := caseSurface gamma B m v χ.χ W q τ y V O
      (∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) → (∀ X ∈ N, 1 ≤ ‖X‖) →
      ∀ {η₀ : ℝ} {Q : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η₀ Q flow → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ Q) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
      unitNormalOn N ν → (∀ Y ∈ N, curvatureAt N (ν Y) Y (H Y)) → ∀ {b : ℝ}, 0 ≤ b → caseNormLE gamma B m v χ.χ W q τ y V O R α κ δ' b (fun Y => W₀ Y * R Y ^ 2 * H Y) →
      ∀ (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient) κ₀ g₀ (e : StackBridge n m),
        let G := stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀
        let S := stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)
        ∃ g : HalfAngularSource S α, (∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values g p = chartCurvature flow (fun x => 0 + G.qH e (G.YH e x)) (G.aH e * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)) ∧ ‖g‖ ≤ E * b := by
  let n := stackingPhaseCountExcess gamma B
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨C, hC, neck⟩ := stacking_necks_source χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (A := A) hr₀ hα hα1 hκ
  refine ⟨C, hC, ?_⟩
  filter_upwards [neck, stacking_half_edgeData n m (A := A) (A₁ := A₁) (χ := χ.χ) hq hq1.le hCh hd hr₀ hα hα1 hW, stacking_cosh_cut n m hq hq1 hCh, self_mem_nhdsWithin]
    with τ neck edge cosh (ht : 0 < τ) v y V O sc R hy1 hcase n' h gap N hH ext η₀ Q flow fl hV ν H hν hH' b hb norm Z κ₀ g₀ e G S
  obtain ⟨⟨hY, sep, data⟩, VV, TT, PP, hsc, hRs⟩ := hcase
  have hi : e.1.val + 1 ∈ Finset.Ioo 0 (m + 2) := Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩
  let i := e.1.val + 1
  let j : Fin (stackingHeightSourceCount n i) := e.2
  let a := stackingPhysicalAngle n m v y
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ y) h
  let L := stackFrame (a i j) (stackMiddle a u i j) (stackMiddleSlope a u i j)
  have E : HalfEdgeData (stackBridge n m v q τ y W χ.χ V O i j) (Real.sqrt τ) := edge v y hY sep data V O VV TT i hi j
  have inP : L '' range ((stackBridge n m v q τ y W χ.χ V O i j).rectangle (Real.sqrt τ)) ⊆ N := fun X hX => .inr (mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iUnion.mpr ⟨j, hX⟩⟩)
  have inC (X) (hX : X ∈ L '' range ((stackBridge n m v q τ y W χ.χ V O i j).rectangle (Real.sqrt τ))) := norm.1 X (.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iUnion.mpr ⟨j, hX⟩⟩))
  have pt : (stackBridge n m v q τ y W χ.χ V O i j).hasScale (Real.sqrt τ) (R ∘ L) :=
    hasScale_congr E.valid (Real.sqrt_pos.mpr ht) (hasScale_of_placed (hsc i hi j)) fun Y hY => hRs.2.1 i hi j _ (mem_image_of_mem _ hY)
  have inner := (TT i hi j).1.2.1
  have key := neck (stackingPhysicalWaist n m v q τ y i j) (stackGapSlope (m + 2) a (stackingPhysicalWaist n m v q τ y) h i j) (V i j) (gap i j) inner (O i j) E S (neckDN_pos (hH e)) (cosh v y hy1 hY e) L N
    inP fl hV hν hH' ext (fun Y hY => (hRs.1 Y hY).2) pt hb inC
  obtain ⟨g, g1, g2⟩ := key
  refine ⟨g, fun p h1 h2 => ?_, g2⟩
  have z0 : (fun x => 0 + G.qH e (G.YH e x)) = fun x => G.qH e (G.YH e x) := funext fun x => zero_add _
  rw [z0]
  exact g1 p h1 h2


end SteklovLean.Realization.Assembly
