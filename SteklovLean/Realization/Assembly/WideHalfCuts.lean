module

public import SteklovLean.Realization.Assembly.WideCollar
public import SteklovLean.Realization.Nonlinear.CutClosed
public import SteklovLean.Realization.Nonlinear.HalfCuts
public import SteklovLean.Realization.Nonlinear.MinimalCut

@[expose] public section

/-! **Half cuts for `c ≤ 4/5`**: `Wide.IsHalfCut`, the coordinate change at the cut, and the glued height of a surface with mean curvature zero is `C²` on the closed cut. As `HalfCuts` and `MinimalHalfCut`, for the larger range of `c`,
which contains the doublings (`IsHalfCut.wide`) and the stackings. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear.Wide
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_0a7d0351_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **A half cut of a doubling or of a stacking.** The neck is placed by the frame `L`, close to the frame `halfFrame` of the centre. The neck `N` has the waist `a` and the length `S`, the cut is its end `s S`; `j` is the half centre `θ` of the sheet `T` with the glued chart `X` and the collar chart `Z`. `e₀`, `R₀` bound the closeness and the radius. -/
structure IsHalfCut (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (a S s R e₀ R₀ : ℝ) : Prop where
  angle : T.θH j = θ.toReal
  lower : 1 / 2 ≤ filledDoublingC T.d
  upper : filledDoublingC T.d ≤ 4 / 5
  sheet : ∃ (O : Pl → ExteriorAmbient) (Zs : Fin T.γ ⊕ Fin T.β → ℂ → ExteriorAmbient), Zs (.inr j) = Z ∧ X = gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs
  graph : ∃ (ε : ℝ) (f : Pl → ℝ) (Ψ : ℂ → ℂ), 0 ≤ ε ∧ ε ≤ 1 / 4 ∧ HalfCutGraph N Z a S s (2 / 5 * R) ε (fun x => L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ
  frame : ∀ X, ‖L.symm X - (halfFrame (filledDoublingC T.d) θ).symm X‖ ≤ e₀ * ‖X‖
  waist : 0 < a
  length : 0 < S
  sign : |s| = 1
  radius : 0 < R
  cut : a * Real.cosh S = R
  small : R ≤ R₀
  collar : ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ e₀ ∧ HalfPiece (1 / 20) ε (filledDoublingC T.d) θ.toReal R Z
  edge : EdgeSmooth R Z
  apart : CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) fun j => filledDoublingScale T.d (sheetTau T.tF j)
  collarSize : sheetHole R T.tF (.inr j) < T.κ (.inr j)

/-- The half cuts of the doublings. -/
theorem _root_.Steklov.Realization.Nonlinear.IsHalfCut.wide {T : ReferenceSheet} {N X : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {j : Fin T.β} {θ : Real.Angle} {a S s R e₀ R₀ : ℝ}
    (h : Nonlinear.IsHalfCut T N X Z j θ a S s R e₀ R₀) (h0 : 0 ≤ e₀) : IsHalfCut T N X Z j θ (halfFrame (filledDoublingC T.d) θ) a S s R e₀ R₀ :=
  { angle := h.angle, lower := h.lower, upper := h.upper.trans (by norm_num), sheet := h.sheet, graph := h.graph, frame := fun X => by rw [sub_self, norm_zero]; positivity, waist := h.waist, length := h.length, sign := h.sign, radius := h.radius, cut := h.cut, small := h.small
    collar := h.collar, edge := h.edge, apart := h.apart, collarSize := h.collarSize }

/-- **The coordinate change at the closed cut**, for `R ≤ R₀` and closeness `e₀` which do not depend on the surface. -/
theorem halfCut_change : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (a S s R : ℝ), IsHalfCut T N X Z j θ L a S s R e₀ R₀ →
    let g := cutChange L a s R Z
    (∀ φ : ℝ, |φ| < Real.pi / 2 → RegularCut N X (cutChart R Z) g (cutPoint (filledDoublingC T.d) (T.θH j) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q}) ∧
    ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → g (0, φ) = (s * S, φ) ∧ ContDiffWithinAt ℝ 2 g {x | |x.2| ≤ Real.pi / 2} (0, φ) ∧ ContDiffWithinAt ℝ 2 (cutChart R Z) {x | |x.2| ≤ Real.pi / 2} (0, φ) ∧
      ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), (x.1 ≤ 0 → s * (g x).1 ≤ S) ∧ |(g x).2| ≤ Real.pi / 2 ∧ N (g x) = cutChart R Z x := by
  obtain ⟨ε₁, R₁, h1, h2, H⟩ := regularCut_doubling
  obtain ⟨ε₂, R₂, h3, h4, K⟩ := collar_plane_deriv
  refine ⟨min ε₁ ε₂, min (min R₁ R₂) (1 / 4), lt_min h1 h3, lt_min (lt_min h2 h4) (by norm_num), ?_⟩
  intro T N X Z j θ L a S s R h g
  obtain ⟨hθ, c2, c3, ⟨O, Zs, rfl, rfl⟩, ⟨ε, f, Ψ, e0, e1, gr⟩, hL, ha, hS, hs, hR, hcut, hR0, ⟨ε', e0', e1', hZ⟩, edge, apart, -⟩ := h
  have r1 : R ≤ R₁ := hR0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : R ≤ R₂ := hR0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : R ≤ 1 / 4 := hR0.trans (min_le_right _ _)
  have hρ : 0 < 2 / 5 * R := by positivity
  have eR : R = 5 / 2 * (2 / 5 * R) := by ring
  have cl := fun (y : ℂ) y0 y1 y2 => K ε' _ _ R θ L _ c2 c3 hR r2 e0' (e1'.trans (min_le_right _ _)) (min_le_right _ _) hL hZ y y0 y1 y2
  have sZ := fun {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) => cutChart_regular hZ edge hR hφ
  refine ⟨fun φ hφ => H T N O Zs j θ L a S s _ ε ε' _ R f Ψ hθ c2 c3 eR gr ha hS hs hρ hcut r1 e0 e1 e0' (e1'.trans (min_le_left _ _)) (min_le_left _ _) hL hZ apart φ hφ, ?_⟩
  have ch := fun {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) => gr.change _ ha hS hs hρ (hcut.trans eR) (by rw [← eR]; linarith) e0 (n := 2) hφ (by rw [← eR]; exact sZ hφ)
  rw [← eR] at ch
  intro φ hφ
  obtain ⟨-, g0, sg, ev⟩ := ch hφ
  exact ⟨g0, sg, sZ hφ, (cutChange_inner ha hS.le hs hR hcut cl (fun ψ hψ => (ch hψ.le).1) hφ sg).and ev⟩

/-- **The constants of the half cuts**: for closeness `e₀` and `R ≤ R₀` the coordinate change at the cut exists and the normal turns by at most `K₀/R`. -/
def HalfCutConstants (K₀ e₀ R₀ : ℝ) : Prop :=
  ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (a S s R : ℝ), IsHalfCut T N X Z j θ L a S s R e₀ R₀ →
    let g := cutChange L a s R Z
    R ≤ 1 / 2 ∧
    (∀ φ : ℝ, |φ| < Real.pi / 2 → RegularCut N X (cutChart R Z) g (cutPoint (filledDoublingC T.d) (T.θH j) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q} ∧
      DifferentiableAt ℝ (chartNormal (cutChart R Z)) (0, φ) ∧ ∀ v, ‖fderiv ℝ (chartNormal (cutChart R Z)) (0, φ) v‖ ≤ K₀ / R * ‖fderiv ℝ (cutChart R Z) (0, φ) v‖) ∧
    ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → g (0, φ) = (s * S, φ) ∧ ContDiffWithinAt ℝ 2 g {x | |x.2| ≤ Real.pi / 2} (0, φ) ∧
      ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), (x.1 ≤ 0 → s * (g x).1 ≤ S) ∧ N (g x) = cutChart R Z x

/-- The constants may be made smaller. -/
theorem IsHalfCut.mono {T : ReferenceSheet} {N X : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {j : Fin T.β} {θ : Real.Angle} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {a S s R e₀ R₀ e₁ R₁ : ℝ} (h : IsHalfCut T N X Z j θ L a S s R e₀ R₀) (he : e₀ ≤ e₁) (hR : R₀ ≤ R₁) : IsHalfCut T N X Z j θ L a S s R e₁ R₁ := by
  obtain ⟨ε, h1, h2, h3⟩ := h.collar
  exact { h with frame := fun X => (h.frame X).trans (mul_le_mul_of_nonneg_right he (norm_nonneg X)), small := h.small.trans hR, collar := ⟨ε, h1, h2.trans he, h3⟩ }

theorem halfCut_constants : ∃ K₀ e₀ R₀ : ℝ, 0 ≤ K₀ ∧ 0 < e₀ ∧ 0 < R₀ ∧ HalfCutConstants K₀ e₀ R₀ := by
  obtain ⟨e₁, R₁, h1, h2, H⟩ := halfCut_change
  obtain ⟨e₂, K₀, h3, h4, normal⟩ := collar_normal
  refine ⟨K₀, min e₁ e₂, min R₁ (1 / 2), h4, lt_min h1 h3, lt_min h2 (by norm_num), ?_⟩
  intro T N X Z j θ L a S s R h g
  obtain ⟨reg, cl⟩ := H T N X Z j θ L a S s R (h.mono (min_le_left _ _) (min_le_left _ _))
  obtain ⟨ε, e0, e1, hZ⟩ := h.collar
  have r : R ≤ 1 / 2 := h.small.trans (min_le_right _ _)
  refine ⟨r, fun φ hφ => ⟨reg φ hφ, normal ε _ _ R Z h.lower h.upper h.radius r e0 (e1.trans (min_le_right _ _)) hZ φ hφ⟩, fun φ hφ => ?_⟩
  obtain ⟨g0, sg, -, ev⟩ := cl φ hφ
  exact ⟨g0, sg, ev.mono fun _ h => ⟨h.1, h.2.2⟩⟩

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

omit [Fintype I] in
/-- **The glued height of a surface with mean curvature zero is `C²` on the closed half cut.** On the neck the equation is used only for `l < s ρ < S`. -/
theorem cutHeight_minimal {K₀ e₀ R₀ m c₁ : ℝ} (H : HalfCutConstants K₀ e₀ R₀) (small : CutSmall K₀ m c₁) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (p : EH × Bool) (v0 : halfValueAt p y.2.2.1 = 0) (t0 : halfDerivativeAt p y.2.2.2 = 0)
    {Z : ℂ → ExteriorAmbient} {θ : Real.Angle} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hZ : G.ZH (eH p).1 (eH p).2 = cutChart R Z)
    (hc : IsHalfCut (T (eH p).1) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Z (eH p).2 θ L (G.aH p.1) (SH p.1) (endSign p.2) R e₀ R₀)
    (low : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → ∀ v, m * R * ‖v‖ ≤ ‖fderiv ℝ (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (endSign p.2 * SH p.1, ψ) v‖)
    (hη : ‖(x.1.2.2.1 p.1).val‖ < η) (hle : ‖(x.1.2.2.1 p.1).val‖ ≤ c₁ * R) {l : ℝ} (hl : l < SH p.1)
    (mN : ∀ q : Pl, l < endSign p.2 * q.1 → |q.1| < SH p.1 → |q.2| < Real.pi / 2 →
      mean (surfaceEntries (auxiliaryChartGraph β (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (chartNormal fun q => 0 + G.qH p.1 (G.YH p.1 q)) (heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0)) q) = 0)
    (mS : ∀ q, filledDoublingA (T (eH p).1).d < q.1 → (T (eH p).1).outside R q →
      mean (surfaceEntries (auxiliaryChartGraph β (G.X (eH p).1) (chartNormal (G.X (eH p).1)) ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1))) q) = 0) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    ContDiffWithinAt ℝ 2 (cutHeight hH eH x p (cutChange L (G.aH p.1) (endSign p.2) R Z)) {z | |z.2| ≤ Real.pi / 2} (0, φ) := by
  obtain ⟨r1, reg, cl⟩ := H _ _ _ Z _ θ L _ _ _ R hc
  generalize cutChange L (G.aH p.1) (endSign p.2) R Z = g at reg cl ⊢
  have hS := neckDN_pos (hH p.1)
  have hs := hc.sign
  have ss : endSign p.2 * endSign p.2 = 1 := endSign_mul_self p.2
  have cn : filledDoublingC (T (eH p).1).d ≠ 0 := (lt_of_lt_of_le (by norm_num) hc.lower).ne'
  have dY {ψ : ℝ} (hψ : |ψ| < Real.pi / 2) : DifferentiableAt ℝ (G.YH p.1) (endSign p.2 * SH p.1, ψ) := by
    have k := (reg ψ hψ).1.neckSmooth.differentiableAt (by norm_num)
    have k2 : DifferentiableAt ℝ (fun q => (G.qH p.1).symm (0 + G.qH p.1 (G.YH p.1 q))) (endSign p.2 * SH p.1, ψ) := (G.qH p.1).symm.differentiableAt.comp _ k
    simpa using k2
  have inner : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → ContDiffAt ℝ 2 (cutHeight hH eH x p g) (0, ψ) := fun ψ hψ => by
    obtain ⟨C, d1, d2⟩ := reg ψ hψ
    have near : ∀ᶠ z in 𝓝 ψ, |z| < Real.pi / 2 := (isOpen_lt continuous_abs continuous_const).mem_nhds hψ
    have hg : g (0, ψ) = (endSign p.2 * SH p.1, ψ) := C.coord.cut.self_of_nhds rfl
    have cg := C.coord.smooth.continuousAt
    rw [ContinuousAt, hg] at cg
    have gen : ∀ᶠ z in 𝓝 ((0, ψ) : Pl), max l 0 < endSign p.2 * (g z).1 ∧ |(g z).2| < Real.pi / 2 := by
      have k : ∀ᶠ w in 𝓝 ((endSign p.2 * SH p.1, ψ) : Pl), max l 0 < endSign p.2 * w.1 ∧ |w.2| < Real.pi / 2 := by
        refine ((by fun_prop : ContinuousAt (fun w : Pl => endSign p.2 * w.1) _).eventually (lt_mem_nhds ?_)).and ((isOpen_lt (by fun_prop : Continuous fun z : Pl => |z.2|) continuous_const).mem_nhds hψ)
        change max l 0 < endSign p.2 * (endSign p.2 * SH p.1)
        rw [← mul_assoc, ss, one_mul]; exact max_lt hl hS
      exact cg.eventually k
    refine glued_minimal_cut small fl hβ hV hD hα (by linarith) im p v0 t0 hψ hc.cut hc.collarSize (near.mono fun z hz => dY hz) cn (by rw [hZ]; exact C) (by rw [hZ]; exact ⟨d1, d2, low ψ hψ⟩) rfl rfl hη hle ?_ mS
    filter_upwards [gen, C.coord.inner] with z h1 h2 z0
    have a0 : 0 < endSign p.2 * (g z).1 := (le_max_right _ _).trans_lt h1.1
    refine mN _ ((le_max_left _ _).trans_lt h1.1) ?_ h1.2
    have : |(g z).1| = endSign p.2 * (g z).1 := by rw [← abs_of_pos a0, abs_mul, hs, one_mul]
    rw [this]; exact h2 z0
  obtain ⟨g0, sg, ev⟩ := cl φ hφ
  exact glued_height_closed (neckDN_pos (hH p.1)) hc.sign (x.1.2.2.1 p.1).val inner hφ sg (fun ψ hψ => (cl ψ hψ).1) (ev.mono fun _ h => h.1) (fun ψ hψ => (glued_cut_relations hD im p v0 t0 hψ rfl rfl rfl).1)
    (sheetHeight_extension (SheetHeightData.mk (T (eH p).1) R hR α δ) hα (eH p).2 hc.collarSize (x.2 (eH p).1) hφ)


end Steklov.Realization.Nonlinear.Wide
