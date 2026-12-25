module

public import SteklovLean.Realization.Nonlinear.CollarNormal
public import SteklovLean.Realization.Nonlinear.CutClosed
public import SteklovLean.Realization.Nonlinear.HalfCuts
public import SteklovLean.Realization.Nonlinear.MinimalCut

@[expose] public section

/-! **prop:projected, the solution is `C²` on the closed half cuts.** `cutHeight_minimal`: if the jumps vanish and the graphs over the neck (near its end) and over the sheet have mean curvature zero, then the glued height is `C²` on the closed half cut. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_43a63a86_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **The constants of the half cuts**: for closeness `e₀` and `R ≤ R₀` the coordinate change at the cut exists and the normal turns by at most `K₀/R`. -/
def HalfCutConstants (K₀ e₀ R₀ : ℝ) : Prop :=
  ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (a S s R : ℝ), IsHalfCut T N X Z j θ a S s R e₀ R₀ →
    let g := cutChange (halfFrame (filledDoublingC T.d) θ) a s R Z
    R ≤ 1 / 2 ∧
    (∀ φ : ℝ, |φ| < Real.pi / 2 → RegularCut N X (cutChart R Z) g (cutPoint (filledDoublingC T.d) (T.θH j) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q} ∧
      DifferentiableAt ℝ (chartNormal (cutChart R Z)) (0, φ) ∧ ∀ v, ‖fderiv ℝ (chartNormal (cutChart R Z)) (0, φ) v‖ ≤ K₀ / R * ‖fderiv ℝ (cutChart R Z) (0, φ) v‖) ∧
    ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → g (0, φ) = (s * S, φ) ∧ ContDiffWithinAt ℝ 2 g {x | |x.2| ≤ Real.pi / 2} (0, φ) ∧
      ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), x.1 ≤ 0 → s * (g x).1 ≤ S

/-- The constants may be made smaller. -/
theorem IsHalfCut.mono {T : ReferenceSheet} {N X : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {j : Fin T.β} {θ : Real.Angle} {a S s R e₀ R₀ e₁ R₁ : ℝ} (h : IsHalfCut T N X Z j θ a S s R e₀ R₀) (he : e₀ ≤ e₁) (hR : R₀ ≤ R₁) : IsHalfCut T N X Z j θ a S s R e₁ R₁ := by
  obtain ⟨ε, h1, h2, h3⟩ := h.collar
  exact { h with small := h.small.trans hR, collar := ⟨ε, h1, h2.trans he, h3⟩ }

theorem halfCut_constants : ∃ K₀ e₀ R₀ : ℝ, 0 ≤ K₀ ∧ 0 < e₀ ∧ 0 < R₀ ∧ HalfCutConstants K₀ e₀ R₀ := by
  obtain ⟨e₁, R₁, h1, h2, H⟩ := halfCut_change
  obtain ⟨e₂, K₀, h3, h4, L⟩ := collar_normal
  refine ⟨K₀, min e₁ e₂, min R₁ (1 / 2), h4, lt_min h1 h3, lt_min h2 (by norm_num), ?_⟩
  intro T N X Z j θ a S s R h g
  obtain ⟨reg, cl⟩ := H T N X Z j θ a S s R (h.mono (min_le_left _ _) (min_le_left _ _))
  obtain ⟨ε, e0, e1, hZ⟩ := h.collar
  have r : R ≤ 1 / 2 := h.small.trans (min_le_right _ _)
  refine ⟨r, fun φ hφ => ⟨reg φ hφ, L ε _ _ R Z h.lower h.upper h.radius r e0 (e1.trans (min_le_right _ _)) hZ φ hφ⟩, fun φ hφ => ?_⟩
  obtain ⟨g0, sg, -, ev⟩ := cl φ hφ
  exact ⟨g0, sg, ev.mono fun _ h => h.1⟩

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
    {Z : ℂ → ExteriorAmbient} {θ : Real.Angle} (hZ : G.ZH (eH p).1 (eH p).2 = cutChart R Z)
    (hc : IsHalfCut (T (eH p).1) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Z (eH p).2 θ (G.aH p.1) (SH p.1) (endSign p.2) R e₀ R₀)
    (low : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → ∀ v, m * R * ‖v‖ ≤ ‖fderiv ℝ (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (endSign p.2 * SH p.1, ψ) v‖)
    (hη : ‖(x.1.2.2.1 p.1).val‖ < η) (hle : ‖(x.1.2.2.1 p.1).val‖ ≤ c₁ * R) {l : ℝ} (hl : l < SH p.1)
    (mN : ∀ q : Pl, l < endSign p.2 * q.1 → |q.1| < SH p.1 → |q.2| < Real.pi / 2 →
      mean (surfaceEntries (auxiliaryChartGraph β (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (chartNormal fun q => 0 + G.qH p.1 (G.YH p.1 q)) (heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0)) q) = 0)
    (mS : ∀ q, filledDoublingA (T (eH p).1).d < q.1 → (T (eH p).1).outside R q →
      mean (surfaceEntries (auxiliaryChartGraph β (G.X (eH p).1) (chartNormal (G.X (eH p).1)) ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1))) q) = 0) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    ContDiffWithinAt ℝ 2 (cutHeight hH eH x p (cutChange (halfFrame (filledDoublingC (T (eH p).1).d) θ) (G.aH p.1) (endSign p.2) R Z)) {z | |z.2| ≤ Real.pi / 2} (0, φ) := by
  obtain ⟨r1, reg, cl⟩ := H _ _ _ Z _ θ _ _ _ R hc
  generalize cutChange (halfFrame (filledDoublingC (T (eH p).1).d) θ) (G.aH p.1) (endSign p.2) R Z = g at reg cl ⊢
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
  exact glued_height_closed (neckDN_pos (hH p.1)) hc.sign (x.1.2.2.1 p.1).val inner hφ sg (fun ψ hψ => (cl ψ hψ).1) ev (fun ψ hψ => (glued_cut_relations hD im p v0 t0 hψ rfl rfl rfl).1)
    (sheetHeight_extension (SheetHeightData.mk (T (eH p).1) R hR α δ) hα (eH p).2 hc.collarSize (x.2 (eH p).1) hφ)

/-- The lower bound of an edge chart is one for the chart itself, where the chart is smooth. -/
theorem edge_lower {D : Set Pl} {w : Pl} {r : ℝ} {Y E : Pl → ExteriorAmbient} {x : Pl} (h : IsEdgeExtension D w r Y x E) (hx : x ∈ D) (u : UniqueDiffWithinAt ℝ D x) (hY : DifferentiableAt ℝ Y x) (v : Pl) : r * ‖v‖ ≤ ‖fderiv ℝ Y x v‖ := by
  have e : fderiv ℝ Y x = fderiv ℝ E x := by
    rw [← hY.fderivWithin u, ← (h.smooth.differentiableAt (by norm_num)).fderivWithin u]
    exact h.eq.fderivWithin_eq (h.eq.self_of_nhdsWithin hx)
  rw [e]; exact h.lower v


end Steklov.Realization.Nonlinear
