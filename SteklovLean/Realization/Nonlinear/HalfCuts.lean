module

public import SteklovLean.Realization.Nonlinear.CutInner
public import SteklovLean.Realization.Nonlinear.CutRegular

@[expose] public section

/-! **thm:actualinverse, second assertion, at the half cuts of a doubling.** `IsHalfCut` lists what is known about a half cut of a constructed doubling. `cutHeight` is the glued height in the coordinates of the cut. For vanishing jumps and one
continuous source it is `C²` on the whole closed cut. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_77cedbe4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- **A half cut of a doubling.** The neck `N` has the waist `a` and the length `S`, the cut is its end `s S`; `j` is the half centre `θ` of the sheet `T` with the glued chart `X` and the collar chart `Z`. `e₀`, `R₀` bound the closeness and the radius. -/
structure IsHalfCut (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (a S s R e₀ R₀ : ℝ) : Prop where
  angle : T.θH j = θ.toReal
  lower : 1 / 2 ≤ filledDoublingC T.d
  upper : filledDoublingC T.d ≤ 3 / 4
  sheet : ∃ (O : Pl → ExteriorAmbient) (Zs : Fin T.γ ⊕ Fin T.β → ℂ → ExteriorAmbient), Zs (.inr j) = Z ∧ X = gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs
  graph : ∃ (ε : ℝ) (f : Pl → ℝ) (Ψ : ℂ → ℂ), 0 ≤ ε ∧ ε ≤ 1 / 4 ∧ HalfCutGraph N Z a S s (2 / 5 * R) ε (fun x => halfFrame (filledDoublingC T.d) θ (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ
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

/-- **The coordinate change at the closed cut**, for `R ≤ R₀` and closeness `e₀` which do not depend on the surface. -/
theorem halfCut_change : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (a S s R : ℝ), IsHalfCut T N X Z j θ a S s R e₀ R₀ →
    let g := cutChange (halfFrame (filledDoublingC T.d) θ) a s R Z
    (∀ φ : ℝ, |φ| < Real.pi / 2 → RegularCut N X (cutChart R Z) g (cutPoint (filledDoublingC T.d) (T.θH j) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q}) ∧
    ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → g (0, φ) = (s * S, φ) ∧ ContDiffWithinAt ℝ 2 g {x | |x.2| ≤ Real.pi / 2} (0, φ) ∧ ContDiffWithinAt ℝ 2 (cutChart R Z) {x | |x.2| ≤ Real.pi / 2} (0, φ) ∧
      ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), (x.1 ≤ 0 → s * (g x).1 ≤ S) ∧ |(g x).2| ≤ Real.pi / 2 ∧ N (g x) = cutChart R Z x := by
  obtain ⟨ε₁, R₁, h1, h2, H⟩ := regularCut_doubling
  obtain ⟨ε₂, R₂, h3, h4, K⟩ := collar_plane_deriv
  refine ⟨min ε₁ ε₂, min (min R₁ R₂) (1 / 4), lt_min h1 h3, lt_min (lt_min h2 h4) (by norm_num), ?_⟩
  intro T N X Z j θ a S s R h g
  obtain ⟨hθ, c2, c3, ⟨O, Zs, rfl, rfl⟩, ⟨ε, f, Ψ, e0, e1, gr⟩, ha, hS, hs, hR, hcut, hR0, ⟨ε', e0', e1', hZ⟩, edge, apart, -⟩ := h
  have r1 : R ≤ R₁ := hR0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : R ≤ R₂ := hR0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : R ≤ 1 / 4 := hR0.trans (min_le_right _ _)
  have hρ : 0 < 2 / 5 * R := by positivity
  have eR : R = 5 / 2 * (2 / 5 * R) := by ring
  have cl := fun (y : ℂ) y0 y1 y2 => K ε' _ R θ _ c2 c3 hR r2 e0' (e1'.trans (min_le_right _ _)) hZ y y0 y1 y2
  have sZ := fun {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) => cutChart_regular hZ edge hR hφ
  refine ⟨fun φ hφ => H T N O Zs j θ a S s _ ε ε' R f Ψ hθ c2 c3 eR gr ha hS hs hρ hcut r1 e0 e1 e0' (e1'.trans (min_le_left _ _)) hZ apart φ hφ, ?_⟩
  have ch := fun {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) => gr.change _ ha hS hs hρ (hcut.trans eR) (by rw [← eR]; linarith) e0 (n := 2) hφ (by rw [← eR]; exact sZ hφ)
  rw [← eR] at ch
  intro φ hφ
  obtain ⟨-, g0, sg, ev⟩ := ch hφ
  exact ⟨g0, sg, sZ hφ, (cutChange_inner ha hS.le hs hR hcut cl (fun ψ hψ => (ch hψ.le).1) hφ sg).and ev⟩

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- **The glued height in the coordinates of a half cut**, in the upward normal of the sheet: the neck for `ρ ≤ 0`, the sheet for `ρ > 0`. -/
def cutHeight (hH : ∀ e, neckDNThreshold ≤ SH e) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (x : BrokenHeights hF hH T hR α δ) (p : EH × Bool) (g : Pl → Pl) (z : Pl) : ℝ :=
  if z.1 ≤ 0 then endSign p.2 * heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0 (g z)
  else chartHeight (filledDoublingC (T (eH p).1).d) R ((T (eH p).1).θH (eH p).2) ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1)) z


end Steklov.Realization.Nonlinear
