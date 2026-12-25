module

public import SteklovLean.Realization.Assembly.GlobalJumps

@[expose] public section

/-! **The solution of the projected equation in `X_M`.** `globalCutConstants`: for every lower bound `m` of the charts of the necks there are constants such that every surface with controlled cuts satisfies: small solutions with zero jumps are global (`projected_global`), global
heights have zero jumps (`global_jumps_zero`). `global_solution`: so the solution of the fixed point is the only solution in the ball which lies in `X_M`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_83a8c593_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- `x` is the solution of prop:projected on the surface with the charts `G` in the ball of radius `ρ`: `H_F(u) = Ψ z`, `Λ u = 0`, `u ∈ X_M`, the height is `C²` on the closed half cuts, and there is no other solution in the ball, neither in `X_M` nor among the broken heights with zero
jumps (`D` are the differences of the pieces of the surface from the reference pieces, `D.IsGluedImage` the relation `𝒜_M x = y`). -/
structure IsGlobalSolution (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (hR : 0 < R) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1)
    (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (ρ : ℝ) (x : BrokenHeights hF hH T hR α δ) : Prop where
  bound : ‖x‖ ≤ ρ
  equation : G.Projected flow hF hH hR δ χ hα1 𝔯 x
  isGlobal : x ∈ G.globalHeights hF hH hR δ eF eH
  regular : HalfCutsRegular G hH eH x
  jumps : ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x y ∧ y.2.2 = 0
  unique : ∀ x' : BrokenHeights hF hH T hR α δ, ‖x'‖ ≤ ρ → G.Projected flow hF hH hR δ χ hα1 𝔯 x' → (x' ∈ G.globalHeights hF hH hR δ eF eH ∨ ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x' y ∧ y.2.2 = 0) → x' = x

/-- Admissible constants `e₀`, `R₀` of the cuts and `c` of the heights, for the lower bound `m`. They exist by `globalCutConstants`. -/
def GlobalCutConstants (m e₀ R₀ c : ℝ) : Prop :=
  ∃ e₁ R₁ e₂ R₂ K₀ c₁ c₂ : ℝ, FullCutConstants e₁ R₁ ∧ R₁ ≤ 1 / 4 ∧ Wide.HalfCutConstants K₀ e₂ R₂ ∧ CutSmall 112 m c₁ ∧ CutSmall K₀ m c₂ ∧ e₀ ≤ e₁ ∧ e₀ ≤ e₂ ∧ R₀ ≤ R₁ ∧ R₀ ≤ R₂ ∧ c ≤ min c₁ c₂

theorem globalCutConstants {m : ℝ} (hm : 0 < m) : ∃ e₀ R₀ c : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ 0 < c ∧ GlobalCutConstants m e₀ R₀ c := by
  obtain ⟨e₁, R₁, a1, a2, a3, HF⟩ := fullCut_constants
  obtain ⟨K₀, e₂, R₂, b0, b1, b2, HH⟩ := Wide.halfCut_constants
  obtain ⟨c₁, c1, small⟩ := cut_transverse (K₀ := 112) (by norm_num) hm
  obtain ⟨c₂, c2, small'⟩ := cut_transverse b0 hm
  exact ⟨min e₁ e₂, min R₁ R₂, min c₁ c₂, lt_min a1 b1, lt_min a2 b2, lt_min c1 c2, e₁, R₁, e₂, R₂, K₀, c₁, c₂, HF, a3, HH, small, small', min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _, le_rfl⟩

/-- **The solution with zero jumps is the solution in `X_M`.** -/
theorem global_solution {m e₀ R₀ c : ℝ} (H : GlobalCutConstants m e₀ R₀ c) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) (cuts : CutsControlled G SF SH R eF eH m e₀ R₀) (hκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j) (hκ1 : ∀ i j, (T i).κ j ≤ 1)
    (pos : ∀ i q, (T i).outside R q → 0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) q)) {χ : ForceProfileCutoff} {ρ : ℝ} (hη : ρ < η) (hle : ρ ≤ c * R) (tot : ∀ x, ∃ y, D.IsGluedImage eF eH χ hα1 x y)
    (sol : ∃! x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ ρ ∧ G.Projected β hF hH hR δ χ hα1 𝔯 x ∧ ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x y ∧ y.2.2 = 0) :
    ∃ x : BrokenHeights hF hH T hR α δ, IsGlobalSolution G β hF hH hR eF eH χ hα1 D ρ x := by
  obtain ⟨e₁, R₁, e₂, R₂, K₀, c₁, c₂, HF, a3, HH, small, small', i1, i2, i3, i4, i5⟩ := H
  obtain ⟨x, ⟨nx, eq, y, im, j0⟩, un⟩ := sol
  have gl := projected_global HF a3 HH small small' i1 i2 i3 i4 fl hβ hV hD hα cuts im j0 eq pos (nx.trans_lt hη) (nx.trans (hle.trans (mul_le_mul_of_nonneg_right i5 hR.le)))
  refine ⟨x, nx, eq, gl.1, gl.2, ⟨y, im, j0⟩, fun x' h1 h2 h3 => un x' ⟨h1, h2, h3.elim (fun h3 => ?_) id⟩⟩
  obtain ⟨y', im'⟩ := tot x'
  exact ⟨y', im', global_jumps_zero HF HH i1 i2 i3 i4 hD cuts hκ hκ1 im' h3⟩


end Steklov.Realization.Nonlinear
