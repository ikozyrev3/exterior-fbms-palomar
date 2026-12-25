module

public import SteklovLean.Realization.Analytic.HalfCutFlat

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the cuts of the constructed doubling.** The collars of the constructed doubling (`half_collar_operator`, `full_collar_operator`) satisfy `HalfPiece` and `FullPiece`. Hence on the
height space of a sheet with the parameter `d`, the radius `R = (5/2)√τ` and centres at the poles of the construction, `R` times the derivative along the auxiliary conormal of the surface differs from
the flat derivative `∂_ρ u` by bounded linear maps of norm at most `C √τ |log τ|` at the half cuts (`doubling_half_cut_operator`) and `C √τ |log τ| d⁻¹⁰` at the full cuts (`doubling_full_cut_operator`). -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_7f2d4e24_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `L v` is `R` times the derivative of the height `v` along the auxiliary conormal of the chart `Z`, minus the flat derivative `∂_ρ v`, at the interior points of the half cut at the centre `θ`.
`p` and `q` are the derivatives `∂_ρ v` and `∂_φ v`. -/
def IsHalfFlatDifference (D : SheetHeightData) (c R θ : ℝ) (Z : ℝ × ℝ → ExteriorAmbient) (L : D.Space →L[ℝ] HalfNeumannC1Jet D.α) : Prop :=
  ∀ (v : D.Space) (x : NeckHalfAngle), |x.val| < Real.pi / 2 → ∀ p q : ℝ,
    HasDerivWithinAt (fun ρ => chartHeight c R θ (D.toFun v) (ρ, x.val)) p (Ici 0) 0 → HasDerivWithinAt (fun φ => chartHeight c R θ (D.toFun v) (0, φ)) q HalfAngle x.val →
    (L v).val.val.1 x = R * (aux1 (chartEntries Z (0, x.val)) * p + aux2 (chartEntries Z (0, x.val)) * q) - p

/-- The same at a full cut about the centre `(t₀, θ₀)` with the scale `l`. -/
def IsFullFlatDifference (D : SheetHeightData) (t₀ θ₀ l R : ℝ) (Z : ℝ × ℝ → ExteriorAmbient) (L : D.Space →L[ℝ] CircleC1Jet D.α) : Prop :=
  ∀ (v : D.Space) (x p q : ℝ),
    HasDerivWithinAt (fun ρ => centreHeight t₀ θ₀ l R (D.toFun v) (ρ, x)) p (Ici 0) 0 → HasDerivAt (fun φ => centreHeight t₀ θ₀ l R (D.toFun v) (0, φ)) q x →
    values (L v).val.1 (x : AddCircle (2 * Real.pi)) = R * (aux1 (chartEntries Z (0, x)) * p + aux2 (chartEntries Z (0, x)) * q) - p

theorem HalfPiece.exists_difference : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (ε c R θ : ℝ) (Z : ℂ → ExteriorAmbient), 0 ≤ ε → ε ≤ ε₀ → R ≤ 1 / 4 → HalfPiece (1 / 5) ε c θ R Z →
    ∀ D : SheetHeightData, filledDoublingC D.T.d = c → D.R = R → 0 < (D.α : ℝ) → (D.α : ℝ) ≤ 1 → ∀ K : ℝ, (∀ j, filledDoublingA D.T.d + 1 ≤ (D.T.tF j).val) →
      SheetHeightRadii (sheetTau D.T.tF) (mixAngle D.T.θF D.T.θH) (sheetHole D.R D.T.tF) D.T.κ K → ∀ j : Fin D.T.β, D.T.θH j = θ →
      ∃ L : D.Space →L[ℝ] HalfNeumannC1Jet D.α, IsHalfFlatDifference D c R θ (cutChart R Z) L ∧ ‖L‖ ≤ C * (ε + R) := by
  obtain ⟨ε₀, C, h0, hC, main⟩ := HalfPiece.exists_flat_perturbation
  refine ⟨ε₀, C, h0, hC, ?_⟩
  intro ε c R θ Z hε hε0 hR1 hZ D hc hR hα hα1 K hfar hr j hθ
  subst hc hR hθ
  exact main (1 / 5) ε D hα hα1 K hfar hr j Z le_rfl hε hε0 hR1 hZ

theorem FullPiece.exists_difference : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (ε c t₀ θ R : ℝ) (Z : ℂ → ExteriorAmbient), 0 ≤ ε → ε ≤ ε₀ → 12 ≤ annulusRadius c t₀ → 4 * R ≤ annulusRadius c t₀ →
    FullPiece (1 / 5) ε c t₀ θ (annulusRadius c t₀) R Z →
    ∀ D : SheetHeightData, filledDoublingC D.T.d = c → D.R = R → 0 < (D.α : ℝ) → (D.α : ℝ) ≤ 1 → ∀ K : ℝ, (∀ j, filledDoublingA D.T.d + 1 ≤ (D.T.tF j).val) →
      SheetHeightRadii (sheetTau D.T.tF) (mixAngle D.T.θF D.T.θH) (sheetHole D.R D.T.tF) D.T.κ K → ∀ j : Fin D.T.γ, (D.T.tF j).val = t₀ → D.T.θF j = θ →
      ∃ L : D.Space →L[ℝ] CircleC1Jet D.α, IsFullFlatDifference D t₀ θ (annulusRadius c t₀) R (cutChart R Z) L ∧ ‖L‖ ≤ C * (ε + R) := by
  obtain ⟨ε₀, C, h0, hC, main⟩ := FullPiece.exists_flat_perturbation
  refine ⟨ε₀, C, h0, hC, ?_⟩
  intro ε c t₀ θ R Z hε hε0 hl hRl hZ D hc hR hα hα1 K hfar hr j ht hθ
  subst hc hR hθ ht
  exact main (1 / 5) ε D hα hα1 K hfar hr j Z le_rfl hε hε0 hl hRl hZ


end Steklov.Realization.Analytic
