module

public import SteklovLean.Realization.Analytic.FullCollarOnSurface

@[expose] public section

/-! **prop:operator for the doubling with `γ, b ≥ 1`: the estimate and the inverse**, uniformly for `|F| ≤ d²`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_1533144b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The constant in `IsHalfCollarChart` may be increased. -/
theorem IsHalfCollarChart.mono {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {h : collarAtlas A τ d r₃} {i : W} {B : ℝ → ℝ → ℝ}
    {gap : ℂ → ℝ} {sign C C' : ℝ} {Z : ℂ → ExteriorAmbient} (H : IsHalfCollarChart h i B gap sign C Z) (ht : 0 ≤ τ) (hC : C ≤ C') : IsHalfCollarChart h i B gap sign C' Z :=
  H.elim fun f H => H.elim fun Ψ H => ⟨f, Ψ, H.1, H.2.1, H.2.2.1, fun y y0 y1 y2 =>
    ⟨(H.2.2.2.1 y y0 y1 y2).1, (H.2.2.2.1 y y0 y1 y2).2.1.trans (mul_le_mul_of_nonneg_right hC ht), (H.2.2.2.1 y y0 y1 y2).2.2⟩, H.2.2.2.2⟩

/-- The constant in `IsFullCollarChart` may be increased. -/
theorem IsFullCollarChart.mono {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1}
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} {h : fullGraphs A τ d} {i : U} {B gap : ℝ × ℝ → ℝ} {sign C C' : ℝ} {Z : ℂ → ExteriorAmbient}
    (H : IsFullCollarChart hc hc1 h i B gap sign C Z) (ht : 0 ≤ τ) (hC : C ≤ C') : IsFullCollarChart hc hc1 h i B gap sign C' Z :=
  H.elim fun f H => H.elim fun Ψ H => ⟨f, Ψ, H.1, H.2.1, H.2.2.1, fun y y1 y2 =>
    ⟨(H.2.2.2.1 y y1 y2).1.trans (mul_le_mul_of_nonneg_right hC ht), (H.2.2.2.1 y y1 y2).2⟩, H.2.2.2.2⟩

/-- The constant in `IsHalfCollarGraph` may be increased. -/
theorem IsHalfCollarGraph.mono {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {h : collarAtlas A τ d r₃} {i : W} {B : ℝ → ℝ → ℝ}
    {gap : ℂ → ℝ} {sign C C' : ℝ} {Z : ℂ → ExteriorAmbient} (H : IsHalfCollarGraph h i B gap sign C Z) (ht : 0 ≤ τ) (hC : C ≤ C') : IsHalfCollarGraph h i B gap sign C' Z := by
  obtain ⟨f, Φ, ξ, H, a1, a2, a3, a4, a5, a6, a7⟩ := H
  exact ⟨f, Φ, ξ, H, a1, a2, a3, fun y y0 => ⟨(a4 y y0).1, (a4 y y0).2.trans (mul_le_mul_of_nonneg_right hC ht)⟩, a5, fun y y0 y1 y2 => ⟨(a6 y y0 y1 y2).1, (a6 y y0 y1 y2).2.1.trans (mul_le_mul_of_nonneg_right hC ht),
    (a6 y y0 y1 y2).2.2.1.trans (mul_le_mul_of_nonneg_right hC (by positivity)), (a6 y y0 y1 y2).2.2.2⟩, a7⟩

/-- The constant in `IsFullCollarGraph` may be increased. -/
theorem IsFullCollarGraph.mono {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1}
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} {h : fullGraphs A τ d} {i : U} {B gap : ℝ × ℝ → ℝ} {sign C C' : ℝ} {Z : ℂ → ExteriorAmbient}
    (H : IsFullCollarGraph hc hc1 h i B gap sign C Z) (ht : 0 ≤ τ) (hC : C ≤ C') : IsFullCollarGraph hc hc1 h i B gap sign C' Z := by
  obtain ⟨f, Φ, ξ, H, a1, a2, a3, a4, a5, a6, a7⟩ := H
  exact ⟨f, Φ, ξ, H, a1, a2, a3, fun y => (a4 y).trans (mul_le_mul_of_nonneg_right hC ht), a5, fun y y1 y2 => ⟨(a6 y y1 y2).1.trans (mul_le_mul_of_nonneg_right hC ht),
    (a6 y y1 y2).2.1.trans (mul_le_mul_of_nonneg_right hC (by positivity)), (a6 y y1 y2).2.2⟩, a7⟩


end Steklov.Realization.Analytic
