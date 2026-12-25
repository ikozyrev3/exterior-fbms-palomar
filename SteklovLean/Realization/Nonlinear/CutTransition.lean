module

public import SteklovLean.Realization.Analytic.GenusZeroGlued
public import SteklovLean.Realization.Analytic.StackingGlued

@[expose] public section

/-! **The neck and the collar chart of the sheet near a half cut.** In a neighbourhood of the cut both are the graph of one function `f` over the plane of the chart of the centre: the neck through `(σ, φ) ↦ a cosh σ e^{iφ}`, the collar chart
through the map `Ψ`. On the cut circle `Ψ` is the identity for both. The lemmas `doublingHalfNeck_cut`, `stackingHalfNeck_cut` are the case `σ = ±S`. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_3a4a4614_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `N` is the neck, `Z` the collar chart, `X x` the point of the common graph over `x`; `s = ±1` is the end of the neck and `ρ₀ = √τ`. -/
structure HalfCutGraph (N : ℝ × ℝ → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (a S s ρ₀ ε : ℝ) (X : ℂ → ExteriorAmbient) (Ψ : ℂ → ℂ) : Prop where
  neck : ∀ v : ℝ × ℝ, 0 < s * v.1 → S - 1 / 2 ≤ |v.1| → |v.2| ≤ Real.pi / 2 → 2 * ρ₀ ≤ a * Real.cosh v.1 → a * Real.cosh v.1 < 4 * ρ₀ → N v = X (ringC a v)
  collar : ∀ y ∈ side true, 3 / 4 * (5 / 2 * ρ₀) < ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * ρ₀) → Ψ y ∈ side true ∧ ‖Ψ y - y‖ ≤ ε ∧ Z y = X (Ψ y)
  cut : ∀ x ∈ side true, ‖x‖ = 5 / 2 * ρ₀ → Z x = X x

theorem ringC_side {a : ℝ} (ha : 0 < a) {v : ℝ × ℝ} (hφ : |v.2| ≤ Real.pi / 2) : ringC a v ∈ side true ∧ ‖ringC a v‖ = a * Real.cosh v.1 := by
  have h0 : 0 < a * Real.cosh v.1 := mul_pos ha (Real.cosh_pos _)
  constructor
  · change 0 ≤ a * (Real.cosh v.1 * Real.cos v.2)
    rw [← mul_assoc]
    exact mul_nonneg h0.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hφ).1 (abs_le.mp hφ).2)
  · exact norm_ringC ha v

/-- The neck beyond the core is the graph of the function `I` of its side over the ring. -/
theorem neckPiece_ring {χ ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {S a k b c s : ℝ} (hs : |s| = 1) {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} {v : ℝ × ℝ} (hv : 0 < s * v.1) (hS : S - 1 / 2 ≤ |v.1|) :
    neckPiece true χ ψ S a k b c B I v = ringSurface true a (I s) v := by
  have es : ((SignType.sign v.1 : SignType) : ℝ) = s := by
    rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
    · rw [sign_pos (by linarith)]; rfl
    · rw [sign_neg (by linarith)]; rfl
  have shift : v + endShift true χ ψ S a k b c v = v := by
    unfold endShift
    simp only [h1 (|v.1| - S) (by linarith), sub_self, zero_mul]
    exact add_zero _
  unfold neckPiece
  rw [ite_eq_right (by linarith), shift, es]

theorem doublingHalfNeck_graph {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃)
    {χ ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {S : ℝ} (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (ha : 0 < τ * A.boundaryWeight j) (r : Bool) {C : ℝ} {Z : ℂ → ExteriorAmbient}
    (hZ : IsHalfCollarChart h j B v (endSign r) C Z) :
    ∃ (f : ℝ × ℝ → ℝ) (Ψ : ℂ → ℂ), HalfCutGraph (fun q => halfFrame (realizationCriticalParameter d) (A.boundaryAngle j) (doublingHalfNeck h χ ψ S j B v q)) Z (τ * A.boundaryWeight j) S (endSign r) (Real.sqrt τ) (C * τ)
      (fun x => halfFrame (realizationCriticalParameter d) (A.boundaryAngle j) (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ := by
  obtain ⟨f, Ψ, -, b2, -, b4, b5⟩ := hZ
  refine ⟨f, Ψ, fun q q1 q2 q3 q4 q5 => ?_, b4, b5⟩
  obtain ⟨sx, nx⟩ := ringC_side ha q3
  have hs : |endSign r| = 1 := by cases r <;> simp [endSign]
  have b := b2 _ sx (by rw [nx]; exact q4) (by rw [nx]; exact q5) χ (τ * A.boundaryWeight j) (articleBridgeMiddleGraphTraceFreeCoefficient B) (τ * A.boundaryWeight j * finiteDoublingBoundaryForce d A j / realizationCriticalParameter d)
  congr 1
  unfold doublingHalfNeck
  rw [neckPiece_ring h1 hs q1 q2]
  unfold ringSurface
  simp only [ite_true]
  rw [b]
  rfl

theorem stackingHalfNeck_graph {τ : ℝ} {χ ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {S : ℝ} {a : ℝ} (ha : 0 < a) (c : ℝ) {C : ℝ} {θ : Real.Angle} {p : ℝ × ℝ} {u : stackCylinder → ℝ} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ}
    {outer : ℝ → ℝ × ℝ → ℝ} (r : Bool) {Z : ℂ → ExteriorAmbient} (hZ : IsStackCollarChart C τ θ p u B v outer (endSign r) Z) :
    ∃ (f : ℝ × ℝ → ℝ) (Ψ : ℂ → ℂ), HalfCutGraph (fun q => stackFrame θ p.1 p.2 (stackingHalfNeck τ χ ψ S a c B v outer q)) Z a S (endSign r) (Real.sqrt τ) (C * (τ * |Real.log τ|))
      (fun x => stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ := by
  obtain ⟨f, Ψ, -, b2, -, b4, b5⟩ := hZ
  refine ⟨f, Ψ, fun q q1 q2 q3 q4 q5 => ?_, b4, b5⟩
  obtain ⟨sx, nx⟩ := ringC_side ha q3
  have hs : |endSign r| = 1 := by cases r <;> simp [endSign]
  have b := b2 _ sx (by rw [nx]; exact q4) (by rw [nx]; exact q5) χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c
  congr 1
  unfold stackingHalfNeck
  rw [neckPiece_ring h1 hs q1 q2]
  unfold ringSurface
  simp only [ite_true]
  rw [b]
  rfl


end Steklov.Realization.Nonlinear
