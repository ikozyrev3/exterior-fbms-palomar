module

public import SteklovLean.Realization.Analytic.DoublingSheetAway

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the collars and the centres of the sheets of the doubling.** `DoublingMarks`: the centres of a sheet are the poles of the construction. `DoublingMarks.apart`: their collars are
disjoint. `doubling_half_piece`, `doubling_full_piece`: the collar maps `y ↦ S (Φ y) (H (Φ y))` of the constructed doubling satisfy `ChartPiece`, and also the conditions `HalfPiece`, `FullPiece` that
are used at the cuts. -/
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
local instance localInstance_fb23ea46_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The centres `(t j, θ j)` of the sheet are the poles of the construction**, each exactly once. -/
structure DoublingMarks {U W J : Type} [Fintype U] [Fintype W] {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) U W) (e : J ≃ U ⊕ W) (t θ : J → ℝ) : Prop where
  height : ∀ j, t j = (seamPole A (e j)).1
  angle : ∀ j, ((θ j : ℝ) : Real.Angle) = (seamPole A (e j)).2

theorem coe_wrap (x : ℝ) : ((wrap x : ℝ) : Real.Angle) = x := by
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨-round (x / (2 * Real.pi)), ?_⟩
  unfold wrap
  push_cast
  ring

theorem DoublingMarks.apart {U W J : Type} [Fintype U] [Fintype W] {d ε R : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {e : J ≃ U ⊕ W} {t θ l : J → ℝ}
    (h : DoublingMarks A e t θ) (gap : seamGap A ε) (hl : ∀ j, 1 / 2 ≤ l j) (hR : 0 < R) (hRε : R ≤ ε / 3) : CentresApart R t θ l := by
  intro q j k ne hj
  have lj : 0 < l j := by linarith [hl j]
  have lk : 0 < l k := by linarith [hl k]
  rw [norm_centreCoord lj] at hj
  have hj0 : 0 ≤ holeDist (t j) (θ j) q := Real.sqrt_nonneg _
  have hj1 : holeDist (t j) (θ j) q < 37 / 10 * R := by nlinarith [hl j]
  have g := gap.2 (e j) (e k) fun h => ne (e.injective h)
  have s : cylinderPoleChordSeparation (seamPole A (e j)) (seamPole A (e k)) = |t k - t j| + angleChord ((wrap (q.2 - θ j) - wrap (q.2 - θ k) : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, coe_wrap, coe_wrap, Real.Angle.coe_sub, Real.Angle.coe_sub, h.angle, h.angle, h.height, h.height]
    unfold cylinderPoleChordSeparation
    refine congrArg₂ (· + ·) rfl (congrArg angleChord ?_)
    exact (sub_sub_sub_cancel_left _ _ _).symm
  have a1 := abs_sub_le_holeDist (t j) (θ j) q
  have a2 := abs_sub_le_holeDist (t k) (θ k) q
  have b1 := abs_wrap_le_holeDist (t j) (θ j) q
  have b2 := abs_wrap_le_holeDist (t k) (θ k) q
  have c1 := angleChord_coe_le_abs (wrap (q.2 - θ j) - wrap (q.2 - θ k))
  have c2 := abs_sub (wrap (q.2 - θ j)) (wrap (q.2 - θ k))
  have c3 : |t k - t j| ≤ |q.1 - t j| + |q.1 - t k| := by
    rw [show t k - t j = (q.1 - t j) - (q.1 - t k) by ring]; exact abs_sub _ _
  rw [s] at g
  have far : 53 / 10 * R ≤ holeDist (t k) (θ k) q := by linarith
  refine ⟨?_, ?_⟩
  · rw [norm_centreCoord lk]
    nlinarith [hl k]
  · refine le_trans ?_ far
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hl j]

theorem HalfPiece.mono {σ σ' ε c θ R : ℝ} {Z : ℂ → ExteriorAmbient} (h : HalfPiece σ ε c θ R Z) (hσ : σ ≤ σ') (hR : 0 ≤ R) : HalfPiece σ' ε c θ R Z :=
  ⟨h.1, fun α s z₀ D h1 h2 h3 => h.2 α s z₀ D h1 h2 ((mul_le_mul_of_nonneg_right hσ hR).trans h3)⟩

theorem FullPiece.mono {σ σ' ε c t₀ θ₀ l R : ℝ} {Z : ℂ → ExteriorAmbient} (h : FullPiece σ ε c t₀ θ₀ l R Z) (hσ : σ ≤ σ') (hR : 0 ≤ R) : FullPiece σ' ε c t₀ θ₀ l R Z :=
  fun α s z₀ D h1 h2 h3 => h α s z₀ D h1 h2 ((mul_le_mul_of_nonneg_right hσ hR).trans h3)

/-- The outer sheet at a point given by the normal graph. -/
theorem doublingOuter_eq {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) U W) (i : Fin 2) {x : ℝ × ℝ}
    (hx : Real.artanh (realizationCriticalParameter d) ≤ x.1) : doublingOuter d τ A i x =
      endpoint (normalPhase (realizationCriticalParameter d) x, doublingSheets τ d A i (cylinderPoint (Real.artanh (realizationCriticalParameter d)) x)) :=
  outerSheet_lift (doublingSheets τ d A i) (fun x => doublingSheets τ d A i (cylinderPoint (Real.artanh (realizationCriticalParameter d)) x)) hx rfl


end Steklov.Realization.Analytic
