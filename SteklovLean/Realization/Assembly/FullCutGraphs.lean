module

public import SteklovLean.Realization.Analytic.FullCollarOnSurface
public import SteklovLean.Realization.Assembly.FullCutChange
public import SteklovLean.Realization.Assembly.FullCutPlane

@[expose] public section

/-! **The full necks of the doublings and their collar charts are graphs of one function near the cut**, and the coordinate change at every point of the cut. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.MazetMendesHalfCylinder
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_8cf195ab_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

theorem fullPlane_place {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)) (f : Pl → ℝ) (x : ℂ) :
    fullPlane hc hc1 p.1 (Real.Angle.toReal p.2) (fullPlace hc hc1 p (articlePregluingVerticalGraphPoint f (x.re, x.im))) = x := by
  have e : fullPlace hc hc1 p (articlePregluingVerticalGraphPoint f (x.re, x.im)) - annulusPosition c p.1 (Real.Angle.toReal p.2) =
      fullFrame hc hc1 p.1 (Real.Angle.toReal p.2) (articlePregluingVerticalGraphPoint f (x.re, x.im)) := by
    have ep : annulusCylinderPosition c p = annulusPosition c p.1 (Real.Angle.toReal p.2) := by
      rw [annulusCylinderPosition_eq_canonical_lift p p, cylinderPoleCoordinates_self]
      simp
    rw [fullPlace_apply, ep]
    exact add_sub_cancel_left _ _
  unfold fullPlane
  rw [e, LinearIsometryEquiv.symm_apply_apply]
  apply Complex.ext <;> simp [chartSplit, articlePregluingVerticalGraphPoint]

theorem doublingFullNeck_graph {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : fullGraphs A τ d) {χ ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {S : ℝ} (i : U)
    (B gap : Pl → ℝ) (ha : 0 < τ * A.fullWeight i) (r : Bool) {C : ℝ} {Z : ℂ → ExteriorAmbient} (hZ : IsFullCollarChart hc hc1 h i B gap (endSign r) C Z) :
    ∃ (f : Pl → ℝ) (Ψ : ℂ → ℂ), FullCutGraph (fun q => fullPlace hc hc1 (A.fullPole i).val (doublingFullNeck hc hc1 h χ ψ S i B gap q)) Z (τ * A.fullWeight i) S (endSign r) (Real.sqrt τ) (C * τ)
      (fun x => fullPlace hc hc1 (A.fullPole i).val (articlePregluingVerticalGraphPoint f (x.re, x.im))) Ψ := by
  obtain ⟨f, Ψ, -, b2, -, b4, b5⟩ := hZ
  refine ⟨f, Ψ, fun v v1 v2 v3 v4 => ?_, b4, b5⟩
  have nx : ‖ringC (τ * A.fullWeight i) v‖ = τ * A.fullWeight i * Real.cosh v.1 := norm_ringC ha v
  have hs : |endSign r| = 1 := by cases r <;> simp [endSign]
  have es : ((SignType.sign v.1 : SignType) : ℝ) = endSign r := by
    rcases eq_or_eq_neg_of_abs_eq hs with e | e
    · rw [e] at v1 ⊢; rw [sign_pos (by linarith)]; rfl
    · rw [e] at v1 ⊢; rw [sign_neg (by linarith)]; rfl
  have shift (k b' c : ℝ) : v + endShift false χ ψ S (τ * A.fullWeight i) k b' c v = v := by
    unfold endShift
    simp only [h1 (|v.1| - S) (by linarith), sub_self, zero_mul]
    exact add_zero _
  change fullPlace hc hc1 (A.fullPole i).val _ = _
  congr 1
  unfold doublingFullNeck neckPiece
  rw [ite_eq_right (by linarith)]
  simp only [shift]
  unfold ringSurface
  simp only [es, Bool.false_eq_true, ite_false]
  rw [b2 _ (by rw [nx]; exact v3) (by rw [nx]; exact v4)]
  rfl


end Steklov.Realization.Nonlinear
