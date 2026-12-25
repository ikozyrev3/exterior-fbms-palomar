module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Analytic.NeckPiece
public import SteklovLean.Realization.Finite.SphereCurves
public import SteklovLean.Realization.Nonlinear.CollarPieces

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Flux
end SteklovLean.Realization.Flux

@[expose] public section

/-! **The rims and the infinity of the glued charts.** `neckPiece_rim`: the edges `φ = ±π/2` of a half neck lie on the unit sphere. `gluedChart_rim`: so does the edge of a sheet, if this holds for the chart outside the collars. `gluedChart_far`: if the outer chart goes to infinity, so does the sheet. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_517be104_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- **The edges of a half neck lie on the unit sphere.** -/
theorem neckPiece_rim (χ ψ : ℝ → ℝ) (S a k c : ℝ) (B : Pl → ℝ) (X : ℝ → ℂ → ℝ) {v : Pl} (h : |v.2| = Real.pi / 2) : ‖neckPiece true χ ψ S a k 0 c B X v‖ = 1 := by
  have cs : Real.cos v.2 = 0 := by rw [← Real.cos_abs, h, Real.cos_pi_div_two]
  unfold neckPiece
  split_ifs
  · refine SteklovLean.Realization.Finite.StackOuter.sphereChart_axis ?_
    refine (forced_first χ a k c (fun u v => B (u, v)) v.1 v.2).trans ?_
    rw [cs, zero_mul]
  · refine SteklovLean.Realization.Finite.StackOuter.sphereChart_axis ?_
    have e : (v + endShift true χ ψ S a k 0 c v).2 = v.2 := by simp [endShift]
    have z : (ringC a (v + endShift true χ ψ S a k 0 c v)).re = 0 := by
      change a * (Real.cosh _ * Real.cos (v + endShift true χ ψ S a k 0 c v).2) = 0
      rw [e, cs, mul_zero, mul_zero]
    rw [z]; simp [BridgeCurvature.vec]

variable {J : Type} {R : ℝ} {t θ l : J → ℝ} {O : Pl → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient}

theorem gluedChart_out {q : Pl} (h : ∀ j, 37 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) : gluedChart R t θ l O Z q = O q := by
  unfold gluedChart pickDisc
  rw [dite_eq_right]
  rintro ⟨j, hj⟩
  exact absurd hj (not_lt.mpr (h j))

/-- **The edge of a sheet lies on the unit sphere.** -/
theorem gluedChart_rim {ε c : ℝ} (hR : 0 < R) (pieces : CollarPieces ε c R t θ O Z) (apart : CentresApart R t θ fun j => annulusRadius c (t j)) (large : ∀ j, 7 / 4 * R ≤ annulusRadius c (t j)) (per : ∀ a b, O (a, b + 2 * Real.pi) = O (a, b))
    {q : Pl} (hq : q.1 = Real.artanh c) (hO : (∀ j, 7 / 4 * R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) → ‖O q‖ = 1) (out : ∀ j, R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) :
    ‖gluedChart R t θ (fun j => annulusRadius c (t j)) O Z q‖ = 1 := by
  have lp (j : J) : 0 < annulusRadius c (t j) := lt_of_lt_of_le (by positivity) (large j)
  by_cases h : ∀ j, 7 / 4 * R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖
  · rw [gluedChart_away lp per (fun j => (pieces j).1) hq.ge fun j => (by linarith : 33 / 20 * R ≤ 7 / 4 * R).trans (h j)]
    exact hO h
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [gluedChart_near apart (hj.trans (by linarith))]
    have re : (centreCoord (t j) (θ j) (annulusRadius c (t j)) q).re = annulusRadius c (t j) * (q.1 - t j) := rfl
    rcases (pieces j).2 with ⟨tj, edge, -⟩ | far
    · exact (edge _ (by rw [re, hq, tj, sub_self, mul_zero]) (by linarith [out j]) (by linarith)).1
    · exfalso
      have a := Complex.abs_re_le_norm (centreCoord (t j) (θ j) (annulusRadius c (t j)) q)
      rw [re, abs_mul, abs_of_pos (lp j), hq, abs_sub_comm, abs_of_nonneg (by linarith)] at a
      have := mul_le_mul_of_nonneg_left (show 1 ≤ t j - Real.artanh c by linarith) (lp j).le
      linarith [large j]

/-- **The sheets go to infinity.** -/
theorem gluedChart_far [Finite J] (hl : ∀ j, 0 < l j) (hO : ∀ K : ℝ, ∃ B : ℝ, ∀ q : Pl, B ≤ q.1 → K ≤ ‖O q‖) (K : ℝ) : ∃ B : ℝ, ∀ q : Pl, B ≤ q.1 → gluedChart R t θ l O Z q = O q ∧ K ≤ ‖gluedChart R t θ l O Z q‖ := by
  obtain ⟨B₁, h1⟩ := hO K
  obtain ⟨B₂, h2⟩ := (finite_range fun j => t j + 37 / 20 * R / l j).bddAbove
  refine ⟨max B₁ B₂, fun q hq => ?_⟩
  have e : gluedChart R t θ l O Z q = O q := by
    refine gluedChart_out fun j => ?_
    have a : t j + 37 / 20 * R / l j ≤ q.1 := (h2 ⟨j, rfl⟩).trans ((le_max_right _ _).trans hq)
    have b : 37 / 20 * R ≤ l j * (q.1 - t j) := by
      rw [← div_le_iff₀' (hl j)]; linarith
    exact b.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (centreCoord (t j) (θ j) (l j) q)))
  exact ⟨e, by rw [e]; exact h1 q ((le_max_left _ _).trans hq)⟩


end Steklov.Realization.Nonlinear
