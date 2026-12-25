module

public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.AnnulusSheetOperator
public import SteklovLean.Realization.Flux.RegularCases

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface

@[expose] public section

/-! **The outer sheets go to infinity.** `endSheet_far`: a sheet with a regular end (`endSheet`) leaves every ball as `t → ∞`: its height over the catenoid grows at most linearly, the catenoid exponentially. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_2ff6100b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


open SteklovLean.Realization.Flux.CylinderEnd

/-- A sheet close to the catenoid is as large as the catenoid. -/
theorem outerSheet_large : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ}, 0 < c → c < 1 → ∀ (f : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) → ℝ) q, |f q| ≤ ε * ‖annulusCylinderPosition c q‖ → ‖annulusCylinderPosition c q‖ ≤ 4 + 2 * ‖outerSheet c f q‖ := by
  obtain ⟨ε, h0, H⟩ := endpoint_relative
  refine ⟨ε, h0, fun {c} hc hc1 f q hq => ?_⟩
  have n : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    have h := articleAnnulusCylinderNormal_unit c q
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  exact (H _ _ _ (annulusCylinderPosition_exterior hc hc1 q) n hq).2.2

theorem endSheet_far {M : Set ExteriorAmbient} {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {u : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) → ℝ} (h : SteklovLean.Realization.Flux.EndDecay.endSheet M c u) (K : ℝ) :
    ∃ B : ℝ, ∀ q : Pl, B ≤ q.1 → K ≤ ‖outerSheet c u (StackOuter.cylinderPoint (Real.artanh c) q)‖ := by
  obtain ⟨f, T, h1, h2, h3, h4, -⟩ := h
  obtain ⟨ε, e0, H⟩ := outerSheet_large
  obtain ⟨b, C, A, ex⟩ := h4.expansion h2
  have n0 : 0 < neckScale c := neckScale_pos hc hc1
  -- the radius is quadratic in `t`
  set D := (|b| + |C| + |A|) / (ε * neckScale c) * 4 with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨max (T + 2) (max (D + 1) ((|4 + 2 * K|) / neckScale c * 4 + 1)), fun q hq => ?_⟩
  obtain ⟨q1, q2⟩ := max_le_iff.mp hq
  obtain ⟨q2, q3⟩ := max_le_iff.mp q2
  have t1 : 1 ≤ q.1 := by linarith
  have ch : q.1 ^ 2 / 4 ≤ Real.cosh q.1 := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ q.1 by linarith)
    rw [Real.cosh_eq]
    have := Real.exp_pos (-q.1)
    nlinarith
  have big : neckScale c * (q.1 ^ 2 / 4) ≤ ‖annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) q)‖ := by
    refine (mul_le_mul_of_nonneg_left ch n0.le).trans ?_
    rw [StackOuter.cylinderPoint_eq (show Real.artanh c ≤ q.1 by linarith)]
    have e : annulusCylinderPosition c (⟨q.1, show Real.artanh c ≤ q.1 by linarith⟩, (q.2 : AddCircle (2 * Real.pi))) = annulusPosition c q.1 q.2 := annulusCylinderPosition_coe c _ _
    rw [e]
    exact radius_le_norm c q.1 q.2
  have low : |u (StackOuter.cylinderPoint (Real.artanh c) q)| ≤ ε * ‖annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) q)‖ := by
    rw [h3 q (by linarith)]
    have a := abs_le.mp (ex q q1)
    have e1 : Real.exp (-q.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have a2 : A * Real.exp (-q.1) ≤ |A| := (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg A) e1)
    have a3 : |b * q.1 + C| ≤ |b| * q.1 + |C| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (show 0 < q.1 by linarith)]
    have a4 := abs_le.mp a3
    have f1 : |f q| ≤ (|b| + |C| + |A|) * q.1 := by
      have p1 := mul_le_mul_of_nonneg_left t1 (abs_nonneg C)
      have p2 := mul_le_mul_of_nonneg_left t1 (abs_nonneg A)
      rw [abs_le]
      constructor <;> nlinarith [a.1, a.2, a4.1, a4.2]
    refine f1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left big e0.le))
    have d : |b| + |C| + |A| = D * (ε * neckScale c) / 4 := by rw [hD]; field_simp
    rw [d]
    have p : 0 ≤ ε * neckScale c * q.1 / 4 := by have := mul_pos e0 n0; positivity
    nlinarith [mul_le_mul_of_nonneg_left (show D ≤ q.1 by linarith) p]
  have a := big.trans (H hc hc1 u _ low)
  have k : |4 + 2 * K| ≤ neckScale c * (q.1 ^ 2 / 4) := by
    have k1 : |4 + 2 * K| / neckScale c * 4 ≤ q.1 := by linarith
    have k2 : |4 + 2 * K| ≤ neckScale c * (q.1 / 4) := by
      have : |4 + 2 * K| / neckScale c ≤ q.1 / 4 := by linarith
      rwa [div_le_iff₀' n0] at this
    refine k2.trans (mul_le_mul_of_nonneg_left ?_ n0.le)
    nlinarith
  linarith [le_abs_self (4 + 2 * K)]


end Steklov.Realization.Nonlinear
