module

public import SteklovLean.Realization.Analytic.NeckHomogeneousBoundarySeries

@[expose] public section

/-! # Actual Fourier coefficients of the reconstructed higher boundary series -/
open scoped NNReal ComplexConjugate
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def circleC2BoundaryPairTerm {α : ℝ≥0} (f : CircleC2Jet α) (k : ℕ) : C(AddCircle (2 * Real.pi), ℝ) :=
  circleC2HigherBoundaryTerm f false k + circleC2HigherBoundaryTerm f true k

def circleC2HigherBoundarySum {α : ℝ≥0} (f : CircleC2Jet α) : C(AddCircle (2 * Real.pi), ℝ) :=
  (∑' k, circleC2HigherBoundaryTerm f false k) + (∑' k, circleC2HigherBoundaryTerm f true k)

theorem hasSum_circleC2BoundaryPairTerm {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    HasSum (circleC2BoundaryPairTerm f) (circleC2HigherBoundarySum f) :=
  ((hasSum_homogeneousHigherBoundary (S := 1) (by norm_num) hα f f false true).summable.hasSum).add
    ((hasSum_homogeneousHigherBoundary (S := 1) (by norm_num) hα f f true true).summable.hasSum)

theorem circleC2HigherBoundaryTerm_norm_bound {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    ‖circleC2HigherBoundaryTerm f sine k‖ ≤ 2 * Real.pi * ‖f‖ / ((k + 2 : ℕ) : ℝ) ^ 2 := by
  have ht := continuousCylinderBoundaryCLM_homogeneousTerm (S := 1) (by norm_num) f f sine true k
  change continuousCylinderBoundaryCLM (by norm_num : (0 : ℝ) < 1) true
    (homogeneousHigherTerm (S := 1) f f sine k) = circleC2HigherBoundaryTerm f sine k at ht
  rw [← ht]
  have hb := (continuousCylinderBoundaryCLM (by norm_num : (0 : ℝ) < 1) true).le_opNorm
    (homogeneousHigherTerm (S := 1) f f sine k)
  calc
    _ ≤ ‖homogeneousHigherTerm (S := 1) f f sine k‖ := hb.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (norm_continuousCylinderBoundaryCLM_le (by norm_num : (0 : ℝ) < 1) true) (norm_nonneg _))
    _ ≤ Real.pi * (‖f‖ + ‖f‖) / ((k + 2 : ℕ) : ℝ) ^ 2 := homogeneousHigherTerm_norm_bound (by norm_num) hα f f sine k
    _ = _ := by ring

theorem circleC2BoundaryPairTerm_norm_bound {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (k : ℕ) :
    ‖circleC2BoundaryPairTerm f k‖ ≤ 4 * Real.pi * ‖f‖ / ((k + 2 : ℕ) : ℝ) ^ 2 := by
  have hc := circleC2HigherBoundaryTerm_norm_bound hα f false k
  have hs := circleC2HigherBoundaryTerm_norm_bound hα f true k
  exact (norm_add_le _ _).trans ((add_le_add hc hs).trans_eq (by ring))

theorem circleC2HigherBoundarySum_fourier_series {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (m : ℤ) :
    fourierCoeff (fun θ => (circleC2HigherBoundarySum f θ : ℂ)) m =
      ∑' k, fourierCoeff (fun θ => (circleC2BoundaryPairTerm f k θ : ℂ)) m := by
  have hp := hasSum_circleC2BoundaryPairTerm hα f
  have he (θ : AddCircle (2 * Real.pi)) : (circleC2HigherBoundarySum f θ : ℂ) =
      ∑' k, (circleC2BoundaryPairTerm f k θ : ℂ) := by
    have h := (ContinuousMap.evalCLM ℝ θ).hasSum hp
    change HasSum (fun k => circleC2BoundaryPairTerm f k θ) (circleC2HigherBoundarySum f θ) at h
    rw [← h.tsum_eq]
    exact Complex.ofRealCLM.map_tsum h.summable
  rw [show (fun θ => (circleC2HigherBoundarySum f θ : ℂ)) =
    (fun θ => ∑' k, (circleC2BoundaryPairTerm f k θ : ℂ)) from funext he]
  have hs : Summable (fun k : ℕ => 4 * Real.pi * ‖f‖ / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have hq : Summable (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    simpa only [mul_one_div] using hq.mul_left (4 * Real.pi * ‖f‖)
  apply circle_fourierCoeff_tsum (2 * Real.pi)
    (fun k => Complex.continuous_ofReal.comp (circleC2BoundaryPairTerm f k).continuous) hs
  intro k θ
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
    ((circleC2BoundaryPairTerm f k).norm_coe_le_norm θ).trans (circleC2BoundaryPairTerm_norm_bound hα f k)

theorem circleC2RealCoefficient_complex_pair {α : ℝ≥0} (f : CircleC2Jet α) (n : ℕ) :
    (((circleC2RealCoefficient f false n : ℝ) : ℂ) - Complex.I * circleC2RealCoefficient f true n) / 2 =
      fourierCoeff (fun θ => (f.val.1 θ : ℂ)) (n : ℤ) := by
  unfold circleC2RealCoefficient
  rw [angularMoment_fourierCoeff (2 * Real.pi) f.val.1.continuous,
    angularMoment_fourierCoeff (2 * Real.pi) f.val.1.continuous]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  apply Complex.ext <;> simp

theorem circleC2HigherBoundarySum_fourier_positive {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (k : ℕ) :
    fourierCoeff (fun θ => (circleC2HigherBoundarySum f θ : ℂ)) ((k + 2 : ℕ) : ℤ) =
      fourierCoeff (fun θ => (f.val.1 θ : ℂ)) ((k + 2 : ℕ) : ℤ) := by
  rw [circleC2HigherBoundarySum_fourier_series hα]
  have he (j : ℕ) : fourierCoeff (fun θ => (circleC2BoundaryPairTerm f j θ : ℂ)) ((k + 2 : ℕ) : ℤ) =
      if j = k then fourierCoeff (fun θ => (f.val.1 θ : ℂ)) ((j + 2 : ℕ) : ℤ) else 0 := by
    have h := fourierCoeff_real_mode_pair_positive (2 * Real.pi) (j + 2) (k + 2) (by omega) (by omega)
      (circleC2RealCoefficient f false (j + 2)) (circleC2RealCoefficient f true (j + 2))
    change fourierCoeff (fun θ => (circleC2BoundaryPairTerm f j θ : ℂ)) ((k + 2 : ℕ) : ℤ) = _ at h
    rw [circleC2RealCoefficient_complex_pair] at h
    by_cases hj : j = k
    · subst j
      simpa only [ite_true] using h
    · simpa only [show k + 2 ≠ j + 2 by omega, hj, ite_false] using h
  simp_rw [he]
  simp

theorem circleC2HigherBoundarySum_fourier_low {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (m : ℕ) (hm : m < 2) :
    fourierCoeff (fun θ => (circleC2HigherBoundarySum f θ : ℂ)) (m : ℤ) = 0 := by
  rw [circleC2HigherBoundarySum_fourier_series hα]
  trans ∑' _ : ℕ, (0 : ℂ)
  · apply tsum_congr
    intro k
    change fourierCoeff (fun θ => ((circleC2RealCoefficient f false (k + 2) * circleCosine (2 * Real.pi) ((k + 2 : ℕ) : ℤ) θ +
      circleC2RealCoefficient f true (k + 2) * circleSine (2 * Real.pi) ((k + 2 : ℕ) : ℤ) θ : ℝ) : ℂ)) (m : ℤ) = 0
    rw [fourierCoeff_real_mode_pair]
    simp only [show (m : ℤ) ≠ ((k + 2 : ℕ) : ℤ) by omega,
      show (m : ℤ) ≠ -((k + 2 : ℕ) : ℤ) by omega, ite_false, mul_zero, add_zero]
  · exact tsum_zero

end Steklov.Realization.Analytic.Neck
