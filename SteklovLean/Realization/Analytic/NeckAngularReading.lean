module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import SteklovLean.Realization.Analytic.Holder.CircleSynthesis
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! # Exact Fourier readings of the actual reconstructed higher-mode height
The real mode series has a source-derived summable majorant. Its actual Haar
Fourier coefficients are therefore exactly the constructed radial modes.
This identifies modal equations of the sum, not a pointwise C² cylinder PDE.
-/

open scoped NNReal ComplexConjugate
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

/-- Actual normalized Haar Fourier coefficient of the reconstructed height. -/
def higherAngularCoefficient {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (m : ℤ) : ℂ :=
  fourierCoeff (fun θ => (higherAngularSum hS q (σ, θ) : ℂ)) m

theorem higherAngularCoefficient_series {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (m : ℤ) :
    higherAngularCoefficient hS.le q σ m =
      ∑' n : ℕ, fourierCoeff (fun θ => (higherAngularTerm hS.le q n (σ, θ) : ℂ)) m := by
  have hc : ∀ n, Continuous (fun θ => (higherAngularTerm hS.le q n (σ, θ) : ℂ)) := by
    intro n
    exact Complex.continuous_ofReal.comp
      ((continuous_higherAngularTerm hS.le q n).comp (continuous_const.prodMk continuous_id))
  have hb : ∀ n θ, ‖(higherAngularTerm hS.le q n (σ, θ) : ℂ)‖ ≤ higherAngularMajorant q n := by
    intro n θ
    simpa only [Complex.norm_real, Real.norm_eq_abs] using higherAngularTerm_bound hS q n (σ, θ)
  have heq : (fun θ => (higherAngularSum hS.le q (σ, θ) : ℂ)) =
      fun θ => ∑' n : ℕ, (higherAngularTerm hS.le q n (σ, θ) : ℂ) := by
    funext θ
    exact Complex.ofRealCLM.map_tsum (summable_higherAngularTerm hS q (σ, θ))
  unfold higherAngularCoefficient
  rw [heq]
  exact circle_fourierCoeff_tsum (2 * Real.pi) hc (summable_higherAngularMajorant q) hb m


theorem higherAngularCoefficient_positive {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (k : ℕ) :
    higherAngularCoefficient hS.le q σ ((k + 2 : ℕ) : ℤ) =
      ((angularParticularMode hS.le q false (k + 2) σ : ℂ) -
        Complex.I * angularParticularMode hS.le q true (k + 2) σ) / 2 := by
  rw [higherAngularCoefficient_series hS q σ]
  have hc (n : ℕ) : fourierCoeff (fun θ => (higherAngularTerm hS.le q n (σ, θ) : ℂ)) ((k + 2 : ℕ) : ℤ) =
      if n = k then ((angularParticularMode hS.le q false (n + 2) σ : ℂ) -
        Complex.I * angularParticularMode hS.le q true (n + 2) σ) / 2 else 0 := by
    have h := fourierCoeff_real_mode_pair_positive (2 * Real.pi) (n + 2) (k + 2) (by omega) (by omega)
      (angularParticularMode hS.le q false (n + 2) σ) (angularParticularMode hS.le q true (n + 2) σ)
    by_cases hn : n = k
    · subst n
      simpa [higherAngularTerm] using h
    · have hne : k + 2 ≠ n + 2 := by omega
      simpa only [higherAngularTerm, hne, hn, ite_false] using h
  simp_rw [hc]
  simp

theorem higherAngularCoefficient_low {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (m : ℕ) (hm : m < 2) :
    higherAngularCoefficient hS.le q σ (m : ℤ) = 0 := by
  rw [higherAngularCoefficient_series hS q σ]
  trans ∑' _ : ℕ, (0 : ℂ)
  · apply tsum_congr
    intro n
    change fourierCoeff (fun θ => ((angularParticularMode hS.le q false (n + 2) σ *
      circleCosine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) θ +
      angularParticularMode hS.le q true (n + 2) σ * circleSine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) θ : ℝ) : ℂ)) (m : ℤ) = 0
    rw [fourierCoeff_real_mode_pair]
    have hpos : (m : ℤ) ≠ ((n + 2 : ℕ) : ℤ) := by omega
    have hneg : (m : ℤ) ≠ -((n + 2 : ℕ) : ℤ) := by omega
    simp only [hpos, hneg, ite_false, mul_zero, add_zero]
  · exact tsum_zero

/-- Both real coefficient readings, with the actual sine sign convention. -/
theorem higherAngularCoefficient_real_parts {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (k : ℕ) :
    2 * (higherAngularCoefficient hS.le q σ ((k + 2 : ℕ) : ℤ)).re =
      angularParticularMode hS.le q false (k + 2) σ ∧
    -2 * (higherAngularCoefficient hS.le q σ ((k + 2 : ℕ) : ℤ)).im =
      angularParticularMode hS.le q true (k + 2) σ := by
  rw [higherAngularCoefficient_positive hS q σ k]
  constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring


end Steklov.Realization.Analytic.Neck
