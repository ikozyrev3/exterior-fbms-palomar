module

public import SteklovLean.Realization.Analytic.Holder.CircleFourierExt
public import SteklovLean.Realization.Analytic.Holder.CircleHighProjection
public import SteklovLean.Realization.Analytic.NeckHigherBoundaryFourier

@[expose] public section

/-! # Exact continuous boundary attainment of the reconstructed higher heights
Fourier uniqueness identifies the actual boundary sum with the independent
mean/first subtraction. The limit PDE and normal derivative remain separate.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem circleC2HigherBoundarySum_eq_high {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    circleC2HigherBoundarySum f =
      ⟨circleHighPart (2 * Real.pi) f.val.1, continuous_circleHighPart (2 * Real.pi) f.val.1.continuous⟩ := by
  apply circleReal_eq_of_nonneg_fourierCoeff_eq (2 * Real.pi)
  intro n
  change fourierCoeff (fun θ => (circleC2HigherBoundarySum f θ : ℂ)) (n : ℤ) =
    fourierCoeff (fun θ => (circleHighPart (2 * Real.pi) f.val.1 θ : ℂ)) (n : ℤ)
  rw [fourierCoeff_circleHighPart (2 * Real.pi) f.val.1.continuous]
  by_cases hn : n < 2
  · have hc : (n : ℤ) = 0 ∨ (n : ℤ) = 1 ∨ (n : ℤ) = -1 := by omega
    simp only [hc, ite_true]
    exact circleC2HigherBoundarySum_fourier_low hα f n hn
  · have hc : ¬((n : ℤ) = 0 ∨ (n : ℤ) = 1 ∨ (n : ℤ) = -1) := by omega
    simp only [hc, ite_false]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    exact circleC2HigherBoundarySum_fourier_positive hα f k

theorem homogeneousHigherSumAll_boundary_eq_high {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (right : Bool) :
    continuousCylinderBoundaryCLM hS right (homogeneousHigherSumAll S f g) =
      ⟨circleHighPart (2 * Real.pi) (if right then g.val.1 else f.val.1),
        continuous_circleHighPart (2 * Real.pi) (by cases right <;> exact ContinuousMap.continuous _)⟩ := by
  rw [homogeneousHigherSumAll_boundary hS hα]
  cases right
  · exact circleC2HigherBoundarySum_eq_high hα f
  · exact circleC2HigherBoundarySum_eq_high hα g

theorem homogeneousHigherSumAll_endpoint_eq_high {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    homogeneousHigherSumAll S f g (cylinderEndpoint hS right, θ) =
      circleHighPart (2 * Real.pi) (if right then g.val.1 else f.val.1) θ :=
  congrArg (fun H : C(AddCircle (2 * Real.pi), ℝ) => H θ)
    (homogeneousHigherSumAll_boundary_eq_high hS hα f g right)

theorem circleHighPart_eq_self_of_low_moments (f : C(AddCircle (2 * Real.pi), ℝ))
    (h : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f sine (n.val : ℤ) = 0) :
    circleHighPart (2 * Real.pi) f = f := by
  have hm : circleMean (2 * Real.pi) f = 0 := by
    have h0 := h false 0
    change angularMoment (2 * Real.pi) f false 0 = 0 at h0
    simpa only [angularMoment, realAngularMode, Bool.false_eq_true, ite_false, circleCosine,
      fourier_zero, Complex.one_re, one_mul, circleMean] using h0
  have hc := h false 1
  have hs := h true 1
  change angularMoment (2 * Real.pi) f false 1 = 0 at hc
  change angularMoment (2 * Real.pi) f true 1 = 0 at hs
  rw [angularMoment_fourierCoeff (2 * Real.pi) f.continuous] at hc hs
  simp only [Bool.false_eq_true, ite_false, ite_true] at hc hs
  have hz : fourierCoeff (fun θ => (f θ : ℂ)) 1 = 0 := by
    apply Complex.ext
    · simpa only [Complex.zero_re] using hc
    · simpa only [Complex.zero_im] using neg_eq_zero.mp hs
  funext θ
  simp only [circleHighPart, circleLowPart, hm, hz, Complex.zero_re, Complex.zero_im,
    mul_zero, zero_mul, add_zero, sub_zero]


end Steklov.Realization.Analytic.Neck
