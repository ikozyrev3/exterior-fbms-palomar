module

public import SteklovLean.Realization.Analytic.NeckHomogeneousAngularDifferentiation
public import SteklovLean.Realization.Analytic.NeckHomogeneousBoundarySeries

@[expose] public section

/-! # Actual pure coordinate derivatives of the full higher height -/
open scoped NNReal Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem hasDerivAt_radial_homogeneousHigherSumAll {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Ioo (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x => continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) x θ)
      (homogeneousFirstRadialLift S f g false θ t + homogeneousFirstRadialLift S f g true θ t) t :=
  (hasDerivAt_continued_homogeneousHigherSum hS hδ hα f g false θ ht).add
    (hasDerivAt_continued_homogeneousHigherSum hS hδ hα f g true θ ht)

theorem hasDerivAt_radial_deriv_homogeneousHigherSumAll {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Ioo (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (deriv (fun x => continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) x θ))
      (homogeneousSecondRadialLift S f g false θ t + homogeneousSecondRadialLift S f g true θ t) t := by
  apply ((hasDerivAt_homogeneousFirstRadialLift hS hδ hα f g false θ ht).add
    (hasDerivAt_homogeneousFirstRadialLift hS hδ hα f g true θ ht)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact (hasDerivAt_radial_homogeneousHigherSumAll hS hδ hx hα f g θ).deriv

theorem hasDerivAt_angular_homogeneousHigherSumAll {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) t (x : AddCircle (2 * Real.pi)))
      (higherTrigonometricFirst (homogeneousHigherAmplitude S f g false t) false θ +
        higherTrigonometricFirst (homogeneousHigherAmplitude S f g true t) true θ) θ :=
  (hasDerivAt_angular_continued_homogeneousHigherSum hS hδ ht hα f g false θ).add
    (hasDerivAt_angular_continued_homogeneousHigherSum hS hδ ht hα f g true θ)

theorem hasDerivAt_angular_deriv_homogeneousHigherSumAll {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (θ : ℝ) :
    HasDerivAt (deriv (fun x : ℝ => continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) t (x : AddCircle (2 * Real.pi))))
      (higherTrigonometricSecond (homogeneousHigherAmplitude S f g false t) false θ +
        higherTrigonometricSecond (homogeneousHigherAmplitude S f g true t) true θ) θ := by
  have he : deriv (fun x : ℝ => continuedCylinderMap hS.le (homogeneousHigherSumAll S f g) t (x : AddCircle (2 * Real.pi))) =
      fun x => higherTrigonometricFirst (homogeneousHigherAmplitude S f g false t) false x +
        higherTrigonometricFirst (homogeneousHigherAmplitude S f g true t) true x :=
    funext fun x => (hasDerivAt_angular_homogeneousHigherSumAll hS hδ ht hα f g x).deriv
  rw [he]
  exact (hasDerivAt_higherTrigonometricFirst
    (by simpa only [pow_one] using summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g false 1)
    (summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g false 2) false θ).add
    (hasDerivAt_higherTrigonometricFirst
    (by simpa only [pow_one] using summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g true 1)
    (summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g true 2) true θ)

end Steklov.Realization.Analytic.Neck
