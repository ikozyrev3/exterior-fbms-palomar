module

public import SteklovLean.Realization.Analytic.Holder.HigherTrigonometricDifferentiation
public import SteklovLean.Realization.Analytic.NeckHomogeneousRadialDifferentiation

@[expose] public section

/-! # Actual angular derivatives of the higher homogeneous height
Polynomial coefficient moments are derived from interior exponential damping.
All angular differentiation is of the real periodic lift of the actual height.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def homogeneousHigherAmplitude (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α)
    (sine : Bool) (t : ℝ) (k : ℕ) : ℝ :=
  modeDirichlet ((k + 2 : ℕ) : ℝ) S (circleC2RealCoefficient f sine (k + 2))
    (circleC2RealCoefficient g sine (k + 2)) t

theorem homogeneousHigherAmplitude_decay {S δ t : ℝ} (hS : 0 < S) (hδ : 0 ≤ δ)
    (ht : t ∈ Set.Icc (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    |homogeneousHigherAmplitude S f g sine t k| ≤
      (Real.pi * (‖f‖ + ‖g‖)) * Real.exp (-((k + 2 : ℕ) : ℝ) * δ / 2) := by
  have hb := add_le_add (circleC2RealCoefficient_coarse_bound hα f sine (k + 2) (by omega))
    (circleC2RealCoefficient_coarse_bound hα g sine (k + 2) (by omega))
  have h := abs_modeDirichlet_interior_decay
    (show (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by exact_mod_cast (show 2 ≤ k + 2 by omega)) hS hδ ht
    (circleC2RealCoefficient f sine (k + 2)) (circleC2RealCoefficient g sine (k + 2))
  exact h.trans (mul_le_mul_of_nonneg_right (hb.trans_eq (mul_add _ _ _).symm) (Real.exp_pos _).le)

theorem summable_homogeneousHigherAmplitude_moments {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (m : ℕ) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ)^m * |homogeneousHigherAmplitude S f g sine t k|) := by
  have hs : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ)^m *
      ((Real.pi * (‖f‖ + ‖g‖)) * Real.exp (-((k + 2 : ℕ) : ℝ) * δ / 2))) := by
    convert! (summable_shifted_frequency_damping m (show 0 < δ / 2 by positivity)).mul_left
      (Real.pi * (‖f‖ + ‖g‖)) using 1
    ext k
    rw [show -((k + 2 : ℕ) : ℝ) * (δ / 2) = -((k + 2 : ℕ) : ℝ) * δ / 2 by ring]
    ring
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun k => mul_le_mul_of_nonneg_left (homogeneousHigherAmplitude_decay hS hδ.le ht hα f g sine k) (by positivity)) hs

theorem continued_homogeneousHigherSum_angular_eq {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool) {t : ℝ} (ht : t ∈ Set.Icc (-S) S) :
    (fun θ : ℝ => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) t
      (θ : AddCircle (2 * Real.pi))) =
      higherTrigonometricSeries (homogeneousHigherAmplitude S f g sine t) sine := by
  funext θ
  unfold continuedCylinderMap
  rw [Set.projIcc_of_mem _ ht]
  exact (homogeneousHeightRadialLift_eq hS hα f g sine (θ : AddCircle (2 * Real.pi)) ⟨t, ht⟩).symm

theorem hasDerivAt_angular_continued_homogeneousHigherSum {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) t
      (x : AddCircle (2 * Real.pi)))
      (higherTrigonometricFirst (homogeneousHigherAmplitude S f g sine t) sine θ) θ := by
  rw [continued_homogeneousHigherSum_angular_eq hS hα f g sine
    (show t ∈ Set.Icc (-S) S from ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  apply hasDerivAt_higherTrigonometricSeries
  · simpa only [pow_zero, one_mul] using summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g sine 0
  · simpa only [pow_one] using summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g sine 1

theorem angular_second_deriv_continued_homogeneousHigherSum {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (θ : ℝ) :
    deriv (deriv (fun x : ℝ => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) t
      (x : AddCircle (2 * Real.pi)))) θ =
      higherTrigonometricSecond (homogeneousHigherAmplitude S f g sine t) sine θ := by
  rw [continued_homogeneousHigherSum_angular_eq hS hα f g sine
    (show t ∈ Set.Icc (-S) S from ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  apply higherTrigonometric_second_deriv
  · simpa only [pow_zero, one_mul] using summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g sine 0
  · simpa only [pow_one] using summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g sine 1
  · exact summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g sine 2

theorem hasDerivAt_deriv_angular_continued_homogeneousHigherSum {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (θ : ℝ) :
    HasDerivAt (deriv (fun x : ℝ => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) t
      (x : AddCircle (2 * Real.pi))))
      (higherTrigonometricSecond (homogeneousHigherAmplitude S f g sine t) sine θ) θ := by
  have he : deriv (fun x : ℝ => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) t
      (x : AddCircle (2 * Real.pi))) =
      higherTrigonometricFirst (homogeneousHigherAmplitude S f g sine t) sine :=
    funext fun x => (hasDerivAt_angular_continued_homogeneousHigherSum hS hδ ht hα f g sine x).deriv
  rw [he]
  apply hasDerivAt_higherTrigonometricFirst
  · simpa only [pow_one] using summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g sine 1
  · exact summable_homogeneousHigherAmplitude_moments hS hδ ht hα f g sine 2

end Steklov.Realization.Analytic.Neck
