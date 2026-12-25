module

public import SteklovLean.Realization.Analytic.NeckHomogeneousAngularDifferentiation
public import SteklovLean.Realization.Analytic.NeckTestOperator

@[expose] public section

/-! # Pointwise classical Jacobi equation for the reconstructed higher height
Both pure second derivatives are genuine coordinate derivatives of the
original continuous height. Joint C²,α estimates and endpoint traces are
separate obligations.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem homogeneousHigherSum_jacobi_on_strip {S δ t : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (ht : t ∈ Set.Ioo (-S + δ) (S - δ)) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (θ : ℝ) :
    cylinderJacobi (fun p : ℝ × ℝ => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine)
      p.1 (p.2 : AddCircle (2 * Real.pi))) (t, θ) = 0 := by
  let a := homogeneousHigherAmplitude S f g sine t
  let v : ℕ → ℝ := fun k => a k * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ)
    (θ : AddCircle (2 * Real.pi))
  let r : ℕ → ℝ := fun k => harmonicDirichletSecond (k + 2) S
    (circleC2RealCoefficient f sine (k + 2)) (circleC2RealCoefficient g sine (k + 2)) sine
    (t, (θ : AddCircle (2 * Real.pi)))
  let q : ℕ → ℝ := fun k => -((k + 2 : ℕ) : ℝ)^2 * v k
  have htcc : t ∈ Set.Icc (-S + δ) (S - δ) := ⟨ht.1.le, ht.2.le⟩
  have h0 : Summable (fun k => |a k|) := by
    simpa only [pow_zero, one_mul] using summable_homogeneousHigherAmplitude_moments hS hδ htcc hα f g sine 0
  have h2 : Summable (fun k => ((k + 2 : ℕ) : ℝ)^2 * |a k|) :=
    summable_homogeneousHigherAmplitude_moments hS hδ htcc hα f g sine 2
  have hv : Summable v := summable_higherTrigonometric_terms h0 sine θ
  have hq : Summable q := by
    apply Summable.of_norm_bounded h2
    intro k
    change ‖-((k + 2 : ℕ) : ℝ)^2 * (a k * _)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _) (abs_nonneg (a k))
  have hr : Summable r := by
    apply Summable.of_norm_bounded (summable_norm_homogeneousHigherSecondOnStrip hS hδ hα f g sine)
    intro k
    let p : AngularCylinder (S - δ) := (⟨t, ⟨by linarith [ht.1], ht.2.le⟩⟩, (θ : AddCircle (2 * Real.pi)))
    exact (homogeneousHigherSecondOnStrip S δ f g sine k).norm_coe_le_norm p
  have hz (k : ℕ) : r k + q k + 2 * neckPotential t * v k = 0 := by
    change (((k + 2 : ℕ) : ℝ)^2 - 2 * neckPotential t) *
      (homogeneousHigherAmplitude S f g sine t k * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ)
        (θ : AddCircle (2 * Real.pi))) + _ + _ = 0
    change (((k + 2 : ℕ) : ℝ)^2 - 2 * neckPotential t) * v k +
      -((k + 2 : ℕ) : ℝ)^2 * v k + 2 * neckPotential t * v k = 0
    ring
  have he : (∑' k, r k) + (∑' k, q k) + 2 * neckPotential t * (∑' k, v k) = 0 := by
    rw [← hr.tsum_add hq, ← hv.tsum_mul_left, ← (hr.add hq).tsum_add (hv.mul_left (2 * neckPotential t))]
    simp only [hz, tsum_zero]
  unfold cylinderJacobi
  rw [(hasDerivAt_deriv_continued_homogeneousHigherSum hS hδ hα f g sine
    (θ : AddCircle (2 * Real.pi)) ht).deriv,
    angular_second_deriv_continued_homogeneousHigherSum hS hδ htcc hα f g sine θ]
  have hvsum : continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) t
      (θ : AddCircle (2 * Real.pi)) = ∑' k, v k := by
    have heq := congrFun (continued_homogeneousHigherSum_angular_eq hS hα f g sine
      (show t ∈ Set.Icc (-S) S from ⟨by linarith [ht.1], by linarith [ht.2]⟩)) θ
    exact heq
  change homogeneousSecondRadialLift S f g sine (θ : AddCircle (2 * Real.pi)) t +
    higherTrigonometricSecond (homogeneousHigherAmplitude S f g sine t) sine θ +
    2 * neckPotential t * continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) t
      (θ : AddCircle (2 * Real.pi)) = 0
  rw [hvsum]
  exact he

theorem exists_strict_neck_margin {S t : ℝ} (ht : t ∈ Set.Ioo (-S) S) :
    ∃ δ : ℝ, 0 < δ ∧ t ∈ Set.Ioo (-S + δ) (S - δ) := by
  have hl : 0 < t + S := by linarith [ht.1]
  have hr : 0 < S - t := by linarith [ht.2]
  refine ⟨min (t + S) (S - t) / 2, by positivity, ?_⟩
  constructor
  · linarith [min_le_left (t + S) (S - t), ht.1]
  · linarith [min_le_right (t + S) (S - t), ht.2]

theorem homogeneousHigherSum_jacobi {S t : ℝ} (hS : 0 < S)
    (ht : t ∈ Set.Ioo (-S) S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (θ : ℝ) :
    cylinderJacobi (fun p : ℝ × ℝ => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine)
      p.1 (p.2 : AddCircle (2 * Real.pi))) (t, θ) = 0 := by
  obtain ⟨δ, hδ, htδ⟩ := exists_strict_neck_margin ht
  exact homogeneousHigherSum_jacobi_on_strip hS hδ htδ hα f g sine θ

end Steklov.Realization.Analytic.Neck
