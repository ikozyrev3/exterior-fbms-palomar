module

public import SteklovLean.Realization.Analytic.Holder.CircleOrthogonality
public import SteklovLean.Realization.Analytic.NeckAngularC0
public import SteklovLean.Realization.Analytic.NeckBoundaryErrorLinearity
public import SteklovLean.Realization.Analytic.NeckFiniteDirichletError

@[expose] public section

/-! # Bounded normalized angular readings of actual continuous cylinder maps -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory
local instance localInstance_b13fc695_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_continuous_angularMoment_le (F : C(AddCircle (2 * Real.pi), ℝ)) (sine : Bool) (n : ℤ) :
    ‖angularMoment (2 * Real.pi) F sine n‖ ≤ ‖F‖ := by
  have hb : ∀ᵐ θ ∂(AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))),
      ‖realAngularMode (2 * Real.pi) sine n θ * F θ‖ ≤ ‖F‖ := by
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_realAngularMode_le_one _ _ _) (abs_nonneg _)).trans
      (by simpa only [one_mul, ← Real.norm_eq_abs] using F.norm_coe_le_norm θ)
  simpa only [angularMoment, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using!
    norm_integral_le_of_norm_le_const hb

def continuousAngularMomentCLM (sine : Bool) (n : ℤ) : C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F => angularMoment (2 * Real.pi) F sine n
      map_add' F G := angularMoment_continuous_add F G sine n
      map_smul' c F := angularMoment_continuous_smul F c sine n }
    1 (fun F => by
      change ‖angularMoment (2 * Real.pi) F sine n‖ ≤ 1 * ‖F‖
      simpa only [one_mul] using norm_continuous_angularMoment_le F sine n)

def cylinderSliceCLM {S : ℝ} (t : Set.Icc (-S) S) : C(AngularCylinder S, ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun F => ⟨fun θ => F (t, θ), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      map_add' F G := rfl
      map_smul' c F := rfl }
    1 (fun F => (ContinuousMap.norm_le _ (by positivity)).mpr
      (fun θ => by
        change ‖F (t, θ)‖ ≤ 1 * ‖F‖
        simpa only [one_mul] using F.norm_coe_le_norm (t, θ)))

def cylinderMomentCLM {S : ℝ} (t : Set.Icc (-S) S) (sine : Bool) (n : ℤ) : C(AngularCylinder S, ℝ) →L[ℝ] ℝ :=
  (continuousAngularMomentCLM sine n).comp (cylinderSliceCLM t)

theorem angularMoment_higher_mode_first (a : ℝ) (sine read : Bool) {n : ℕ} (hn : 2 ≤ n) :
    angularMoment (2 * Real.pi) (fun θ => a * realAngularMode (2 * Real.pi) sine (n : ℤ) θ) read 1 = 0 := by
  have he : (fun θ => a * realAngularMode (2 * Real.pi) sine (n : ℤ) θ) =
      realCirclePair (2 * Real.pi) n (if sine then 0 else a) (if sine then a else 0) := by
    funext θ
    cases sine <;> simp only [realAngularMode, realCirclePair, Bool.false_eq_true, ite_false, ite_true, zero_mul, zero_add, add_zero]
  rw [he]
  have h := realCirclePair_moment (2 * Real.pi) n 1 (by omega) (by norm_num)
    (if sine then 0 else a) (if sine then a else 0) read
  simpa only [Nat.cast_one, show (1 : ℕ) ≠ n by omega, ite_false] using! h

end Steklov.Realization.Analytic.Neck
