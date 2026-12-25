module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Analytic.NeckAngularModes

@[expose] public section

/-! # Actual circle Hölder values and lifted integration as bounded linear maps -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

def sourceToContinuousCLM {X : Type*} [MetricSpace X] [CompactSpace X] (α : ℝ≥0) :
    Source X α →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨values f, (values f).continuous⟩
      map_add' := by intro f g; ext x; rfl
      map_smul' := by intro c f; ext x; rfl }
    1 (fun f => by
      change ‖(⟨values f, (values f).continuous⟩ : C(X, ℝ))‖ ≤ 1 * ‖f‖
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      simpa only [Real.norm_eq_abs] using! abs_values_le_norm f x)

@[simp] theorem sourceToContinuousCLM_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (α : ℝ≥0) (f : Source X α) (x : X) : sourceToContinuousCLM α f x = values f x := rfl

theorem continuous_circleRealLift (f : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (fun t : ℝ => f (t : AddCircle (2 * Real.pi))) :=
  f.continuous.comp (by fun_prop)

def circleLiftIntegralLinear (t : ℝ) : C(AddCircle (2 * Real.pi), ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (0 : ℝ)..t, f (x : AddCircle (2 * Real.pi))
  map_add' f g := intervalIntegral.integral_add
    ((continuous_circleRealLift f).intervalIntegrable 0 t)
    ((continuous_circleRealLift g).intervalIntegrable 0 t)
  map_smul' c f := by
    change (∫ x in (0 : ℝ)..t, c * f (x : AddCircle (2 * Real.pi))) = c * _
    exact intervalIntegral.integral_const_mul _ _

theorem norm_circleLiftIntegralLinear_le (t : ℝ) (f : C(AddCircle (2 * Real.pi), ℝ)) :
    ‖circleLiftIntegralLinear t f‖ ≤ |t| * ‖f‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x (_ : x ∈ Set.uIoc (0 : ℝ) t) => f.norm_coe_le_norm (x : AddCircle (2 * Real.pi)))
  simpa only [circleLiftIntegralLinear, LinearMap.coe_mk, AddHom.coe_mk, sub_zero, mul_comm] using h

def circleLiftIntegralCLM (t : ℝ) : C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] ℝ :=
  (circleLiftIntegralLinear t).mkContinuous |t| (norm_circleLiftIntegralLinear_le t)

/-- Compatibility via actual lifted integrals forces the actual derivative. -/
theorem hasDerivAt_circle_of_integral (f g : C(AddCircle (2 * Real.pi), ℝ))
    (h : ∀ t : ℝ, f (t : AddCircle (2 * Real.pi)) - f 0 = circleLiftIntegralCLM t g) (t : ℝ) :
    HasDerivAt (fun x : ℝ => f (x : AddCircle (2 * Real.pi))) (g (t : AddCircle (2 * Real.pi))) t := by
  have hc := continuous_circleRealLift g
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (f 0)
  apply hd.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  have hx := h x
  change f (x : AddCircle (2 * Real.pi)) - f 0 = ∫ y in (0 : ℝ)..x, g (y : AddCircle (2 * Real.pi)) at hx
  linarith

theorem circle_integral_of_hasDerivAt (f g : C(AddCircle (2 * Real.pi), ℝ))
    (h : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f (x : AddCircle (2 * Real.pi)))
      (g (t : AddCircle (2 * Real.pi))) t) (t : ℝ) :
    f (t : AddCircle (2 * Real.pi)) - f 0 = circleLiftIntegralCLM t g := by
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((continuous_circleRealLift g).intervalIntegrable 0 t)).symm

end Steklov.Realization.Analytic.Holder
