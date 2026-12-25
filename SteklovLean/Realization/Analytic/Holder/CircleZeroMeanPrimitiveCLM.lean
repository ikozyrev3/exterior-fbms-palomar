module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugateMeanZeroEquiv
public import SteklovLean.Realization.Analytic.Holder.CircleZeroMeanPrimitive

@[expose] public section

/-! Bounded linear zero-mean periodic integration of actual Holder sources.
The derivative and zero Haar mean are proved for the represented primitive. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_3d18c14f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem circleMeanZeroSource_integral_zero (α : ℝ≥0) (q : CircleMeanZeroSource α) :
    (∫ θ, sourceToContinuousCLM α q.val θ ∂AddCircle.haarAddCircle)=0 := by
  have h : angularMoment (2*Real.pi) (sourceToContinuousCLM α q.val) false 0=0 := q.property
  simpa only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,
    fourier_zero,Complex.one_re,one_mul] using h

def zeroMeanCirclePrimitiveLinear (α : ℝ≥0) :
    CircleMeanZeroSource α →ₗ[ℝ] C(AddCircle (2*Real.pi),ℝ) where
  toFun q := zeroMeanCirclePrimitive (sourceToContinuousCLM α q.val)
    (circleMeanZeroSource_integral_zero α q)
  map_add' q r := zeroMeanCirclePrimitive_add (sourceToContinuousCLM α q.val)
    (sourceToContinuousCLM α r.val) _ _ _
  map_smul' c q := zeroMeanCirclePrimitive_smul (sourceToContinuousCLM α q.val) c _ _

theorem norm_zeroMeanCirclePrimitiveLinear_le (α : ℝ≥0) (q : CircleMeanZeroSource α) :
    ‖zeroMeanCirclePrimitiveLinear α q‖≤(4*Real.pi)*‖q‖ := by
  have hq : ‖sourceToContinuousCLM α q.val‖≤‖q.val‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg q.val)).mpr
    intro θ
    simpa only [Real.norm_eq_abs,sourceToContinuousCLM_apply] using! abs_values_le_norm q.val θ
  exact (norm_zeroMeanCirclePrimitive_le _ _).trans
    (mul_le_mul_of_nonneg_left hq (by positivity))

def zeroMeanCirclePrimitiveCLM (α : ℝ≥0) :
    CircleMeanZeroSource α →L[ℝ] C(AddCircle (2*Real.pi),ℝ) :=
  (zeroMeanCirclePrimitiveLinear α).mkContinuous (4*Real.pi)
    (norm_zeroMeanCirclePrimitiveLinear_le α)

theorem zeroMeanCirclePrimitiveCLM_hasDerivAt (α : ℝ≥0) (q : CircleMeanZeroSource α) (x : ℝ) :
    HasDerivAt (fun t : ℝ => zeroMeanCirclePrimitiveCLM α q (t : AddCircle (2*Real.pi)))
      (values q.val (x : AddCircle (2*Real.pi))) x :=
  hasDerivAt_zeroMeanCirclePrimitive _ _ x

theorem zeroMeanCirclePrimitiveCLM_mean (α : ℝ≥0) (q : CircleMeanZeroSource α) :
    (∫ θ, zeroMeanCirclePrimitiveCLM α q θ ∂AddCircle.haarAddCircle)=0 :=
  zeroMeanCirclePrimitive_mean _ _

end Steklov.Realization.Analytic.Holder
