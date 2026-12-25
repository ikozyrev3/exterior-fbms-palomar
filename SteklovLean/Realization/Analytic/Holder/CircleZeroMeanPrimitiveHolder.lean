module

public import SteklovLean.Realization.Analytic.Holder.CircleZeroMeanPrimitiveCLM

@[expose] public section

/-! The actual zero-mean periodic primitive as a bounded Holder source map.
Its represented value and genuine derivative are retained for iteration. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_1f4a73d3_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def zeroMeanPrimitiveHolderConstant (α : ℝ≥0) : ℝ := 4*Real.pi+Real.pi^(1-(α : ℝ))

def zeroMeanCirclePrimitiveHolderSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (q : CircleMeanZeroSource α) : Source (AddCircle (2*Real.pi)) α :=
  circleDerivativeHolderSource hα1 (zeroMeanCirclePrimitiveCLM α q) (sourceToContinuousCLM α q.val)
    (zeroMeanCirclePrimitiveCLM_hasDerivAt α q)

theorem zeroMeanCirclePrimitiveHolderSource_mean {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (q : CircleMeanZeroSource α) :
    zeroMeanCirclePrimitiveHolderSource hα1 q∈circleMeanZeroSourceSubmodule α := by
  change angularMoment (2*Real.pi) (sourceToContinuousCLM α (zeroMeanCirclePrimitiveHolderSource hα1 q)) false 0=0
  have he : sourceToContinuousCLM α (zeroMeanCirclePrimitiveHolderSource hα1 q)=zeroMeanCirclePrimitiveCLM α q := by
    ext θ
    rfl
  rw [he]
  simpa only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,
    fourier_zero,Complex.one_re,one_mul] using zeroMeanCirclePrimitiveCLM_mean α q

def zeroMeanCirclePrimitiveHolderLinear {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    CircleMeanZeroSource α →ₗ[ℝ] CircleMeanZeroSource α where
  toFun q := ⟨zeroMeanCirclePrimitiveHolderSource hα1 q,zeroMeanCirclePrimitiveHolderSource_mean hα1 q⟩
  map_add' q r := by
    apply Subtype.ext
    apply source_ext
    intro θ
    exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F θ)
      ((zeroMeanCirclePrimitiveCLM α).map_add q r)
  map_smul' c q := by
    apply Subtype.ext
    apply source_ext
    intro θ
    exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F θ)
      ((zeroMeanCirclePrimitiveCLM α).map_smul c q)

theorem norm_zeroMeanCirclePrimitiveHolderLinear_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (q : CircleMeanZeroSource α) :
    ‖zeroMeanCirclePrimitiveHolderLinear hα1 q‖≤zeroMeanPrimitiveHolderConstant α*‖q‖ := by
  have hp : ‖zeroMeanCirclePrimitiveCLM α q‖≤(4*Real.pi)*‖q‖ :=
    norm_zeroMeanCirclePrimitiveLinear_le α q
  have hq : ‖sourceToContinuousCLM α q.val‖≤‖q‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg q)).mpr
    intro θ
    simpa only [Real.norm_eq_abs,sourceToContinuousCLM_apply] using! abs_values_le_norm q.val θ
  apply (norm_circleDerivativeHolderSource_le hα1 (zeroMeanCirclePrimitiveCLM α q)
    (sourceToContinuousCLM α q.val) (zeroMeanCirclePrimitiveCLM_hasDerivAt α q)).trans
  apply max_le
  · exact hp.trans (by unfold zeroMeanPrimitiveHolderConstant; nlinarith [norm_nonneg q,Real.rpow_pos_of_pos Real.pi_pos (1-(α : ℝ))])
  · exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans
      (by unfold zeroMeanPrimitiveHolderConstant; nlinarith [norm_nonneg q,Real.pi_pos])

def zeroMeanCirclePrimitiveHolderCLM {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    CircleMeanZeroSource α →L[ℝ] CircleMeanZeroSource α :=
  (zeroMeanCirclePrimitiveHolderLinear hα1).mkContinuous (zeroMeanPrimitiveHolderConstant α)
    (norm_zeroMeanCirclePrimitiveHolderLinear_le hα1)


theorem zeroMeanCirclePrimitiveHolderCLM_hasDerivAt {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (q : CircleMeanZeroSource α) (x : ℝ) :
    HasDerivAt (fun t : ℝ => values (zeroMeanCirclePrimitiveHolderCLM hα1 q).val (t : AddCircle (2*Real.pi)))
      (values q.val (x : AddCircle (2*Real.pi))) x := zeroMeanCirclePrimitiveCLM_hasDerivAt α q x

end Steklov.Realization.Analytic.Holder
