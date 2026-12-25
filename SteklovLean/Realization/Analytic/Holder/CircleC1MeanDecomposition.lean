module

public import SteklovLean.Realization.Analytic.Holder.CircleMeanZeroCarriers

@[expose] public section

/-! Exact mean/mean-zero splitting of genuine C1,alpha boundary data. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_11ee1ad6_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def circleConstantHolderSource (α : ℝ≥0) (b : ℝ) : Source (AddCircle (2*Real.pi)) α :=
  ⟨(BoundedContinuousFunction.const _ b,0),by intro p; change (0 : ℝ)*_=b-b; ring⟩


theorem norm_circleConstantHolderSource_le (α : ℝ≥0) (b : ℝ) :
    ‖circleConstantHolderSource α b‖≤|b| := by
  change max ‖BoundedContinuousFunction.const (AddCircle (2*Real.pi)) b‖ ‖(0 : OffDiagonal (AddCircle (2*Real.pi)) →ᵇ ℝ)‖ ≤ _
  rw [norm_zero,BoundedContinuousFunction.norm_const_eq,Real.norm_eq_abs]
  exact max_le le_rfl (abs_nonneg b)

def circleConstantC1Jet (α : ℝ≥0) (b : ℝ) : CircleC1Jet α := by
  refine ⟨(circleConstantHolderSource α b,0),?_⟩
  apply (mem_circleC1JetSubmodule_iff_derivative _).mpr
  intro t
  exact hasDerivAt_const t b

theorem norm_circleConstantC1Jet_le (α : ℝ≥0) (b : ℝ) : ‖circleConstantC1Jet α b‖≤|b| := by
  change max ‖circleConstantHolderSource α b‖ ‖(0 : Source (AddCircle (2*Real.pi)) α)‖ ≤ _
  rw [norm_zero]
  exact max_le (norm_circleConstantHolderSource_le α b) (abs_nonneg b)

theorem circleC1MeanCLM_constant (α : ℝ≥0) (b : ℝ) : circleC1MeanCLM α (circleConstantC1Jet α b)=b := by
  rw [circleC1MeanCLM_apply]
  change (∫ θ : AddCircle (2*Real.pi), b ∂AddCircle.haarAddCircle)=b
  simp


end Steklov.Realization.Analytic.Holder
