module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet
public import SteklovLean.Realization.Analytic.Holder.CircleDerivativeHolderLift

@[expose] public section

/-! # The actual first angular derivative as a bounded Hölder projection -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_feaaea94_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def firstHolderProjectionConstant (α : ℝ≥0) : ℝ := 1 + Real.pi ^ (1-(α : ℝ))

theorem firstHolderProjectionConstant_nonneg (α : ℝ≥0) :
    0 ≤ firstHolderProjectionConstant α := by unfold firstHolderProjectionConstant; positivity

def circleC2FirstHolderSource {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    Source (AddCircle (2 * Real.pi)) α :=
  circleDerivativeHolderSource hα f.val.2.1 (sourceToContinuousCLM α f.val.2.2)
    (circleC2Jet_second_hasDerivAt f)

@[simp] theorem circleC2FirstHolderSource_values {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    values (circleC2FirstHolderSource hα f) θ = f.val.2.1 θ := rfl

theorem norm_circleC2FirstHolderSource_le {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) :
    ‖circleC2FirstHolderSource hα f‖ ≤ firstHolderProjectionConstant α * ‖f‖ := by
  have hfirst : ‖f.val.2.1‖ ≤ ‖f‖ := (norm_fst_le f.val.2).trans (norm_snd_le f.val)
  have hsecond : ‖sourceToContinuousCLM α f.val.2.2‖ ≤ ‖f‖ := by
    apply le_trans _ (circleC2Jet_second_norm_le f)
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro θ
    exact abs_values_le_norm _ θ
  apply (norm_circleDerivativeHolderSource_le hα _ _ _).trans
  apply max_le
  · exact hfirst.trans (by unfold firstHolderProjectionConstant; nlinarith [norm_nonneg f, Real.rpow_pos_of_pos Real.pi_pos (1-(α : ℝ))])
  · have hb := mul_le_mul_of_nonneg_left hsecond (show 0 ≤ Real.pi ^ (1-(α : ℝ)) by positivity)
    exact hb.trans (by unfold firstHolderProjectionConstant; nlinarith [norm_nonneg f])

def circleC2FirstHolderLinear {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    CircleC2Jet α →ₗ[ℝ] Source (AddCircle (2 * Real.pi)) α where
  toFun := circleC2FirstHolderSource hα
  map_add' := by intro f g; apply source_ext; intro θ; rfl
  map_smul' := by intro c f; apply source_ext; intro θ; rfl

def circleC2FirstHolderCLM {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    CircleC2Jet α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  (circleC2FirstHolderLinear hα).mkContinuous (firstHolderProjectionConstant α)
    (norm_circleC2FirstHolderSource_le hα)

@[simp] theorem circleC2FirstHolderCLM_values {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    values (circleC2FirstHolderCLM hα f) θ = f.val.2.1 θ := rfl


end Steklov.Realization.Analytic.Holder
