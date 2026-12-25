module

public import SteklovLean.Realization.Analytic.Holder.CircleFirstHolderProjection

@[expose] public section

/-! # The original value as a bounded same-exponent Hölder projection -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_e17c3754_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleC2ValueHolderSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    Source (AddCircle (2 * Real.pi)) α :=
  circleDerivativeHolderSource hα1 f.val.1 f.val.2.1 (circleC2Jet_first_hasDerivAt f)

@[simp] theorem circleC2ValueHolderSource_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    values (circleC2ValueHolderSource hα1 f) θ = f.val.1 θ := rfl

theorem norm_circleC2ValueHolderSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    ‖circleC2ValueHolderSource hα1 f‖ ≤ firstHolderProjectionConstant α * ‖f‖ := by
  have hvalue : ‖f.val.1‖ ≤ ‖f‖ := norm_fst_le f.val
  have hfirst : ‖f.val.2.1‖ ≤ ‖f‖ := (norm_fst_le f.val.2).trans (norm_snd_le f.val)
  apply (norm_circleDerivativeHolderSource_le hα1 _ _ _).trans
  apply max_le
  · exact hvalue.trans (by unfold firstHolderProjectionConstant; nlinarith [norm_nonneg f, Real.rpow_pos_of_pos Real.pi_pos (1-(α : ℝ))])
  · have hb := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ Real.pi^(1-(α : ℝ)) by positivity)
    exact hb.trans (by unfold firstHolderProjectionConstant; nlinarith [norm_nonneg f])

def circleC2ValueHolderLinear {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    CircleC2Jet α →ₗ[ℝ] Source (AddCircle (2 * Real.pi)) α where
  toFun := circleC2ValueHolderSource hα1
  map_add' := by intro f g; apply source_ext; intro θ; rfl
  map_smul' := by intro c f; apply source_ext; intro θ; rfl

def circleC2ValueHolderCLM {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    CircleC2Jet α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  (circleC2ValueHolderLinear hα1).mkContinuous (firstHolderProjectionConstant α)
    (norm_circleC2ValueHolderSource_le hα1)


end Steklov.Realization.Analytic.Holder
