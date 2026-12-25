module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonOperator
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonClosedMixed

@[expose] public section

/-! # Uniform genuine mixed sup control and the actual bounded boundary trace -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_c0fd9be5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_halfCylinderPoissonJetMixed_le {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (f : CircleC2Jet α) (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoissonJetMixed hα f p| ≤ conjugateHolderSupConstant α * ‖f‖ := by
  change |-circleConjugatePoissonClosed hα f.val.2.2
    (⟨Real.exp (-p.1.val), Real.exp_pos _⟩, p.2)| ≤ _
  rw [abs_neg]
  exact (abs_circleConjugatePoissonClosed_le hα f.val.2.2 _).trans
    (mul_le_mul_of_nonneg_left (circleC2Jet_second_norm_le f) (conjugateHolderSupConstant_nonneg hα))

def circleC2SecondProjectionLinear (α : ℝ≥0) : CircleC2Jet α →ₗ[ℝ] Source (AddCircle (2 * Real.pi)) α where
  toFun f := f.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def circleC2SecondProjectionCLM (α : ℝ≥0) : CircleC2Jet α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  (circleC2SecondProjectionLinear α).mkContinuous 1
    (fun f => by simpa only [one_mul] using! circleC2Jet_second_norm_le f)

@[simp] theorem circleC2SecondProjectionCLM_apply (α : ℝ≥0) (f : CircleC2Jet α) :
    circleC2SecondProjectionCLM α f = f.val.2.2 := rfl


end Steklov.Realization.Analytic.Holder
