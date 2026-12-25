module

public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.CircleIntegral

@[expose] public section

/-! Actual bounded evaluation, angular slices and finite radial integrals
of complete Holder Sources on the noncompact closed end. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set
local instance localInstance_1b7b7eab_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledSourceEvalCLM (a : ℝ) (α : ℝ≥0) (p : FilledCylinder a) : FilledCylinderSource a α →L[ℝ] ℝ :=
  ({ toFun := fun q => values q p
     map_add' := by intro q r; rfl
     map_smul' := by intro c q; rfl } : FilledCylinderSource a α →ₗ[ℝ] ℝ).mkContinuous 1
    (fun q => by simpa only [one_mul,Real.norm_eq_abs,LinearMap.coe_mk,AddHom.coe_mk] using! abs_values_le_norm q p)

def filledSourceAngularSliceCLM {a : ℝ} (α : ℝ≥0) (t : Ici a) :
    FilledCylinderSource a α →L[ℝ] C(AddCircle (2*Real.pi),ℝ) :=
  ({ toFun := fun q => ⟨fun θ => values q (t,θ),(values q).continuous.comp (continuous_const.prodMk continuous_id)⟩
     map_add' := by intro q r; ext θ; rfl
     map_smul' := by intro c q; ext θ; rfl } : FilledCylinderSource a α →ₗ[ℝ] C(AddCircle (2*Real.pi),ℝ)).mkContinuous 1
    (fun q => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg q)).mpr (fun θ => abs_values_le_norm q (t,θ)))

theorem continuous_filledSourceRadialExtension {a : ℝ} {α : ℝ≥0}
    (q : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    Continuous (fun s => values q (halfLineRetraction a s,θ)) :=
  (values q).continuous.comp ((halfLineRetraction a).continuous.prodMk continuous_const)

def filledSourceRadialIntegralLinear (a : ℝ) (α : ℝ≥0) (θ : AddCircle (2*Real.pi)) (x y : ℝ) :
    FilledCylinderSource a α →ₗ[ℝ] ℝ where
  toFun q := ∫ s in x..y, values q (halfLineRetraction a s,θ)
  map_add' q r := by
    exact intervalIntegral.integral_add ((continuous_filledSourceRadialExtension q θ).intervalIntegrable x y)
      ((continuous_filledSourceRadialExtension r θ).intervalIntegrable x y)
  map_smul' c q := by
    change (∫ s in x..y, c*values q (halfLineRetraction a s,θ))=c*_
    exact intervalIntegral.integral_const_mul _ _

theorem norm_filledSourceRadialIntegralLinear_le (a : ℝ) (α : ℝ≥0) (θ : AddCircle (2*Real.pi)) (x y : ℝ)
    (q : FilledCylinderSource a α) : ‖filledSourceRadialIntegralLinear a α θ x y q‖≤|y-x| *‖q‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => values q (halfLineRetraction a s,θ))
    (fun s (_ : s∈uIoc x y) => by simpa only [Real.norm_eq_abs] using! abs_values_le_norm q (halfLineRetraction a s,θ))
  simpa only [filledSourceRadialIntegralLinear,LinearMap.coe_mk,AddHom.coe_mk,Real.norm_eq_abs,mul_comm] using! h

def filledSourceRadialIntegralCLM (a : ℝ) (α : ℝ≥0) (θ : AddCircle (2*Real.pi)) (x y : ℝ) :
    FilledCylinderSource a α →L[ℝ] ℝ :=
  (filledSourceRadialIntegralLinear a α θ x y).mkContinuous |y-x|
    (norm_filledSourceRadialIntegralLinear_le a α θ x y)

abbrev FilledHolderPair (a : ℝ) (α : ℝ≥0) := FilledCylinderSource a α × FilledCylinderSource a α

def filledRadialDefectCLM (a : ℝ) (α : ℝ≥0) (θ : AddCircle (2*Real.pi)) (x y : Ici a) :
    FilledHolderPair a α →L[ℝ] ℝ :=
  ((filledSourceEvalCLM a α (y,θ)-filledSourceEvalCLM a α (x,θ)).comp (ContinuousLinearMap.fst ℝ _ _))-
    ((filledSourceRadialIntegralCLM a α θ x.val y.val).comp (ContinuousLinearMap.snd ℝ _ _))

def filledAngularDefectCLM (a : ℝ) (α : ℝ≥0) (t : Ici a) (x : ℝ) :
    FilledHolderPair a α →L[ℝ] ℝ :=
  ((filledSourceEvalCLM a α (t,(x : AddCircle (2*Real.pi)))-filledSourceEvalCLM a α (t,0)).comp
    (ContinuousLinearMap.fst ℝ _ _))-
    (((circleLiftIntegralCLM x).comp (filledSourceAngularSliceCLM α t)).comp (ContinuousLinearMap.snd ℝ _ _))
end Steklov.Realization.Analytic
