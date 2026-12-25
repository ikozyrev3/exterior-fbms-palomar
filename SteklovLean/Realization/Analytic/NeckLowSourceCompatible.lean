module

public import SteklovLean.Realization.Analytic.NeckJointFirstParticular
public import SteklovLean.Realization.Analytic.NeckZeroCompatibleOperator

@[expose] public section

/-! Constant and first source modes in one genuine compatible particular solution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

theorem neckCompatibleJacobiSlice_add {S : ℝ} {hS0 : 0 ≤ S} {α : ℝ≥0}
    (U V : NeckC2HolderJet hS0 α) (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (U+V) t θ = neckCompatibleJacobiSlice U t θ + neckCompatibleJacobiSlice V t θ := by
  change (values U.val.2.2.2.1 (t,θ) + values V.val.2.2.2.1 (t,θ)) +
    (values U.val.2.2.2.2.2 (t,θ) + values V.val.2.2.2.2.2 (t,θ)) +
    (2 * neckPotential t.val) * (values U.val.1 (t,θ) + values V.val.1 (t,θ)) =
    (values U.val.2.2.2.1 (t,θ) + values U.val.2.2.2.2.2 (t,θ) + (2 * neckPotential t.val) * values U.val.1 (t,θ)) +
    (values V.val.2.2.2.1 (t,θ) + values V.val.2.2.2.2.2 (t,θ) + (2 * neckPotential t.val) * values V.val.1 (t,θ))
  ring

def lowSourceCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    (Source (AngularCylinder S) α × (ℝ × ℝ)) →L[ℝ] NeckC2HolderJet hS.le α :=
  (constantSourceCompatibleCLM hS hα1).comp
    (ContinuousLinearMap.fst ℝ (Source (AngularCylinder S) α) (ℝ × ℝ)) +
    jointFirstCompatibleCLM χ hS hα1

def neckLowSourceValue {S : ℝ} {α : ℝ≥0} (q : Source (AngularCylinder S) α)
    (p : AngularCylinder S) : ℝ :=
  angularMoment (2 * Real.pi) (fun φ => values q (p.1,φ)) false 0 +
    realCirclePair (2 * Real.pi) 1
      (2 * angularMoment (2 * Real.pi) (fun φ => values q (p.1,φ)) false 1)
      (2 * angularMoment (2 * Real.pi) (fun φ => values q (p.1,φ)) true 1) p.2

theorem lowSourceCompatibleCLM_coordinate_equation (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (x : Source (AngularCylinder S) α × (ℝ × ℝ))
    (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (lowSourceCompatibleCLM χ hS hα1 x) t θ -
      fullCoreSource χ t.val * realCirclePair (2 * Real.pi) 1
        (jointFirstSourceCoefficient χ hS x.1 false) (jointFirstSourceCoefficient χ hS x.1 true) θ =
      neckLowSourceValue x.1 (t,θ) := by
  have h0 := constantSourceCompatibleCLM_coordinate_equation hS hα1 x.1 t θ
  have h1 := jointFirstCompatibleCLM_coordinate_equation χ hS hα1 x t θ
  change neckCompatibleJacobiSlice
    (constantSourceCompatibleCLM hS hα1 x.1 + jointFirstCompatibleCLM χ hS hα1 x) t θ - _ = _
  rw [neckCompatibleJacobiSlice_add,h0]
  unfold neckLowSourceValue
  linarith only [h1]


theorem lowSourceCompatibleCLM_waist (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (x : Source (AngularCylinder S) α × (ℝ × ℝ))
    (θ : AddCircle (2 * Real.pi)) :
    values (lowSourceCompatibleCLM χ hS hα1 x).val.1 (⟨0,by linarith,hS.le⟩,θ) =
      realCirclePair (2 * Real.pi) 1 x.2.1 x.2.2 θ := by
  change values (constantSourceCompatibleCLM hS hα1 x.1).val.1 _ +
    values (jointFirstCompatibleCLM χ hS hα1 x).val.1 _ = _
  rw [(constantSourceCompatibleCLM_waist hS hα1 x.1 θ).1,jointFirstCompatibleCLM_waist,zero_add]

theorem norm_lowSourceCompatibleCLM_apply_le (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (x : Source (AngularCylinder S) α × (ℝ × ℝ)) :
    ‖lowSourceCompatibleCLM χ hS hα1 x‖ ≤
      (2 * (1 + 16 * (1 + S)^2) + 24 * firstModeOperatorBound χ S) * ‖x‖ := by
  have h0 := (norm_constantSourceCompatibleCLM_apply_le hS hα1 x.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity : 0 ≤ 2 * (1 + 16 * (1 + S)^2)))
  have h1 := norm_jointFirstCompatibleCLM_apply_le χ hS hα1 x
  apply (norm_add_le _ _).trans
  change ‖constantSourceCompatibleCLM hS hα1 x.1‖ + ‖jointFirstCompatibleCLM χ hS hα1 x‖ ≤ _
  linarith only [h0,h1]


end Steklov.Realization.Analytic.Neck
