module

public import SteklovLean.Realization.Analytic.NeckC2NormalTrace
public import SteklovLean.Realization.Analytic.NeckFirstParticularCompatible

@[expose] public section

/-! The two actual first angular source amplitudes with prescribed real gauge pair. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_7b8b5415_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def jointFirstInputCLM (S : ℝ) (α : ℝ≥0) (sine : Bool) :
    (Source (AngularCylinder S) α × (ℝ × ℝ)) →L[ℝ] (Source (Icc (-S) S) α × ℝ) :=
  (((2 : ℝ) • neckAngularMomentSourceCLM S α sine 1).comp
    (ContinuousLinearMap.fst ℝ (Source (AngularCylinder S) α) (ℝ × ℝ))).prod
    ((if sine then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Source (AngularCylinder S) α) (ℝ × ℝ)))

@[simp] theorem jointFirstInputCLM_apply (S : ℝ) (α : ℝ≥0) (sine : Bool)
    (x : Source (AngularCylinder S) α × (ℝ × ℝ)) :
    jointFirstInputCLM S α sine x =
      ((2 : ℝ) • neckAngularMomentSourceCLM S α sine 1 x.1, if sine then x.2.2 else x.2.1) := by
  cases sine <;> rfl

theorem norm_jointFirstInputCLM_apply_le (S : ℝ) (α : ℝ≥0) (sine : Bool)
    (x : Source (AngularCylinder S) α × (ℝ × ℝ)) : ‖jointFirstInputCLM S α sine x‖ ≤ 2 * ‖x‖ := by
  have hm : ‖neckAngularMomentSourceCLM S α sine 1 x.1‖ ≤ ‖x.1‖ :=
    norm_angularAverageSource_le AddCircle.haarAddCircle (realAngularMode (2 * Real.pi) sine 1)
      (continuous_realAngularMode sine 1) (abs_realAngularMode_le_one sine 1) x.1
  have hg : ‖if sine then x.2.2 else x.2.1‖ ≤ ‖x‖ := by
    cases sine
    · exact (norm_fst_le x.2).trans (norm_snd_le x)
    · exact (norm_snd_le x.2).trans (norm_snd_le x)
  rw [jointFirstInputCLM_apply,Prod.norm_def]
  apply max_le
  · rw [norm_smul,Real.norm_eq_abs]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hm.trans (norm_fst_le x)) (by norm_num)
  · exact hg.trans (by linarith [norm_nonneg x])

def jointFirstCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    (Source (AngularCylinder S) α × (ℝ × ℝ)) →L[ℝ] NeckC2HolderJet hS.le α :=
  (firstParticularCompatibleCLM χ hS hα1 false).comp (jointFirstInputCLM S α false) +
    (firstParticularCompatibleCLM χ hS hα1 true).comp (jointFirstInputCLM S α true)

def jointFirstSourceCoefficient (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q : Source (AngularCylinder S) α) (sine : Bool) : ℝ :=
  finiteFirstCoefficient χ hS.le (values ((2 : ℝ) • neckAngularMomentSourceCLM S α sine 1 q))

theorem jointFirstCompatibleCLM_coordinate_equation (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (x : Source (AngularCylinder S) α × (ℝ × ℝ))
    (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (jointFirstCompatibleCLM χ hS hα1 x) t θ -
      fullCoreSource χ t.val * realCirclePair (2 * Real.pi) 1
        (jointFirstSourceCoefficient χ hS x.1 false) (jointFirstSourceCoefficient χ hS x.1 true) θ =
      realCirclePair (2 * Real.pi) 1
        (2 * angularMoment (2 * Real.pi) (fun φ => values x.1 (t,φ)) false 1)
        (2 * angularMoment (2 * Real.pi) (fun φ => values x.1 (t,φ)) true 1) θ := by
  have hc := firstParticularCompatibleCLM_coordinate_equation χ hS hα1 false (jointFirstInputCLM S α false x) t θ
  have hs := firstParticularCompatibleCLM_coordinate_equation χ hS hα1 true (jointFirstInputCLM S α true x) t θ
  change neckCompatibleJacobiSlice
    (firstParticularCompatibleCLM χ hS hα1 false (jointFirstInputCLM S α false x) +
      firstParticularCompatibleCLM χ hS hα1 true (jointFirstInputCLM S α true x)) t θ - _ = _
  have ha (U V : NeckC2HolderJet hS.le α) : neckCompatibleJacobiSlice (U+V) t θ =
      neckCompatibleJacobiSlice U t θ + neckCompatibleJacobiSlice V t θ := by
    change (values U.val.2.2.2.1 (t,θ) + values V.val.2.2.2.1 (t,θ)) +
      (values U.val.2.2.2.2.2 (t,θ) + values V.val.2.2.2.2.2 (t,θ)) +
      (2 * neckPotential t.val) * (values U.val.1 (t,θ) + values V.val.1 (t,θ)) =
      (values U.val.2.2.2.1 (t,θ) + values U.val.2.2.2.2.2 (t,θ) + (2 * neckPotential t.val) * values U.val.1 (t,θ)) +
      (values V.val.2.2.2.1 (t,θ) + values V.val.2.2.2.2.2 (t,θ) + (2 * neckPotential t.val) * values V.val.1 (t,θ))
    ring
  rw [ha]
  simp only [jointFirstInputCLM_apply,Bool.false_eq_true,ite_false,ite_true] at hc hs
  change _ - jointFirstSourceCoefficient χ hS x.1 false * _ * _ =
    (2 * angularMoment (2 * Real.pi) (fun φ => values x.1 (t,φ)) false 1) * _ at hc
  change _ - jointFirstSourceCoefficient χ hS x.1 true * _ * _ =
    (2 * angularMoment (2 * Real.pi) (fun φ => values x.1 (t,φ)) true 1) * _ at hs
  simp only [jointFirstInputCLM_apply,realCirclePair,realAngularMode,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one] at hc hs ⊢
  linarith only [hc,hs]

theorem norm_jointFirstCompatibleCLM_apply_le (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (x : Source (AngularCylinder S) α × (ℝ × ℝ)) :
    ‖jointFirstCompatibleCLM χ hS hα1 x‖ ≤ 24 * firstModeOperatorBound χ S * ‖x‖ := by
  have h (sine : Bool) := (norm_firstParticularCompatibleCLM_apply_le χ hS hα1 sine
    (jointFirstInputCLM S α sine x)).trans
    (mul_le_mul_of_nonneg_left (norm_jointFirstInputCLM_apply_le S α sine x)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (firstModeOperatorBound_nonneg χ hS.le)))
  apply (norm_add_le _ _).trans
  change ‖firstParticularCompatibleCLM χ hS hα1 false (jointFirstInputCLM S α false x)‖ +
    ‖firstParticularCompatibleCLM χ hS hα1 true (jointFirstInputCLM S α true x)‖ ≤ _
  nlinarith only [h false,h true]

theorem jointFirstCompatibleCLM_waist (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (x : Source (AngularCylinder S) α × (ℝ × ℝ))
    (θ : AddCircle (2 * Real.pi)) :
    values (jointFirstCompatibleCLM χ hS hα1 x).val.1 (⟨0,by linarith,hS.le⟩,θ) =
      realCirclePair (2 * Real.pi) 1 x.2.1 x.2.2 θ := by
  change values (firstParticularCompatibleCLM χ hS hα1 false (jointFirstInputCLM S α false x)).val.1 _ +
    values (firstParticularCompatibleCLM χ hS hα1 true (jointFirstInputCLM S α true x)).val.1 _ = _
  rw [firstParticularCompatibleCLM_waist,firstParticularCompatibleCLM_waist]
  rfl

theorem jointFirstSourceCoefficient_pair_bound (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (x : Source (AngularCylinder S) α × (ℝ × ℝ)) :
    |jointFirstSourceCoefficient χ hS x.1 false| + |jointFirstSourceCoefficient χ hS x.1 true| ≤
      16 * Real.pi * ‖x‖ := by
  have h (sine : Bool) : |jointFirstSourceCoefficient χ hS x.1 sine| ≤ 4 * Real.pi * (2 * ‖x‖) := by
    have hc := firstParticularCompatibleCLM_source_coefficient_bound χ hS (jointFirstInputCLM S α sine x)
    change |jointFirstSourceCoefficient χ hS x.1 sine| ≤ 4 * Real.pi * ‖jointFirstInputCLM S α sine x‖ at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (norm_jointFirstInputCLM_apply_le S α sine x) (by positivity))
  linarith only [h false,h true]

end Steklov.Realization.Analytic.Neck
