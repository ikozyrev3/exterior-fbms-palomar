module

public import SteklovLean.Realization.Analytic.NeckGaugedLowSource
public import SteklovLean.Realization.Analytic.NeckHigherClosedC2Equation

@[expose] public section

/-! Actual low/high assembly for arbitrary sources and the four low-mode waist gauges. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

abbrev NeckSourceGaugeData (S : ℝ) (α : ℝ≥0) := (AngularSource S α × (ℝ × ℝ)) × (ℝ × ℝ)

def gaugedFullSourceCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    NeckSourceGaugeData S α →L[ℝ] NeckC2HolderJet (show 0 ≤ S by linarith) α :=
  gaugedLowSourceCompatibleCLM χ (show 0 < S by linarith) hα1.le+
    (higherClosedC2CLM hS hα0 hα1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

theorem neckLowSourceValue_eq_angularLowSource {S : ℝ} {α : ℝ≥0}
    (q : AngularSource S α) (p : AngularCylinder S) :
    neckLowSourceValue q p = angularLowSource q p := by
  unfold neckLowSourceValue angularLowSource angularSourceCoefficient
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [constantSourceCLM_apply,cosineSourceCLM_apply,sineSourceCLM_apply]
  simp only [realCirclePair,angularMoment,realAngularMode,Bool.false_eq_true,ite_false,ite_true,
    Nat.cast_one,circleCosine,fourier_zero,Complex.one_re]
  simp only [mul_comm]
  ring

theorem gaugedFullSourceCompatibleCLM_coordinate_equation (χ : ForceProfileCutoff)
    {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : NeckSourceGaugeData S α) (t : Icc (-S) S) (θ : AddCircle (2*Real.pi)) :
    neckCompatibleJacobiSlice (gaugedFullSourceCompatibleCLM χ hS hα0 hα1 x) t θ-
      fullCoreSource χ t.val*realCirclePair (2*Real.pi) 1
        (jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1.1 false)
        (jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1.1 true) θ = values x.1.1 (t,θ) := by
  change neckCompatibleJacobiSlice
    (gaugedLowSourceCompatibleCLM χ (show 0 < S by linarith) hα1.le x+
      higherClosedC2CLM hS hα0 hα1 x.1.1) t θ-_ = _
  rw [neckCompatibleJacobiSlice_add]
  have hlow := gaugedLowSourceCompatibleCLM_coordinate_equation χ (show 0 < S by linarith) hα1.le x t θ
  rw [neckLowSourceValue_eq_angularLowSource] at hlow
  have hhigh := congrArg (fun f : AngularSource S α => values f (t,θ))
    (higherClosedC2CLM_jacobi hS hα0 hα1 x.1.1)
  have hhigh' : neckCompatibleJacobiSlice (higherClosedC2CLM hS hα0 hα1 x.1.1) t θ = angularHighSource x.1.1 (t,θ) := by
    simpa only [neckClosedC2JacobiCLM_values,angularHighSourceCLM_apply] using! hhigh
  rw [hhigh']
  unfold angularHighSource
  linarith only [hlow]

def gaugedFullSourceBound (χ : ForceProfileCutoff) (α : ℝ≥0) (S : ℝ) : ℝ :=
  2*(1+16*(1+S)^2)+24*firstModeOperatorBound χ S+32*(1+S)+higherClosedC2HolderConstant α

theorem norm_gaugedFullSourceCompatibleCLM_apply_le (χ : ForceProfileCutoff)
    {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : NeckSourceGaugeData S α) :
    ‖gaugedFullSourceCompatibleCLM χ hS hα0 hα1 x‖ ≤ gaugedFullSourceBound χ α S*‖x‖ := by
  have hl := norm_gaugedLowSourceCompatibleCLM_apply_le χ (show 0 < S by linarith) hα1.le x
  have hh := (norm_higherClosedC2HolderJet_le hS hα0 hα1 x.1.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le x.1).trans (norm_fst_le x)) (higherClosedC2HolderConstant_nonneg α))
  change ‖gaugedLowSourceCompatibleCLM χ (show 0 < S by linarith) hα1.le x+
    higherClosedC2CLM hS hα0 hα1 x.1.1‖ ≤ _
  apply (norm_add_le _ _).trans
  change ‖higherClosedC2CLM hS hα0 hα1 x.1.1‖ ≤ _ at hh
  unfold gaugedFullSourceBound
  nlinarith only [hl,hh]

theorem gaugedFullSourceCompatibleCLM_low_moment (χ : ForceProfileCutoff)
    {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : NeckSourceGaugeData S α) (t : Icc (-S) S) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ)
      (neckSourceAngularSliceCLM α t (gaugedFullSourceCompatibleCLM χ hS hα0 hα1 x).val.1) =
    continuousAngularMomentCLM sine (n.val : ℤ)
      (neckSourceAngularSliceCLM α t (gaugedLowSourceCompatibleCLM χ (show 0 < S by linarith) hα1.le x).val.1) := by
  change continuousAngularMomentCLM sine (n.val : ℤ)
    (neckSourceAngularSliceCLM α t ((gaugedLowSourceCompatibleCLM χ (show 0 < S by linarith) hα1.le x).val.1+
      (higherClosedC2CLM hS hα0 hα1 x.1.1).val.1)) = _
  rw [map_add,map_add]
  have hz : continuousAngularMomentCLM sine (n.val : ℤ)
      (neckSourceAngularSliceCLM α t (higherClosedC2CLM hS hα0 hα1 x.1.1).val.1) = 0 :=
    higherAngularHeight_low_moment (show 0 < S by linarith) x.1.1 t sine n.val n.isLt
  exact add_eq_left.mpr hz


def gaugedFullSourceUniformConstant (χ : ForceProfileCutoff) (α : ℝ≥0) : ℝ :=
  66+24*firstModeOperatorBound χ 0+higherClosedC2HolderConstant α

theorem gaugedFullSourceBound_le_quadratic (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 0 ≤ S) (α : ℝ≥0) :
    gaugedFullSourceBound χ α S ≤ gaugedFullSourceUniformConstant χ α*(1+S)^2 := by
  have hD := coreDerivativeBound_nonneg χ
  have hV := coreValueBound_nonneg χ
  have hC := higherClosedC2HolderConstant_nonneg α
  have hB := firstModeOperatorBound_nonneg χ (show (0 : ℝ) ≤ 0 by norm_num)
  have h1 : 1 ≤ (1+S)^2 := by nlinarith
  have h2 : 1+S ≤ (1+S)^2 := by nlinarith
  have hb : firstModeOperatorBound χ S ≤ firstModeOperatorBound χ 0*(1+S) := by
    unfold firstModeOperatorBound
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4*Real.pi) hD) hS]
  have hb' := hb.trans (mul_le_mul_of_nonneg_left h2 hB)
  unfold gaugedFullSourceBound gaugedFullSourceUniformConstant
  nlinarith [mul_nonneg hC (sub_nonneg.mpr h1)]

theorem norm_gaugedFullSourceCompatibleCLM_uniform_le (χ : ForceProfileCutoff)
    {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : NeckSourceGaugeData S α) :
    ‖gaugedFullSourceCompatibleCLM χ hS hα0 hα1 x‖ ≤
      (gaugedFullSourceUniformConstant χ α*(1+S)^2)*‖x‖ :=
  (norm_gaugedFullSourceCompatibleCLM_apply_le χ hS hα0 hα1 x).trans
    (mul_le_mul_of_nonneg_right (gaugedFullSourceBound_le_quadratic χ (show 0 ≤ S by linarith) α) (norm_nonneg x))


theorem gaugedFullSourceCompatibleCLM_source_coefficient_bound (χ : ForceProfileCutoff)
    {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (x : NeckSourceGaugeData S α) :
    |jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1.1 false|+
      |jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1.1 true| ≤ 16*Real.pi*‖x‖ :=
  (jointFirstSourceCoefficient_pair_bound χ (show 0 < S by linarith) x.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity))


end Steklov.Realization.Analytic.Neck
