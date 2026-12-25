module

public import SteklovLean.Realization.Analytic.Holder.CircleC2ModeJet
public import SteklovLean.Realization.Analytic.Holder.CircleHigherC2Carrier
public import SteklovLean.Realization.Analytic.NeckFirstBoundaryCompatibleOperator
public import SteklovLean.Realization.Analytic.NeckNonconstantBoundaryData

@[expose] public section

/-! # The genuine bounded higher projection on complete circle C²,alpha data -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_a907eaf3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleC2MeanCLM (α : ℝ≥0) : CircleC2Jet α →L[ℝ] ℝ :=
  (continuousAngularMomentCLM false 0).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (circleC2JetSubmodule α).subtypeL)

theorem circleC2MeanCLM_apply (α : ℝ≥0) (f : CircleC2Jet α) :
    circleC2MeanCLM α f = circleMean (2 * Real.pi) f.val.1 := by
  change angularMoment (2 * Real.pi) f.val.1 false 0 = _
  simp only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,fourier_zero,Complex.one_re,one_mul,circleMean]

theorem norm_circleC2MeanCLM_apply_le (α : ℝ≥0) (f : CircleC2Jet α) :
    ‖circleC2MeanCLM α f‖ ≤ ‖f‖ :=
  (norm_continuous_angularMoment_le f.val.1 false 0).trans (norm_fst_le f.val)

def circleC2LowCLM {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : CircleC2Jet α →L[ℝ] CircleC2Jet α :=
  ((circleC2MeanCLM α).smulRight (circleC2ModeJet hα1 0 false) +
    (circleC2FirstAmplitudeCLM α false).smulRight (circleC2ModeJet hα1 1 false)) +
    (circleC2FirstAmplitudeCLM α true).smulRight (circleC2ModeJet hα1 1 true)

theorem circleC2LowCLM_value {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α)
    (θ : AddCircle (2 * Real.pi)) :
    (circleC2LowCLM hα1 f).val.1 θ = circleMean (2 * Real.pi) f.val.1 +
      realCirclePair (2 * Real.pi) 1 (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1) θ := by
  change (circleC2MeanCLM α f*realAngularMode (2 * Real.pi) false ((0 : ℕ) : ℤ) θ +
    circleC2FirstAmplitudeCLM α false f*realAngularMode (2 * Real.pi) false ((1 : ℕ) : ℤ) θ) +
    circleC2FirstAmplitudeCLM α true f*realAngularMode (2 * Real.pi) true ((1 : ℕ) : ℤ) θ = _
  rw [circleC2MeanCLM_apply,circleC2FirstAmplitudeCLM_apply,circleC2FirstAmplitudeCLM_apply]
  simp only [Nat.cast_zero,Nat.cast_one,realAngularMode,Bool.false_eq_true,ite_false,ite_true,
    circleCosine,fourier_zero,Complex.one_re,mul_one,realCirclePair]
  ring

theorem norm_circleC2ModeJet_zero_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    ‖circleC2ModeJet hα1 0 false‖ ≤ 1 := by
  rw [norm_circleC2Jet_eq]
  change max ‖circleC2ModeValue 0 false‖ (max ‖circleC2ModeFirst 0 false‖ ‖circleC2ModeSecond hα1 0 false‖) ≤ 1
  simp only [circleC2ModeFirst,circleModeDerivativeFactor,Bool.false_eq_true,ite_false,Nat.cast_zero,neg_zero,
    zero_smul,norm_zero,circleC2ModeSecond,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  exact max_le (norm_circleC2ModeValue_le 0 false) (by norm_num)

theorem norm_circleC2LowCLM_apply_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    ‖circleC2LowCLM hα1 f‖ ≤ 9*‖f‖ := by
  have hm : ‖circleC2MeanCLM α f • circleC2ModeJet hα1 0 false‖ ≤ ‖f‖ := by
    rw [norm_smul]
    exact (mul_le_mul (norm_circleC2MeanCLM_apply_le α f) (norm_circleC2ModeJet_zero_le hα1)
      (norm_nonneg _) (norm_nonneg f)).trans_eq (mul_one _)
  have h1 (sine : Bool) : ‖circleC2FirstAmplitudeCLM α sine f • circleC2ModeJet hα1 1 sine‖ ≤ 4*‖f‖ := by
    have hmode : ‖circleC2ModeJet hα1 1 sine‖ ≤ 2 := by
      simpa only [Nat.cast_one,one_pow,Real.one_rpow,mul_one] using norm_circleC2ModeJet_le hα1 (n := 1) (by norm_num) sine
    rw [norm_smul]
    exact (mul_le_mul (norm_circleC2FirstAmplitudeCLM_apply_le α sine f) hmode (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hm (h1 false))) (h1 true))).trans_eq (by ring)

def circleC2HighCLM {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : CircleC2Jet α →L[ℝ] CircleC2Jet α :=
  ContinuousLinearMap.id ℝ _ - circleC2LowCLM hα1

theorem circleC2HighCLM_value {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α)
    (θ : AddCircle (2 * Real.pi)) :
    (circleC2HighCLM hα1 f).val.1 θ = circleHighPart (2 * Real.pi) f.val.1 θ := by
  change f.val.1 θ-(circleC2LowCLM hα1 f).val.1 θ = _
  rw [circleC2LowCLM_value]
  linarith only [circleC2_first_pair_add_high f θ]

theorem norm_circleC2HighCLM_apply_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    ‖circleC2HighCLM hα1 f‖ ≤ 10*‖f‖ := by
  calc
    _ ≤ ‖f‖+‖circleC2LowCLM hα1 f‖ := norm_sub_le f (circleC2LowCLM hα1 f)
    _ ≤ ‖f‖+9*‖f‖ := add_le_add (le_refl ‖f‖) (norm_circleC2LowCLM_apply_le hα1 f)
    _ = 10*‖f‖ := by ring

theorem circleC2HighCLM_mem_higher {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    circleC2HighCLM hα1 f ∈ circleHigherC2Submodule α := by
  intro sine n
  have he : ((circleC2HighCLM hα1 f).val.1 : AddCircle (2 * Real.pi) → ℝ) =
      circleHighPart (2 * Real.pi) f.val.1 := funext (circleC2HighCLM_value hα1 f)
  change angularMoment (2 * Real.pi) (fun θ => (circleC2HighCLM hα1 f).val.1 θ) sine (n.val : ℤ) = 0
  rw [he,angularMoment_fourierCoeff (2 * Real.pi) (continuous_circleHighPart (2 * Real.pi) f.val.1.continuous),
    fourierCoeff_circleHighPart (2 * Real.pi) f.val.1.continuous]
  have hn : (n.val : ℤ) = 0 ∨ (n.val : ℤ) = 1 ∨ (n.val : ℤ) = -1 := by omega
  simp only [hn,ite_true]
  cases sine <;> simp

def circleC2HighProjectionCLM {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : CircleC2Jet α →L[ℝ] CircleHigherC2Jet α :=
  (circleC2HighCLM hα1).codRestrict (circleHigherC2Submodule α) (circleC2HighCLM_mem_higher hα1)


end Steklov.Realization.Analytic.Neck
