module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet
public import SteklovLean.Realization.Analytic.Holder.FiniteCircleHolder

@[expose] public section

/-! # Genuine single-harmonic C²,α boundary jets with explicit frequency norm -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Steklov.Realization.Analytic.Neck
local instance localInstance_4d05d4bf_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleC2ModeValue (n : ℕ) (sine : Bool) : C(AddCircle (2 * Real.pi),ℝ) :=
  ⟨realAngularMode (2 * Real.pi) sine (n : ℤ),continuous_realAngularMode sine _⟩

def circleModeDerivativeFactor (n : ℕ) (sine : Bool) : ℝ := if sine then (n : ℝ) else -(n : ℝ)

def circleC2ModeFirst (n : ℕ) (sine : Bool) : C(AddCircle (2 * Real.pi),ℝ) :=
  circleModeDerivativeFactor n sine • circleC2ModeValue n (!sine)

def circleC2ModeSecond {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (n : ℕ) (sine : Bool) :
    Source (AddCircle (2 * Real.pi)) α :=
  (-(n : ℝ)^2) • realAngularModeSource sine n α hα1

theorem circleC2ModeValue_hasDerivAt (n : ℕ) (sine : Bool) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => circleC2ModeValue n sine (x : AddCircle (2 * Real.pi)))
      (circleC2ModeFirst n sine (θ : AddCircle (2 * Real.pi))) θ :=
  hasDerivAt_realAngularMode sine n θ

theorem circleC2ModeFirst_hasDerivAt {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (n : ℕ) (sine : Bool) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => circleC2ModeFirst n sine (x : AddCircle (2 * Real.pi)))
      (values (circleC2ModeSecond hα1 n sine) (θ : AddCircle (2 * Real.pi))) θ := by
  convert! (hasDerivAt_realAngularMode (!sine) n θ).const_mul (circleModeDerivativeFactor n sine) using 1
  change (-(n : ℝ)^2)*realAngularMode (2 * Real.pi) sine (n : ℤ) (θ : AddCircle (2 * Real.pi)) = _
  cases sine <;> simp only [circleModeDerivativeFactor,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
  <;> ring

def circleC2ModeJet {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (n : ℕ) (sine : Bool) : CircleC2Jet α :=
  circleC2JetOfFunctions (circleC2ModeValue n sine) (circleC2ModeFirst n sine) (circleC2ModeSecond hα1 n sine)
    (circleC2ModeValue_hasDerivAt n sine) (circleC2ModeFirst_hasDerivAt hα1 n sine)

theorem norm_circleC2ModeValue_le (n : ℕ) (sine : Bool) : ‖circleC2ModeValue n sine‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro θ
  cases sine
  · exact abs_circleCosine_le_one _ _ θ
  · exact abs_circleSine_le_one _ _ θ

theorem norm_circleC2ModeJet_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {n : ℕ} (hn : 1 ≤ n) (sine : Bool) :
    ‖circleC2ModeJet hα1 n sine‖ ≤ 2*(n : ℝ)^2*(n : ℝ)^(α : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ)^(α : ℝ) := Real.one_le_rpow hnR α.property
  have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  have hbase : (n : ℝ)^2 ≤ (n : ℝ)^2*(n : ℝ)^(α : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (sq_nonneg (n : ℝ))
  have hb : (n : ℝ)^2*(n : ℝ)^(α : ℝ) ≤ 2*(n : ℝ)^2*(n : ℝ)^(α : ℝ) := by
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (Real.rpow_nonneg (show 0 ≤ (n : ℝ) by positivity) (α : ℝ))]
  rw [norm_circleC2Jet_eq]
  change max ‖circleC2ModeValue n sine‖ (max ‖circleC2ModeFirst n sine‖ ‖circleC2ModeSecond hα1 n sine‖) ≤ _
  apply max_le
  · exact (norm_circleC2ModeValue_le n sine).trans ((hnR.trans hsq).trans (hbase.trans hb))
  apply max_le
  · unfold circleC2ModeFirst
    rw [norm_smul,Real.norm_eq_abs]
    have he : |circleModeDerivativeFactor n sine| = (n : ℝ) := by
      cases sine <;> simp [circleModeDerivativeFactor,abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)]
    rw [he]
    exact ((mul_le_mul_of_nonneg_left (norm_circleC2ModeValue_le n (!sine)) (by positivity)).trans_eq (mul_one _)).trans
      (hsq.trans (hbase.trans hb))
  · unfold circleC2ModeSecond
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg (n : ℝ))]
    exact (mul_le_mul_of_nonneg_left (norm_realAngularModeSource_le sine hn α hα1) (sq_nonneg (n : ℝ))).trans_eq (by ring)

end Steklov.Realization.Analytic.Holder
