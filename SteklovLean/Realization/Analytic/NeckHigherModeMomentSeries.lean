module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.CircleC2ModeJet
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift
public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckHigherJetSpectrum

@[expose] public section

/-! # Actual higher harmonic series have vanishing low angular moments -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_5d019afc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angularMoment_higher_mode_low (a : ℝ) (sine read : Bool) {m : ℕ} (hm : 2 ≤ m) (n : Fin 2) :
    angularMoment (2 * Real.pi) (fun θ => a*realAngularMode (2 * Real.pi) sine (m : ℤ) θ) read (n.val : ℤ) = 0 := by
  have he : (fun θ => a*realAngularMode (2 * Real.pi) sine (m : ℤ) θ) =
      realCirclePair (2 * Real.pi) m (if sine then 0 else a) (if sine then a else 0) := by
    funext θ
    cases sine <;> simp only [realAngularMode,realCirclePair,Bool.false_eq_true,ite_false,ite_true,zero_mul,zero_add,add_zero]
  rw [he]
  exact realCirclePair_low_moment_zero m hm _ _ n read

def continuousHigherModeTerm (a : ℕ → ℝ) (sine : Bool) (k : ℕ) : C(AddCircle (2 * Real.pi),ℝ) :=
  a k • circleC2ModeValue (k+2) sine

def continuousHigherModeSum (a : ℕ → ℝ) (sine : Bool) : C(AddCircle (2 * Real.pi),ℝ) :=
  ∑' k, continuousHigherModeTerm a sine k

theorem hasSum_continuousHigherModeTerm {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (sine : Bool) :
    HasSum (continuousHigherModeTerm a sine) (continuousHigherModeSum a sine) := by
  apply Summable.hasSum
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ha
  intro k
  change ‖a k • circleC2ModeValue (k+2) sine‖ ≤ |a k|
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_circleC2ModeValue_le (k+2) sine) (abs_nonneg _)).trans_eq (mul_one _)

theorem continuousHigherModeSum_value {a : ℕ → ℝ} (ha : Summable (fun k => |a k|))
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    continuousHigherModeSum a sine θ = ∑' k, a k*realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) θ := by
  have hs := (ContinuousMap.evalCLM ℝ θ).hasSum (hasSum_continuousHigherModeTerm ha sine)
  exact hs.tsum_eq.symm

theorem continuousHigherModeSum_low_moment {a : ℕ → ℝ} (ha : Summable (fun k => |a k|))
    (sine read : Bool) (n : Fin 2) :
    angularMoment (2 * Real.pi) (continuousHigherModeSum a sine) read (n.val : ℤ) = 0 := by
  have hs := (continuousAngularMomentCLM read (n.val : ℤ)).hasSum (hasSum_continuousHigherModeTerm ha sine)
  have hz (k : ℕ) : continuousAngularMomentCLM read (n.val : ℤ) (continuousHigherModeTerm a sine k) = 0 :=
    angularMoment_higher_mode_low (a k) sine read (by omega) n
  have hs0 : HasSum (fun _ : ℕ => (0 : ℝ))
      (angularMoment (2 * Real.pi) (continuousHigherModeSum a sine) read (n.val : ℤ)) := by
    simpa only [hz] using! hs
  exact hs0.unique hasSum_zero

end Steklov.Realization.Analytic.Neck
