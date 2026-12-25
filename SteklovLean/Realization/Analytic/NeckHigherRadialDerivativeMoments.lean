module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckAngularRadialDerivative
public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckHigherJetSpectrum

@[expose] public section

/-! Actual first radial derivative slices and their genuine normalized angular moments. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_09a06a27_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def higherRadialDerivativeCircle {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : AngularSource S α) (s : Icc (-S) S) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => higherAngularRadialDerivativeSum (show 0 ≤ S by linarith) q (s,θ),
    (continuous_higherAngularRadialDerivativeSum hS hα0 q).comp (continuous_const.prodMk continuous_id)⟩

def higherRadialDerivativeCircleTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (s : Icc (-S) S) (k : ℕ) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => higherAngularRadialDerivativeTerm hS q k (s,θ),
    (continuous_higherAngularRadialDerivativeTerm hS q k).comp (continuous_const.prodMk continuous_id)⟩


theorem norm_higherRadialDerivativeCircleTerm_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (s : Icc (-S) S) (k : ℕ) :
    ‖higherRadialDerivativeCircleTerm (show 0 ≤ S by linarith) q s k‖ ≤ higherAngularDerivativeMajorant q k := by
  apply (ContinuousMap.norm_le _ (by unfold higherAngularDerivativeMajorant; positivity)).mpr
  intro θ
  exact higherAngularRadialDerivativeTerm_bound hS q k (s,θ)

theorem hasSum_higherRadialDerivativeCircleTerm {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : Icc (-S) S) :
    HasSum (higherRadialDerivativeCircleTerm (show 0 ≤ S by linarith) q s)
      (higherRadialDerivativeCircle hS hα0 q s) := by
  have hs := ((summable_higherAngularDerivativeMajorant hα0 q).of_norm_bounded
    (fun k => norm_higherRadialDerivativeCircleTerm_le hS q s k)).hasSum
  have he : higherRadialDerivativeCircle hS hα0 q s =
      ∑' k, higherRadialDerivativeCircleTerm (show 0 ≤ S by linarith) q s k := by
    ext θ
    exact ((ContinuousMap.evalCLM ℝ θ).hasSum hs).tsum_eq
  rw [he]
  exact hs

theorem higherRadialDerivativeCircleTerm_moment {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (s : Icc (-S) S) (sine : Bool) (k j : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (higherRadialDerivativeCircleTerm hS q s j) =
      if j = k then deriv (angularParticularMode hS q sine (j+2)) s.val/2 else 0 := by
  change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) (j+2)
    (deriv (angularParticularMode hS q false (j+2)) s.val)
    (deriv (angularParticularMode hS q true (j+2)) s.val)) sine ((k+2 : ℕ) : ℤ) = _
  rw [realCirclePair_moment _ _ _ (by omega) (by omega)]
  by_cases hj : j = k
  · subst j
    cases sine <;> simp
  · have hne : k+2 ≠ j+2 := by omega
    simp only [hne,hj,ite_false]

theorem higherRadialDerivativeCircle_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : Icc (-S) S) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (higherRadialDerivativeCircle hS hα0 q s) =
      deriv (angularParticularMode (show 0 ≤ S by linarith) q sine (k+2)) s.val/2 := by
  have h := (continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)).hasSum
    (hasSum_higherRadialDerivativeCircleTerm hS hα0 q s)
  simp only [higherRadialDerivativeCircleTerm_moment] at h
  simpa only [tsum_ite_eq] using h.tsum_eq.symm

theorem higherRadialDerivativeCircle_low_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : Icc (-S) S) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ) (higherRadialDerivativeCircle hS hα0 q s) = 0 := by
  have h := (continuousAngularMomentCLM sine (n.val : ℤ)).hasSum
    (hasSum_higherRadialDerivativeCircleTerm hS hα0 q s)
  have hz (k : ℕ) : continuousAngularMomentCLM sine (n.val : ℤ)
      (higherRadialDerivativeCircleTerm (show 0 ≤ S by linarith) q s k) = 0 := by
    change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) (k+2)
      (deriv (angularParticularMode (show 0 ≤ S by linarith) q false (k+2)) s.val)
      (deriv (angularParticularMode (show 0 ≤ S by linarith) q true (k+2)) s.val)) sine (n.val : ℤ) = 0
    exact realCirclePair_low_moment_zero _ (by omega) _ _ n sine
  have h0 : HasSum (fun _ : ℕ => (0 : ℝ))
      (continuousAngularMomentCLM sine (n.val : ℤ) (higherRadialDerivativeCircle hS hα0 q s)) := by
    simpa only [hz] using h
  exact h0.unique hasSum_zero

end Steklov.Realization.Analytic.Neck
