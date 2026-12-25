module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckAngularTangentialDerivative
public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckHigherJetSpectrum

@[expose] public section

/-! Actual first angular derivative slices and their genuine normalized angular moments. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_3e5798a2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def higherTangentialDerivativeCircle {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : AngularSource S α) (s : Icc (-S) S) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => higherAngularTangentialDerivativeSum (show 0 ≤ S by linarith) q (s,θ),
    (continuous_higherAngularTangentialDerivativeSum (show 0 < S by linarith) hα0 q).comp (continuous_const.prodMk continuous_id)⟩

def higherTangentialDerivativeCircleTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (s : Icc (-S) S) (k : ℕ) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => higherAngularTangentialDerivativeTerm hS q k (s,θ),
    (continuous_higherAngularTangentialDerivativeTerm hS q k).comp (continuous_const.prodMk continuous_id)⟩


theorem norm_higherTangentialDerivativeCircleTerm_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (s : Icc (-S) S) (k : ℕ) :
    ‖higherTangentialDerivativeCircleTerm (show 0 ≤ S by linarith) q s k‖ ≤ higherAngularDerivativeMajorant q k := by
  apply (ContinuousMap.norm_le _ (by unfold higherAngularDerivativeMajorant; positivity)).mpr
  intro θ
  exact higherAngularTangentialDerivativeTerm_bound (show 0 < S by linarith) q k (s,θ)

theorem hasSum_higherTangentialDerivativeCircleTerm {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : Icc (-S) S) :
    HasSum (higherTangentialDerivativeCircleTerm (show 0 ≤ S by linarith) q s)
      (higherTangentialDerivativeCircle hS hα0 q s) := by
  have hs := ((summable_higherAngularDerivativeMajorant hα0 q).of_norm_bounded
    (fun k => norm_higherTangentialDerivativeCircleTerm_le hS q s k)).hasSum
  have he : higherTangentialDerivativeCircle hS hα0 q s =
      ∑' k, higherTangentialDerivativeCircleTerm (show 0 ≤ S by linarith) q s k := by
    ext θ
    exact ((ContinuousMap.evalCLM ℝ θ).hasSum hs).tsum_eq
  rw [he]
  exact hs

theorem higherTangentialDerivativeCircleTerm_pair {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (s : Icc (-S) S) (k : ℕ) :
    (higherTangentialDerivativeCircleTerm hS q s k : AddCircle (2*Real.pi) → ℝ) =
      realCirclePair (2*Real.pi) (k+2)
        (((k+2 : ℕ) : ℝ)*angularParticularMode hS q true (k+2) s.val)
        (-((k+2 : ℕ) : ℝ)*angularParticularMode hS q false (k+2) s.val) := by
  funext θ
  change -((k+2 : ℕ) : ℝ)*angularParticularMode hS q false (k+2) s.val*
      circleSine (2*Real.pi) ((k+2 : ℕ) : ℤ) θ +
      ((k+2 : ℕ) : ℝ)*angularParticularMode hS q true (k+2) s.val*
      circleCosine (2*Real.pi) ((k+2 : ℕ) : ℤ) θ = _
  dsimp only [realCirclePair]
  ring

theorem higherTangentialDerivativeCircleTerm_moment {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (s : Icc (-S) S) (sine : Bool) (k j : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (higherTangentialDerivativeCircleTerm hS q s j) =
      if j = k then (if sine then -((j+2 : ℕ) : ℝ) else ((j+2 : ℕ) : ℝ))*
        angularParticularMode hS q (!sine) (j+2) s.val/2 else 0 := by
  change angularMoment (2*Real.pi) (higherTangentialDerivativeCircleTerm hS q s j) sine ((k+2 : ℕ) : ℤ) = _
  rw [higherTangentialDerivativeCircleTerm_pair]
  rw [realCirclePair_moment _ _ _ (by omega) (by omega)]
  by_cases hj : j = k
  · subst j
    cases sine <;> simp
  · have hne : k+2 ≠ j+2 := by omega
    simp only [hne,hj,ite_false]

theorem higherTangentialDerivativeCircle_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : Icc (-S) S) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (higherTangentialDerivativeCircle hS hα0 q s) =
      (if sine then -((k+2 : ℕ) : ℝ) else ((k+2 : ℕ) : ℝ))*
        angularParticularMode (show 0 ≤ S by linarith) q (!sine) (k+2) s.val/2 := by
  have h := (continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)).hasSum
    (hasSum_higherTangentialDerivativeCircleTerm hS hα0 q s)
  simp only [higherTangentialDerivativeCircleTerm_moment] at h
  simpa only [tsum_ite_eq] using h.tsum_eq.symm

theorem higherTangentialDerivativeCircle_low_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : Icc (-S) S) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ) (higherTangentialDerivativeCircle hS hα0 q s) = 0 := by
  have h := (continuousAngularMomentCLM sine (n.val : ℤ)).hasSum
    (hasSum_higherTangentialDerivativeCircleTerm hS hα0 q s)
  have hz (k : ℕ) : continuousAngularMomentCLM sine (n.val : ℤ)
      (higherTangentialDerivativeCircleTerm (show 0 ≤ S by linarith) q s k) = 0 := by
    change angularMoment (2*Real.pi) (higherTangentialDerivativeCircleTerm _ q s k) sine (n.val : ℤ) = 0
    rw [higherTangentialDerivativeCircleTerm_pair]
    exact realCirclePair_low_moment_zero _ (by omega) _ _ n sine
  have h0 : HasSum (fun _ : ℕ => (0 : ℝ))
      (continuousAngularMomentCLM sine (n.val : ℤ) (higherTangentialDerivativeCircle hS hα0 q s)) := by
    simpa only [hz] using h
  exact h0.unique hasSum_zero

end Steklov.Realization.Analytic.Neck
