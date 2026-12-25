module

public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJetOperator
public import SteklovLean.Realization.Analytic.NeckWeightedPoissonRemainder

@[expose] public section

/-! # Actual exponentially weighted Poisson remainders as bounded compatible operators -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_7eeb07c7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 800000 in
theorem weightedRightPoissonTerm_add {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    weightedRightPoissonTerm hS hα0 hα1 w (f+g) sine k =
      weightedRightPoissonTerm hS hα0 hα1 w f sine k+weightedRightPoissonTerm hS hα0 hα1 w g sine k := by
  unfold weightedRightPoissonTerm
  have hc : w k * circleC2RealCoefficient (f+g) sine (k+2) =
      w k * circleC2RealCoefficient f sine (k+2) + w k * circleC2RealCoefficient g sine (k+2) := by
    rw [correctionCoefficient_add, mul_add]
  exact (congrArg (fun c : ℝ => c • rightNeckPoissonMode hS hα0 hα1 (k+2) sine) hc).trans
    (add_smul _ _ _)

theorem weightedRightPoissonTerm_smul {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) (c : ℝ) (f : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    weightedRightPoissonTerm hS hα0 hα1 w (c • f) sine k = c • weightedRightPoissonTerm hS hα0 hα1 w f sine k := by
  unfold weightedRightPoissonTerm
  rw [correctionCoefficient_smul,smul_smul]
  congr 1
  ring

def weightedRightPoissonLinear {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k, |w k| ≤ W*Real.exp (-2*((k+2 : ℕ) : ℝ)*S)) (sine : Bool) :
    CircleC2Jet α →ₗ[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α where
  toFun f := weightedRightPoissonSum (zero_le_one.trans hS) hα0 hα1 w f sine
  map_add' f g := by
    apply (hasSum_weightedRightPoissonTerm hS hα0 hα1 w hW0 hW (f+g) sine).unique
    change HasSum (fun k : ℕ => weightedRightPoissonTerm (zero_le_one.trans hS) hα0 hα1 w (f+g) sine k) _
    simpa only [weightedRightPoissonTerm_add] using!
      (hasSum_weightedRightPoissonTerm hS hα0 hα1 w hW0 hW f sine).add
        (hasSum_weightedRightPoissonTerm hS hα0 hα1 w hW0 hW g sine)
  map_smul' c f := by
    apply (hasSum_weightedRightPoissonTerm hS hα0 hα1 w hW0 hW (c • f) sine).unique
    change HasSum (fun k : ℕ => weightedRightPoissonTerm (zero_le_one.trans hS) hα0 hα1 w (c • f) sine k) _
    simpa only [weightedRightPoissonTerm_smul,RingHom.id_apply] using!
      (hasSum_weightedRightPoissonTerm hS hα0 hα1 w hW0 hW f sine).const_smul c

def weightedRightPoissonCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k, |w k| ≤ W*Real.exp (-2*((k+2 : ℕ) : ℝ)*S)) (sine : Bool) :
    CircleC2Jet α →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  (weightedRightPoissonLinear hS hα0 hα1 w hW0 hW sine).mkContinuous (W*poissonExponentialRemainderBound α)
    (fun f => norm_weightedRightPoissonSum_le hS hα0 hα1 w hW0 hW f sine)

theorem norm_weightedRightPoissonCLM_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k, |w k| ≤ W*Real.exp (-2*((k+2 : ℕ) : ℝ)*S)) (sine : Bool) :
    ‖weightedRightPoissonCLM hS hα0 hα1 w hW0 hW sine‖ ≤ W*poissonExponentialRemainderBound α := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hW0 (poissonExponentialRemainderBound_nonneg hα0 hα1))
  exact fun f => norm_weightedRightPoissonSum_le hS hα0 hα1 w hW0 hW f sine

/-- Actual value-level evaluation keeps the original coefficients, weight
and right exponential, including its precise finite-cylinder height. -/
theorem hasSum_weightedRightPoisson_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k, |w k| ≤ W*Real.exp (-2*((k+2 : ℕ) : ℝ)*S))
    (f : CircleC2Jet α) (sine : Bool) (p : AngularCylinder S) :
    HasSum (fun k : ℕ => (w k*circleC2RealCoefficient f sine (k+2))*
      (Real.exp (((k+2 : ℕ) : ℝ)*(p.1.val-S))*realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2))
      (values (weightedRightPoissonCLM hS hα0 hα1 w hW0 hW sine f).val.1 p) := by
  let ev := (neckSourceEvalCLM S α p).comp ((neckC2CoordinateCLM S α 0).comp
    (neckC2JetSubmodule (zero_le_one.trans hS) α).subtypeL)
  have hs := ev.hasSum (hasSum_weightedRightPoissonTerm hS hα0 hα1 w hW0 hW f sine)
  change HasSum (fun k : ℕ => (w k*circleC2RealCoefficient f sine (k+2))*
    values (rightNeckPoissonMode (zero_le_one.trans hS) hα0 hα1 (k+2) sine).val.1 p)
      (values (weightedRightPoissonCLM hS hα0 hα1 w hW0 hW sine f).val.1 p) at hs
  simpa only [rightNeckPoissonMode_value] using! hs

end Steklov.Realization.Analytic.Neck
