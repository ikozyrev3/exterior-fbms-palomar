module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Coefficients
public import SteklovLean.Realization.Analytic.NeckPoissonModeJets

@[expose] public section

/-! # Exponentially weighted actual Poisson modes sum in the complete compatible neck norm -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_00a65fcc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem summable_poissonRemainderMajorant :
    Summable (fun k : ℕ => Real.exp (-2*((k+2 : ℕ) : ℝ))) := by
  have hs := (summable_nat_add_iff 2).mpr
    (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-2 : ℝ) < 0))
  convert! hs using 1
  ext k
  congr 1
  ring

def poissonExponentialRemainderBound (α : ℝ≥0) : ℝ :=
  (2*poissonC2HolderConstant α*Real.pi^(α : ℝ))*(∑' k : ℕ, Real.exp (-2*((k+2 : ℕ) : ℝ)))

theorem poissonExponentialRemainderBound_nonneg {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    0 ≤ poissonExponentialRemainderBound α := by
  have hc := (norm_nonneg (poissonC2HolderCLM hα0 hα1)).trans (norm_poissonC2HolderCLM_le hα0 hα1)
  unfold poissonExponentialRemainderBound
  positivity

def weightedRightPoissonTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ)
    (f : CircleC2Jet α) (sine : Bool) (k : ℕ) : NeckC2HolderJet hS α :=
  (w k*circleC2RealCoefficient f sine (k+2)) • rightNeckPoissonMode hS hα0 hα1 (k+2) sine

set_option maxHeartbeats 800000 in
theorem norm_weightedRightPoissonTerm_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k, |w k| ≤ W*Real.exp (-2*((k+2 : ℕ) : ℝ)*S))
    (f : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    ‖weightedRightPoissonTerm (zero_le_one.trans hS) hα0 hα1 w f sine k‖ ≤
      (W*2*poissonC2HolderConstant α*Real.pi^(α : ℝ)*‖f‖)*Real.exp (-2*((k+2 : ℕ) : ℝ)) := by
  let n : ℕ := k+2
  have hn0 : (0 : ℝ) < (n : ℝ) := by dsimp [n]; positivity
  have hc : 0 ≤ poissonC2HolderConstant α :=
    (norm_nonneg (poissonC2HolderCLM hα0 hα1)).trans (norm_poissonC2HolderCLM_le hα0 hα1)
  have hcoef := circleSecondHolder_weighted_coefficient_decay f.val.1 f.val.2.1 f.val.2.2
    (circleC2Jet_first_hasDerivAt f) (circleC2Jet_second_hasDerivAt f) sine n (by dsimp [n]; omega)
  have hcf := hcoef.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (circleC2Jet_second_norm_le f) (by positivity : 0 ≤ Real.pi^(α : ℝ))) (sq_nonneg (n : ℝ)))
  have hco : (n : ℝ)^2*((n : ℝ)^(α : ℝ)*|circleC2RealCoefficient f sine n|) ≤ ‖f‖*Real.pi^(α : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hcf (sq_nonneg (n : ℝ))
    have halg (b : ℝ) : (n : ℝ)^2*(b/(n : ℝ)^2) = b := by field_simp
    have he := halg (‖f‖*Real.pi^(α : ℝ))
    exact h.trans_eq he
  have hw : |w k| ≤ W*Real.exp (-2*(n : ℝ)) := by
    apply (hW k).trans
    apply mul_le_mul_of_nonneg_left _ hW0
    apply Real.exp_le_exp.mpr
    dsimp [n]
    nlinarith
  change ‖(w k*circleC2RealCoefficient f sine n) • rightNeckPoissonMode (zero_le_one.trans hS) hα0 hα1 n sine‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ (|w k| * |circleC2RealCoefficient f sine n|)*(2*poissonC2HolderConstant α*(n : ℝ)^2*(n : ℝ)^(α : ℝ)) :=
      mul_le_mul_of_nonneg_left (norm_rightNeckPoissonMode_le (zero_le_one.trans hS) hα0 hα1 (by dsimp [n]; omega) sine) (by positivity)
    _ = (2*poissonC2HolderConstant α)*(|w k| * ((n : ℝ)^2*((n : ℝ)^(α : ℝ)*|circleC2RealCoefficient f sine n|))) := by ring
    _ ≤ (2*poissonC2HolderConstant α)*((W*Real.exp (-2*(n : ℝ)))*(‖f‖*Real.pi^(α : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hw hco (by positivity) (by positivity)) (by positivity)
    _ = _ := by dsimp [n]; ring

theorem summable_norm_weightedRightPoissonTerm {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k, |w k| ≤ W*Real.exp (-2*((k+2 : ℕ) : ℝ)*S)) (f : CircleC2Jet α) (sine : Bool) :
    Summable (fun k : ℕ => ‖weightedRightPoissonTerm (zero_le_one.trans hS) hα0 hα1 w f sine k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_poissonRemainderMajorant.mul_left (W*2*poissonC2HolderConstant α*Real.pi^(α : ℝ)*‖f‖))
  exact fun k => norm_weightedRightPoissonTerm_le hS hα0 hα1 w hW0 hW f sine k

def weightedRightPoissonSum {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) (f : CircleC2Jet α) (sine : Bool) :
    NeckC2HolderJet hS α := ∑' k : ℕ, weightedRightPoissonTerm hS hα0 hα1 w f sine k

theorem hasSum_weightedRightPoissonTerm {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k, |w k| ≤ W*Real.exp (-2*((k+2 : ℕ) : ℝ)*S)) (f : CircleC2Jet α) (sine : Bool) :
    HasSum (weightedRightPoissonTerm (zero_le_one.trans hS) hα0 hα1 w f sine)
      (weightedRightPoissonSum (zero_le_one.trans hS) hα0 hα1 w f sine) :=
  (Summable.of_norm (summable_norm_weightedRightPoissonTerm hS hα0 hα1 w hW0 hW f sine)).hasSum

theorem norm_weightedRightPoissonSum_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (w : ℕ → ℝ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ k, |w k| ≤ W*Real.exp (-2*((k+2 : ℕ) : ℝ)*S)) (f : CircleC2Jet α) (sine : Bool) :
    ‖weightedRightPoissonSum (zero_le_one.trans hS) hα0 hα1 w f sine‖ ≤ (W*poissonExponentialRemainderBound α)*‖f‖ := by
  have h := tsum_of_norm_bounded
    (summable_poissonRemainderMajorant.mul_left (W*2*poissonC2HolderConstant α*Real.pi^(α : ℝ)*‖f‖)).hasSum
    (fun k => norm_weightedRightPoissonTerm_le hS hα0 hα1 w hW0 hW f sine k)
  apply h.trans_eq
  rw [summable_poissonRemainderMajorant.tsum_mul_left]
  unfold poissonExponentialRemainderBound
  ring

end Steklov.Realization.Analytic.Neck
