module

public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJetCompatibility
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJetOperator

@[expose] public section

/-! # Actual frequency-weighted correction series in the complete compatible carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_de247bac_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def weightedRightCorrectionTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) (f : CircleC2Jet α) (sine : Bool) (k : ℕ) : NeckC2HolderJet hS α :=
  ⟨w k • rightPoissonCorrectionJetTerm hα1 S f sine k,
    (neckC2JetSubmodule hS α).smul_mem _ ((neckC2JetSubmodule hS α).smul_mem _
      (rightPoissonCorrectionJetMode_mem hS hα1 (by omega : 2 ≤ k+2) sine))⟩

theorem norm_weightedRightCorrectionTerm_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k, |w k| ≤ W) (f : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    ‖weightedRightCorrectionTerm hS hα1 w f sine k‖ ≤ (W*36*Real.pi^(α : ℝ)*‖f‖)/((k+2 : ℕ) : ℝ)^2 := by
  change ‖w k • rightPoissonCorrectionJetTerm hα1 S f sine k‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (hW k) (norm_rightPoissonCorrectionJetTerm_le hα1 S f sine k)
    (norm_nonneg _) ((abs_nonneg (w k)).trans (hW k))).trans_eq (by ring)

theorem summable_norm_weightedRightCorrectionTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k, |w k| ≤ W) (f : CircleC2Jet α) (sine : Bool) :
    Summable (fun k : ℕ => ‖weightedRightCorrectionTerm hS hα1 w f sine k‖) := by
  have hs : Summable (fun k : ℕ => 1/((k+2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hs.mul_left (W*36*Real.pi^(α : ℝ)*‖f‖))
  intro k
  simpa only [mul_one_div] using norm_weightedRightCorrectionTerm_le hS hα1 w hW f sine k

def weightedRightCorrectionSum {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) (f : CircleC2Jet α) (sine : Bool) : NeckC2HolderJet hS α :=
  ∑' k : ℕ, weightedRightCorrectionTerm hS hα1 w f sine k

theorem hasSum_weightedRightCorrectionTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k, |w k| ≤ W) (f : CircleC2Jet α) (sine : Bool) :
    HasSum (weightedRightCorrectionTerm hS hα1 w f sine) (weightedRightCorrectionSum hS hα1 w f sine) :=
  (Summable.of_norm (summable_norm_weightedRightCorrectionTerm hS hα1 w hW f sine)).hasSum

theorem norm_weightedRightCorrectionSum_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k, |w k| ≤ W) (f : CircleC2Jet α) (sine : Bool) :
    ‖weightedRightCorrectionSum hS hα1 w f sine‖ ≤ (W*poissonCorrectionJetBound α)*‖f‖ := by
  have hs : Summable (fun k : ℕ => 1/((k+2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have h := tsum_of_norm_bounded (hs.mul_left (W*36*Real.pi^(α : ℝ)*‖f‖)).hasSum
    (fun k => by simpa only [mul_one_div] using norm_weightedRightCorrectionTerm_le hS hα1 w hW f sine k)
  apply h.trans_eq
  rw [hs.tsum_mul_left]
  unfold poissonCorrectionJetBound
  ring

theorem weightedRightCorrectionTerm_add {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    weightedRightCorrectionTerm hS hα1 w (f+g) sine k =
      weightedRightCorrectionTerm hS hα1 w f sine k+weightedRightCorrectionTerm hS hα1 w g sine k := by
  apply Subtype.ext
  change w k • rightPoissonCorrectionJetTerm hα1 S (f+g) sine k = _
  rw [rightPoissonCorrectionJetTerm_add, smul_add]
  rfl

theorem weightedRightCorrectionTerm_smul {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) (c : ℝ) (f : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    weightedRightCorrectionTerm hS hα1 w (c • f) sine k = c • weightedRightCorrectionTerm hS hα1 w f sine k := by
  apply Subtype.ext
  change w k • rightPoissonCorrectionJetTerm hα1 S (c • f) sine k = _
  rw [rightPoissonCorrectionJetTerm_smul, smul_comm]
  rfl

def weightedRightCorrectionLinear {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k, |w k| ≤ W) (sine : Bool) : CircleC2Jet α →ₗ[ℝ] NeckC2HolderJet hS α where
  toFun f := weightedRightCorrectionSum hS hα1 w f sine
  map_add' f g := by
    apply (hasSum_weightedRightCorrectionTerm hS hα1 w hW (f+g) sine).unique
    change HasSum (fun k : ℕ => weightedRightCorrectionTerm hS hα1 w (f+g) sine k) _
    simpa only [weightedRightCorrectionTerm_add] using!
      (hasSum_weightedRightCorrectionTerm hS hα1 w hW f sine).add (hasSum_weightedRightCorrectionTerm hS hα1 w hW g sine)
  map_smul' c f := by
    apply (hasSum_weightedRightCorrectionTerm hS hα1 w hW (c • f) sine).unique
    change HasSum (fun k : ℕ => weightedRightCorrectionTerm hS hα1 w (c • f) sine k) _
    simpa only [weightedRightCorrectionTerm_smul, RingHom.id_apply] using!
      (hasSum_weightedRightCorrectionTerm hS hα1 w hW f sine).const_smul c

def weightedRightCorrectionCLM {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k, |w k| ≤ W) (sine : Bool) : CircleC2Jet α →L[ℝ] NeckC2HolderJet hS α :=
  (weightedRightCorrectionLinear hS hα1 w hW sine).mkContinuous (W*poissonCorrectionJetBound α)
    (fun f => norm_weightedRightCorrectionSum_le hS hα1 w hW f sine)

theorem norm_weightedRightCorrectionCLM_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k, |w k| ≤ W) (sine : Bool) :
    ‖weightedRightCorrectionCLM hS hα1 w hW sine‖ ≤ W*poissonCorrectionJetBound α := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg ((abs_nonneg (w 0)).trans (hW 0)) (poissonCorrectionJetBound_nonneg α))
  exact fun f => norm_weightedRightCorrectionSum_le hS hα1 w hW f sine

/-- Evaluation is the original frequency-weighted scalar correction series. -/
theorem hasSum_weightedRightCorrection_values {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k, |w k| ≤ W) (f : CircleC2Jet α) (sine : Bool) (p : AngularCylinder S) :
    HasSum (fun k : ℕ => w k*(circleC2RealCoefficient f sine (k+2)*
      (modeRightPoissonCorrection ((k+2 : ℕ) : ℝ) S p.1.val*
        realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2)))
      (values (weightedRightCorrectionCLM hS hα1 w hW sine f).val.1 p) := by
  let ev := (neckSourceEvalCLM S α p).comp ((neckC2CoordinateCLM S α 0).comp
    (neckC2JetSubmodule hS α).subtypeL)
  have hs := ev.hasSum (hasSum_weightedRightCorrectionTerm hS hα1 w hW f sine)
  change HasSum (fun k : ℕ => w k*(circleC2RealCoefficient f sine (k+2)*
    values (rightPoissonCorrectionJetMode hα1 S (by omega : 2 ≤ k+2) sine).1 p))
      (values (weightedRightCorrectionCLM hS hα1 w hW sine f).val.1 p) at hs
  have he (k : ℕ) := (rightPoissonCorrectionJetMode_values hα1 S (by omega : 2 ≤ k+2) sine p).1
  simpa only [he] using! hs

end Steklov.Realization.Analytic.Neck
