module

public import SteklovLean.Realization.Analytic.NeckFirstCompatibleOperator
public import SteklovLean.Realization.Analytic.NeckFirstDirichletJetMap

@[expose] public section

/-! # The full original first boundary harmonic in the complete compatible neck carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_42714964_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleC2FirstAmplitudeCLM (α : ℝ≥0) (sine : Bool) : CircleC2Jet α →L[ℝ] ℝ :=
  (2 : ℝ) • (continuousAngularMomentCLM sine 1).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (circleC2JetSubmodule α).subtypeL)

theorem circleC2FirstAmplitudeCLM_apply (α : ℝ≥0) (sine : Bool) (f : CircleC2Jet α) :
    circleC2FirstAmplitudeCLM α sine f = circleC2RealCoefficient f sine 1 := rfl

theorem norm_circleC2FirstAmplitudeCLM_apply_le (α : ℝ≥0) (sine : Bool) (f : CircleC2Jet α) :
    ‖circleC2FirstAmplitudeCLM α sine f‖ ≤ 2*‖f‖ := by
  change ‖(2 : ℝ)*angularMoment (2 * Real.pi) f.val.1 sine 1‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (norm_continuous_angularMoment_le f.val.1 sine 1) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le f.val) (by norm_num))

def circleC2FirstAmplitudePairCLM (α : ℝ≥0) (sine : Bool) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] (ℝ × ℝ) :=
  (circleC2FirstAmplitudeCLM α sine).prodMap (circleC2FirstAmplitudeCLM α sine)

theorem norm_circleC2FirstAmplitudePairCLM_apply_le (α : ℝ≥0) (sine : Bool)
    (p : CircleC2Jet α × CircleC2Jet α) :
    ‖circleC2FirstAmplitudePairCLM α sine p‖ ≤ 2*‖p‖ := by
  change max ‖circleC2FirstAmplitudeCLM α sine p.1‖ ‖circleC2FirstAmplitudeCLM α sine p.2‖ ≤ _
  exact max_le
    ((norm_circleC2FirstAmplitudeCLM_apply_le α sine p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (by norm_num)))
    ((norm_circleC2FirstAmplitudeCLM_apply_le α sine p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (by norm_num)))

def firstBoundaryCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] NeckC2HolderJet (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α :=
  (firstEndCompatibleCLM χ hS hα1 false).comp (circleC2FirstAmplitudePairCLM α false) +
    (firstEndCompatibleCLM χ hS hα1 true).comp (circleC2FirstAmplitudePairCLM α true)

theorem firstBoundaryCompatibleCLM_value (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (p : AngularCylinder S) :
    values (firstBoundaryCompatibleCLM χ hS hα1 (f,g)).val.1 p =
      (firstDirichletClassicalField χ S f g).value (p.1.val,p.2) := rfl

theorem norm_firstBoundaryCompatibleCLM_apply_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (p : CircleC2Jet α × CircleC2Jet α) :
    ‖firstBoundaryCompatibleCLM χ hS hα1 p‖ ≤ 48*firstEndC3UniformConstant χ*‖p‖ := by
  have hterm (sine : Bool) :
      ‖firstEndCompatibleCLM χ hS hα1 sine (circleC2FirstAmplitudePairCLM α sine p)‖ ≤
        24*firstEndC3UniformConstant χ*‖p‖ := by
    have h1 := norm_firstEndCompatibleLinear_apply_le χ hS hα1 sine (circleC2FirstAmplitudePairCLM α sine p)
    have h2 := mul_le_mul_of_nonneg_left (norm_circleC2FirstAmplitudePairCLM_apply_le α sine p)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (firstEndC3UniformConstant_nonneg χ))
    exact h1.trans (h2.trans_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add (hterm false) (hterm true)).trans_eq (by ring))


end Steklov.Realization.Analytic.Neck
