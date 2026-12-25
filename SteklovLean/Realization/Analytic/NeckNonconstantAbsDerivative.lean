module

public import SteklovLean.Realization.Analytic.NeckCircleC2HighSpectrum
public import SteklovLean.Realization.Analytic.NeckHigherDtNOperator

@[expose] public section

/-! # The genuine |frequency| operator on complete circle C²,alpha data
This bounded compatible C¹,alpha realization has exactly the original
nonconstant Fourier multiplier values and is independent of the neck length.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_5bbc585c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def firstCircleC1Linear {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : (ℝ × ℝ) →ₗ[ℝ] CircleC1Jet α where
  toFun p := firstCircleC1Jet p.1 p.2 α hα1
  map_add' p q := firstCircleC1Jet_add p.1 p.2 q.1 q.2 α hα1
  map_smul' c p := firstCircleC1Jet_smul p.1 p.2 c α hα1

theorem norm_firstCircleC1Linear_apply_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (p : ℝ × ℝ) :
    ‖firstCircleC1Linear hα1 p‖ ≤ 4*‖p‖ := by
  have hf : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hg : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
  exact (firstCircleC1Jet_norm_bound p.1 p.2 α hα1).trans (by linarith)

def firstCircleC1CLM {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : (ℝ × ℝ) →L[ℝ] CircleC1Jet α :=
  (firstCircleC1Linear hα1).mkContinuous 4 (norm_firstCircleC1Linear_apply_le hα1)

def circleC2FirstPairReadCLM (α : ℝ≥0) : CircleC2Jet α →L[ℝ] (ℝ × ℝ) :=
  (circleC2FirstAmplitudeCLM α false).prod (circleC2FirstAmplitudeCLM α true)

theorem higherPrincipalBoundaryFamily_highProjection {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    higherPrincipalBoundaryFamily (circleC2HighCLM hα1 f) sine θ = higherPrincipalBoundaryFamily f sine θ := by
  apply tsum_congr
  intro k
  rw [circleC2RealCoefficient_highProjection hα1 f sine (by omega)]

def nonconstantAbsDerivativeCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] CircleC1Jet α :=
  (firstCircleC1CLM hα1.le).comp (circleC2FirstPairReadCLM α) +
    (higherCircleAbsDerivativeCLM hα0 hα1).comp (circleC2HighProjectionCLM hα1.le)

theorem nonconstantAbsDerivativeCLM_value {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    values (nonconstantAbsDerivativeCLM hα0 hα1 f).val.1 θ = nonconstantPrincipalBoundaryValue f θ := by
  change values (firstCircleC1Jet (circleC2FirstAmplitudeCLM α false f) (circleC2FirstAmplitudeCLM α true f) α hα1.le).val.1 θ +
    values (higherCircleAbsDerivativeCLM hα0 hα1 (circleC2HighProjectionCLM hα1.le f)).val.1 θ = _
  rw [firstCircleC1Jet_values,higherCircleAbsDerivativeCLM_value]
  change realCirclePair (2 * Real.pi) 1 (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1) θ +
    (higherPrincipalBoundaryFamily (circleC2HighCLM hα1.le f) false θ+
      higherPrincipalBoundaryFamily (circleC2HighCLM hα1.le f) true θ) = _
  rw [higherPrincipalBoundaryFamily_highProjection,higherPrincipalBoundaryFamily_highProjection]
  rfl

end Steklov.Realization.Analytic.Neck
