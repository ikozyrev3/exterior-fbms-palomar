module

public import SteklovLean.Realization.Analytic.NeckAbsDerivativePoisson
public import SteklovLean.Realization.Analytic.NeckMeanZeroDtN

@[expose] public section

/-! The original |frequency| principal is a genuine bounded C2/C1 trace
isomorphism on the exact complete mean-zero circle carriers. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem meanZeroAbsDerivativeCLM_eq_poissonNormal {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    meanZeroAbsDerivativeCLM hα0 hα1=meanZeroPoissonNormalCLM hα0 hα1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  exact nonconstantAbsDerivativeCLM_eq_poissonNormal_apply hα0 hα1 f.val

theorem meanZeroAbsDerivativeCLM_inverse_right {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : CircleMeanZeroC1Jet α) :
    meanZeroAbsDerivativeCLM hα0 hα1 (traceAbsInverseCandidateCLM hα0 hα1 g)=g :=
  (DFunLike.congr_fun (meanZeroAbsDerivativeCLM_eq_poissonNormal hα0 hα1) _).trans
    (meanZeroPoissonNormalCLM_candidate_rightInverse hα0 hα1 g)

theorem meanZeroAbsDerivativeCLM_inverse_left {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleMeanZeroC2Jet α) :
    traceAbsInverseCandidateCLM hα0 hα1 (meanZeroAbsDerivativeCLM hα0 hα1 f)=f :=
  (congrArg (traceAbsInverseCandidateCLM hα0 hα1)
    (DFunLike.congr_fun (meanZeroAbsDerivativeCLM_eq_poissonNormal hα0 hα1) f)).trans
      (traceAbsInverseCandidateCLM_poisson_leftInverse hα0 hα1 f)

def meanZeroAbsDerivativeEquiv {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    CircleMeanZeroC2Jet α ≃L[ℝ] CircleMeanZeroC1Jet α where
  toLinearEquiv :=
    { toLinearMap := (meanZeroAbsDerivativeCLM hα0 hα1).toLinearMap
      invFun := traceAbsInverseCandidateCLM hα0 hα1
      left_inv := meanZeroAbsDerivativeCLM_inverse_left hα0 hα1
      right_inv := meanZeroAbsDerivativeCLM_inverse_right hα0 hα1 }
  continuous_toFun := (meanZeroAbsDerivativeCLM hα0 hα1).continuous
  continuous_invFun := (traceAbsInverseCandidateCLM hα0 hα1).continuous


end Steklov.Realization.Analytic.Neck
