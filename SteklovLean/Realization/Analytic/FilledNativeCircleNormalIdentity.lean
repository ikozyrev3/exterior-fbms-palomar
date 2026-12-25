module

public import SteklovLean.Realization.Analytic.FilledNativeCutPointEstimate
public import SteklovLean.Realization.Analytic.FilledPhysicalCircleNormalJet

@[expose] public section

/-! The compatible normal jet is exactly the actual native radial
correction trace, and exactly the homogeneous lift's normal error. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_4968c66a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledNativeCircleNormalJet_value {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hR : 0≤R)
    (Z : Set (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0))
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0))∈Z)
    (hinterior : ∀ θ, filledDoublingA d<
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R).1)
    (θ : AddCircle (2*Real.pi)) :
    let J := filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
    values (filledPhysicalCircleNormalJet (filledDoublingScale_pos hd0 hd t0.property) hR (t0.val,θ0)
      hα1 Z hcircle hZ J hinterior).val.1 θ=
      R*deriv (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ) R := by
  have he := filledNativeCorrectionRadialTrace_hasDerivAt_coordinates hd0 hd hα1 hδ hδ1 t0 θ0 C U θ
    (hinterior θ) (hcircle θ)
  dsimp only
  change values (filledPhysicalCircleNormalTrace (filledDoublingScale_pos hd0 hd t0.property) hR
    (t0.val,θ0) hα1 Z hcircle hZ (filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U)) θ=_
  rw [filledPhysicalCircleNormalTrace_values,he.deriv]
  simp only [filledPhysicalCircleCoordinateTrace,holePhysicalCircleTraceCLM_values,
    sourceRestriction_values,filledPhysicalCoordinateSource_values]
  dsimp only [holePhysicalCircleInclusion]
  ring

theorem filledHomogeneousLift_normal_error_is_compatible_trace {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (t0 : Ici (filledDoublingA d)) (θ0 C : ℝ)
    (U : FilledC2HolderJet (filledDoublingA d) α) (f : CircleC2Jet α)
    (hR : 0<R) (hR1 : R≤1)
    (Z : Set (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0))
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0))∈Z)
    (hinterior : ∀ θ, filledDoublingA d<
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R).1)
    (θ : AddCircle (2*Real.pi)) :
    let J := filledNativeCorrectionC2Jet hd0 hd hα1.le hδ hδ1 C U;
    -R*derivWithin (fun r => filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C U
        (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r)) (Ici R) R-
      values (poissonNormalHolderCLM hα hα1 f).val.1 θ=
      values (filledPhysicalCircleNormalJet (filledDoublingScale_pos hd0 hd t0.property) hR.le (t0.val,θ0)
        hα1.le Z hcircle hZ J hinterior).val.1 θ := by
  dsimp only
  rw [filledPeriodizedHomogeneousSeed_cut_normal_identity hd0 hd hδ hδ1 t0 θ0 hR hR1 hα hα1 f C U θ (hinterior θ),
    add_sub_cancel_left]
  exact (filledNativeCircleNormalJet_value hd0 hd hα1.le hδ hδ1 t0 θ0 C U hR.le Z hcircle hZ hinterior θ).symm

end Steklov.Realization.Analytic
