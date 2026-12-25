module

public import SteklovLean.Realization.Analytic.FilledNativeCorrectionC2Jet
public import SteklovLean.Realization.Analytic.FilledPhysicalCircleValueNorm
public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity

@[expose] public section

/-! The compatible native C2 circle value trace is exactly the actual
quotient correction; its negative is the true homogeneous lift value error. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_84d4019f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledNativeCircleValueJet_value {d δ R : ℝ} {α : ℝ≥0}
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
    (filledPhysicalCircleValueJet (filledDoublingScale_pos hd0 hd t0.property) hR (t0.val,θ0)
      hα1 Z hcircle hZ J hinterior).val.1 θ=
      filledNativeQuotientCorrection hd hα1 hδ hδ1 C U
        (filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t0.val) (t0.val,θ0)
          ⟨holePolarPoint R 1 θ,hcircle θ⟩) := by
  dsimp only
  change values (filledPhysicalCircleCoordinateTrace (filledDoublingScale_pos hd0 hd t0.property)
    hR (t0.val,θ0) Z hcircle hZ 0 ((filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U).val 0)) θ=_
  unfold filledPhysicalCircleCoordinateTrace
  rw [holePhysicalCircleTraceCLM_values,sourceRestriction_values,filledPhysicalCoordinateSource_values]
  simp only [pow_zero,inv_one,one_mul]
  unfold filledNativeCorrectionC2Jet
  rw [filledC2JetProduct_value,filledOmegaC2Jet_value hd0 hd hα1 _ 0]
  rfl

theorem filledHomogeneousLift_value_error_is_compatible_trace {d δ R : ℝ} {α : ℝ≥0}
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
    filledHomogeneousQuotient hd hα1.le hδ hδ1 t0 θ0 R f C U
      (filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t0.val) (t0.val,θ0)
        ⟨holePolarPoint R 1 θ,hcircle θ⟩)-f.val.1 θ=
      -(filledPhysicalCircleValueJet (filledDoublingScale_pos hd0 hd t0.property) hR.le (t0.val,θ0)
        hα1.le Z hcircle hZ J hinterior).val.1 θ := by
  dsimp only
  rw [filledHomogeneousQuotient_cut_values hd0 hd hα1.le hδ hδ1 t0 θ0 hR hR1 f C U θ (hcircle θ),
    sub_sub_cancel_left,filledNativeCircleValueJet_value hd0 hd hα1.le hδ hδ1 t0 θ0 C U hR.le Z hcircle hZ hinterior θ]

theorem filledPhysicalCircleTrace_pair_norm_le (d : ℝ) {k R : ℝ}
    (hk : 0<k) (hR : 0≤R) (base : ℝ×ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k base)
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d k base)∈Z)
    (E : FilledC2HolderJet (filledDoublingA d) α)
    (hinterior : ∀ θ : AddCircle (2*Real.pi), filledDoublingA d<
      (filledDoublingCentreCover k base (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1) :
    ‖filledPhysicalCircleValueJet hk hR base hα1 Z hcircle hZ E hinterior‖+
      ‖filledPhysicalCircleNormalJet hk hR base hα1 Z hcircle hZ E hinterior‖≤
      320*filledPhysicalScaledPatchC2Norm d hk base R Z E := by
  have hv := norm_filledPhysicalCircleValueJet_le d hk hR base hα1 Z hcircle hZ E hinterior
  have hn := norm_filledPhysicalCircleNormalJet_le d hk hR base hα1 Z hcircle hZ E hinterior
  exact (add_le_add hv hn).trans_eq (by ring)

end Steklov.Realization.Analytic
