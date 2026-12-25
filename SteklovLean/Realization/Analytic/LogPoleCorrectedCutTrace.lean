module

public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity
public import SteklovLean.Realization.Analytic.LogPoleHomogeneousField
public import SteklovLean.Realization.Analytic.LogPoleSeedTrace

@[expose] public section

/-! Exact cut value and genuine scaled radial derivative for the same
constructed logarithmic exterior field. Normal identity here is at strict
interior cut points; corner normal regularity is not assumed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem logPolePhysicalPeriodizedSeed_radial {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    (t0 : Ici (filledDoublingA d)) (θ0 r : ℝ) (θ : AddCircle (2*Real.pi)) :
    logPolePhysicalPeriodizedSeed t0 θ0
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r) =
    logPolePeriodizedCircleValue (2*Real.pi*filledDoublingScale d t0.val) r θ :=
  physicalCentrePeriodization_cover_complex (filledDoublingScale_pos hd0 hd t0.property) _ _ _

theorem logPoleHomogeneousField_cut_value {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d ≤ 1/2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0 < R) (hR1 : R < 1) (θ : AddCircle (2*Real.pi)) :
    logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R) =
    Real.log R - logPoleNativeFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R) := by
  change logPolePhysicalPeriodizedSeed t0 θ0 _ - _ = _
  rw [logPolePhysicalPeriodizedSeed_radial hd0.le hd t0 θ0 R θ,
    logPolePeriodizedCircleValue_inner (filledDoubling_physical_angular_period_ge_three hd0.le hd t0) hR hR1]

theorem logPolePhysicalPeriodizedSeed_radial_hasDerivWithinAt {d R : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0 < R) (hR1 : R < 1) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun r => logPolePhysicalPeriodizedSeed t0 θ0
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r))
      (1/R) (Ici R) R := by
  have he : (fun r => logPolePhysicalPeriodizedSeed t0 θ0
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r)) =
      (fun r => logPolePeriodizedCircleValue (2*Real.pi*filledDoublingScale d t0.val) r θ) :=
    funext (fun r => logPolePhysicalPeriodizedSeed_radial hd0 hd t0 θ0 r θ)
  rw [he]
  exact (logPolePeriodizedCircleValue_hasDerivAt
    (filledDoubling_physical_angular_period_ge_three hd0 hd t0) hR hR1 θ).hasDerivWithinAt


end Steklov.Realization.Analytic
