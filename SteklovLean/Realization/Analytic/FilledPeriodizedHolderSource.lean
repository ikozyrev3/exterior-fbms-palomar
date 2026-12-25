module

public import SteklovLean.Realization.Analytic.FilledPhysicalPeriodizedForcing
public import SteklovLean.Realization.Analytic.Holder.LipschitzSourcePullback
public import SteklovLean.Realization.Analytic.PhysicalQuotientHolder
public import SteklovLean.Realization.Analytic.VerticalPeriodizationSeparation

@[expose] public section

/-! The genuine periodized source on the filled geometric end. The norm
here uses the cylinder product metric, not an asserted intrinsic norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledPeriodizedHolderSource {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    Source (FilledCylinder (filledDoublingA d)) α :=
  lipschitzSourcePullback (filledCylinderInclusion (filledDoublingA d))
    (lipschitzWith_filledCylinderInclusion _)
    (physicalQuotientPeriodizedSource (filledDoublingScale_pos hd0 hd t0.property)
      (filledDoubling_physical_angular_period_ge_three hd0 hd t0) (t0.val,θ0) q hq)

@[simp] theorem values_filledPeriodizedHolderSource {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (p : FilledCylinder (filledDoublingA d)) :
    values (filledPeriodizedHolderSource hd0 hd t0 θ0 q hq) p=
      filledPhysicalPeriodizedForcing t0 θ0 q p := rfl

theorem scaledNorm_filledPeriodizedHolderSource_le {d R T : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (hR0 : 0≤R) (hR1 : R≤1) (hT : 0≤T)
    (hTR : T*(2*filledDoublingScale d t0.val)≤R) :
    sourceScaledHolderNorm T (filledPeriodizedHolderSource hd0 hd t0 θ0 q hq)
      ≤12*sourceScaledHolderNorm R q := by
  exact (lipschitzSourcePullback_scaled_norm_le _ (lipschitzWith_filledCylinderInclusion _)
    _ hT (by simp)).trans
    (scaledNorm_physicalQuotientPeriodizedSource_le
      (filledDoublingScale_pos hd0 hd t0.property)
      (filledDoubling_physical_angular_period_ge_three hd0 hd t0) (t0.val,θ0)
      hR0 hR1 hT hTR q hq)

theorem hasCompactSupport_filledPeriodizedHolderSource {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    HasCompactSupport (fun p ↦ values (filledPeriodizedHolderSource hd0 hd t0 θ0 q hq) p) := by
  simpa only [values_filledPeriodizedHolderSource] using
    hasCompactSupport_filledPhysicalPeriodizedForcing hd0 hd t0 θ0 q hq


end Steklov.Realization.Analytic
