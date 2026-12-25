module

public import SteklovLean.Realization.Analytic.FilledPeriodizationCLM
public import SteklovLean.Realization.Analytic.FilledPeriodizedCylinderForcing
public import SteklovLean.Realization.Analytic.Holder.SourceProductCLM

@[expose] public section

/-! The actual weighted forcing is a fixed Holder multiplier of the genuine
periodization. Its choice depends on geometry only, never on source data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
section
variable {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d≤1/2)
    (hα1 : (α : ℝ)≤1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)

include hd0 hd hα1 in
theorem exists_filledForcingMultiplier :
    ∃ w : Source (FilledCylinder (filledDoublingA d)) α,
      ∀ p, values w p=Real.exp (δ*min p.1.val (t.val+8))*
        filledNativeToCylinderFactor d (min p.1.val (t.val+8)) := by
  let H : ℝ→ℝ := fun s ↦ Real.exp (δ*s)*filledNativeToCylinderFactor d s
  have hH : ContDiff ℝ 1 H :=
    (contDiff_const.mul contDiff_id).exp.mul (contDiff_filledNativeToCylinderFactor hd0 hd)
  exact exists_compactHeightMultiplier hα1 H hH
    (show filledDoublingA d≤t.val+8 by have ht := t.property; change filledDoublingA d≤t.val at ht; linarith)
    (filledCylinderRadialHeight _) (filledCylinderRadialHeight_lipschitz _) (fun p ↦ p.1.property)

def filledForcingMultiplier : Source (FilledCylinder (filledDoublingA d)) α :=
  (exists_filledForcingMultiplier (δ := δ) hd0 hd hα1 t).choose

theorem filledForcingMultiplier_values (p : FilledCylinder (filledDoublingA d)) :
    values (filledForcingMultiplier (δ := δ) hd0 hd hα1 t) p=
      Real.exp (δ*min p.1.val (t.val+8))*filledNativeToCylinderFactor d (min p.1.val (t.val+8)) :=
  (exists_filledForcingMultiplier hd0 hd hα1 t).choose_spec p

def filledPeriodizedForcingCLM : CompactFourSource α →L[ℝ]
    Source (FilledCylinder (filledDoublingA d)) α :=
  (sourceProductCLM (filledForcingMultiplier (δ := δ) hd0 hd hα1 t)).comp
    (filledPeriodizationCLM hd0 hd t θ0)

theorem filledPeriodizedForcingCLM_values (q : CompactFourSource α)
    (p : FilledCylinder (filledDoublingA d)) :
    values (filledPeriodizedForcingCLM (δ := δ) hd0 hd hα1 t θ0 q) p=
      Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t θ0 q.val p := by
  change values (filledForcingMultiplier hd0 hd hα1 t) p*
    filledPhysicalPeriodizedForcing t θ0 q.val p=_
  rw [filledForcingMultiplier_values]
  by_cases hp : p.1.val≤t.val+8
  · rw [min_eq_left hp]
  · rw [filledPhysicalPeriodizedForcing_zero_far hd0 hd t θ0 q.val q.property p
      (le_of_lt (lt_of_not_ge hp))]
    simp


theorem filledPeriodizedForcing_eq_CLM (q : CompactFourSource α)
    (G : Source (FilledCylinder (filledDoublingA d)) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t θ0 q.val p) :
    G=filledPeriodizedForcingCLM (δ := δ) hd0 hd hα1 t θ0 q := by
  apply source_ext
  intro p
  exact (hG p).trans (filledPeriodizedForcingCLM_values hd0 hd hα1 t θ0 q p).symm

end
end Steklov.Realization.Analytic
