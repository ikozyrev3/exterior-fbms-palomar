module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalLogWeight
public import SteklovLean.Realization.Analytic.FilledPeriodizedExponentialSource
public import SteklovLean.Realization.Analytic.FilledPeriodizedHolderSource
public import SteklovLean.Realization.Analytic.Holder.CompactHeightMultiplier

@[expose] public section

/-! Actual conversion of the native Omega-conjugated residual to the
unconjugated cylindrical inverse source, including lambda squared / Omega. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledNativeToCylinderFactor (d t : ℝ) : ℝ :=
  (filledDoublingScale d t)^2*Real.exp (filledDoublingGlobalLogWeight d t)

theorem filledNativeToCylinderFactor_eq {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t θ : ℝ) :
    filledNativeToCylinderFactor d t=(filledDoublingScale d t)^2/filledDoublingArticleOmega d (t,θ) := by
  rw [filledDoublingArticleOmega_eq_exp_globalLogWeight hd0 hd]
  simp only [filledNativeToCylinderFactor,Real.exp_neg,div_eq_mul_inv,inv_inv]

theorem contDiff_filledNativeToCylinderFactor {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    ContDiff ℝ 1 (filledNativeToCylinderFactor d) := by
  have hs : ContDiff ℝ 1 (filledDoublingScale d) := by unfold filledDoublingScale; fun_prop
  exact (hs.pow 2).mul (((contDiff_filledDoublingGlobalLogWeight hd0 hd).of_le (by simp)).exp)

theorem exists_filledPeriodizedCylinderForcingSource {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    ∃ G : Source (FilledCylinder (filledDoublingA d)) α,
      (∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t0 θ0 q p) ∧
      HasCompactSupport (fun p ↦ values G p) := by
  let H : ℝ→ℝ := fun t ↦ Real.exp (δ*t)*filledNativeToCylinderFactor d t
  have hH : ContDiff ℝ 1 H := by
    exact (contDiff_const.mul contDiff_id).exp.mul (contDiff_filledNativeToCylinderFactor hd0 hd)
  obtain ⟨w,hw⟩ := exists_compactHeightMultiplier hα1 H hH
    (show filledDoublingA d≤t0.val+8 by have ht : filledDoublingA d≤t0.val := t0.property; linarith)
    (filledCylinderRadialHeight _) (filledCylinderRadialHeight_lipschitz _)
    (fun p ↦ p.1.property)
  let F := filledPeriodizedHolderSource hd0 hd t0 θ0 q hq
  refine ⟨sourceProduct w F,?_,?_⟩
  · intro p
    rw [sourceProduct_values,hw,values_filledPeriodizedHolderSource]
    by_cases hp : p.1.val≤t0.val+8
    · rw [show min (filledCylinderRadialHeight (filledDoublingA d) p) (t0.val+8)=p.1.val from min_eq_left hp]
    · rw [filledPhysicalPeriodizedForcing_zero_far hd0 hd t0 θ0 q hq p (le_of_lt (lt_of_not_ge hp))]
      simp
  · change HasCompactSupport (fun p ↦ values w p*values F p)
    exact (hasCompactSupport_filledPeriodizedHolderSource hd0 hd t0 θ0 q hq).mul_left

end Steklov.Realization.Analytic
