module

public import SteklovLean.Realization.Analytic.FilledNestedIntervalCutoff

@[expose] public section

/-! All scheduled right hand sides depend on one fixed compact radial
localization, with an explicit common geometric norm bound. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledNestedIntervalCutoff_source_product_eq {a k κ l r L R : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hκ : 0≤κ) (hlr : l≤r) (hLR : L≤R)
    (hLl : L≤l) (hrR : r≤R) (hgapL : 2<k*(l-L)) (hgapR : 2<k*(R-r))
    (f : FilledCylinderSource a α) :
    sourceProduct ((filledIntervalCutoffJet hα1 hk hlr).val 0)
      (sourceProduct ((filledIntervalCutoffJet hα1 hκ hLR).val 0) f)=
      sourceProduct ((filledIntervalCutoffJet hα1 hk hlr).val 0) f := by
  apply source_ext
  intro p
  simp only [sourceProduct_values]
  by_cases hp : p.1.val∈Icc L R
  · have he := filledIntervalCutoffJet_plateau_coordinates hα1 hκ hLR p hp 0
    change values ((filledIntervalCutoffJet hα1 hκ hLR).val 0) p=1 at he
    rw [he,one_mul]
  · have he := filledIntervalCutoffJet_zero_off_outer hα1 hk hlr hLl hrR hgapL hgapR p hp 0
    rw [he,zero_mul,zero_mul]


end Steklov.Realization.Analytic
