module

public import SteklovLean.Realization.Analytic.FilledCylinderC2ValueExt
public import SteklovLean.Realization.Analytic.FilledIntervalCutoffJet
public import SteklovLean.Realization.Analytic.FilledJacobiLocalization

@[expose] public section

/-! Exact nested cutoff identities for genuine compatible jets. All
support/plateau hypotheses are explicit inequalities between radial cuts. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledIntervalCutoffJet_zero_off_outer {a k l r L R : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (hLl : L≤l) (hrR : r≤R)
    (hgapL : 2<k*(l-L)) (hgapR : 2<k*(R-r))
    (p : FilledCylinder a) (hp : p.1.val∉Icc L R) (i : Fin 6) :
    values ((filledIntervalCutoffJet hα1 hk hlr).val i) p=0 := by
  by_cases hL : L≤p.1.val
  · have hR : R<p.1.val := lt_of_not_ge (fun h => hp ⟨hL,h⟩)
    apply filledIntervalCutoffJet_zero_right hα1 hk hlr p (lt_of_le_of_lt hrR hR)
    rw [abs_of_nonneg (mul_nonneg hk (by linarith : 0≤p.1.val-r))]
    nlinarith only [hgapR,mul_nonneg hk (show 0≤p.1.val-R by linarith)]
  · have hL' : p.1.val<L := lt_of_not_ge hL
    apply filledIntervalCutoffJet_zero_left hα1 hk hlr p (lt_of_lt_of_le hL' hLl)
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk (by linarith : p.1.val-l≤0))]
    have hm := mul_nonneg hk (show 0≤L-p.1.val by linarith)
    nlinarith only [hgapL,hm]

theorem filledNestedIntervalCutoff_product_eq {a k κ l r L R : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hκ : 0≤κ) (hlr : l≤r) (hLR : L≤R)
    (hLl : L≤l) (hrR : r≤R) (hgapL : 2<k*(l-L)) (hgapR : 2<k*(R-r))
    (U : FilledC2HolderJet a α) :
    filledC2JetProduct (filledIntervalCutoffJet hα1 hk hlr)
      (filledC2JetProduct (filledIntervalCutoffJet hα1 hκ hLR) U)=
      filledC2JetProduct (filledIntervalCutoffJet hα1 hk hlr) U := by
  apply filledC2HolderJet_ext_value
  intro p
  change values ((filledIntervalCutoffJet hα1 hk hlr).val 0) p*
    values ((filledC2JetProduct (filledIntervalCutoffJet hα1 hκ hLR) U).val 0) p=
    values ((filledIntervalCutoffJet hα1 hk hlr).val 0) p*values (U.val 0) p
  by_cases hp : p.1.val∈Icc L R
  · rw [filledIntervalCutoffJet_product_plateau hα1 hκ hLR U p hp 0]
  · have hz := filledIntervalCutoffJet_zero_off_outer hα1 hk hlr hLl hrR hgapL hgapR p hp 0
    rw [hz,zero_mul,zero_mul]

theorem filledNestedIntervalCutoff_commutator_eq {a k κ l r L R : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hκ : 0≤κ) (hlr : l≤r) (hLR : L≤R)
    (hLl : L≤l) (hrR : r≤R) (hgapL : 2<k*(l-L)) (hgapR : 2<k*(R-r))
    (U : FilledC2HolderJet a α) :
    filledJetJacobiCommutator (filledIntervalCutoffJet hα1 hk hlr)
      (filledC2JetProduct (filledIntervalCutoffJet hα1 hκ hLR) U)=
      filledJetJacobiCommutator (filledIntervalCutoffJet hα1 hk hlr) U := by
  apply source_ext
  intro p
  by_cases hp : p.1.val∈Icc L R
  · have he := filledIntervalCutoffJet_product_plateau hα1 hκ hLR U p hp
    simp only [filledJetJacobiCommutator,filledSource_add_value,filledSource_smul_value,
      sourceProduct_values,he]
  · have hz := filledIntervalCutoffJet_zero_off_outer hα1 hk hlr hLl hrR hgapL hgapR p hp
    simp only [filledJetJacobiCommutator,filledSource_add_value,filledSource_smul_value,
      sourceProduct_values,hz]
    ring

end Steklov.Realization.Analytic
