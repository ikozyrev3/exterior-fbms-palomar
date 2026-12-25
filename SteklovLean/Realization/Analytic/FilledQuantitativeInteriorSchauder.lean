module

public import SteklovLean.Realization.Analytic.FilledInteriorLocalizationEstimate
public import SteklovLean.Realization.Analytic.FilledNestedBoundarySchauder
public import SteklovLean.Realization.Analytic.FilledQuantitativeNestedCommutator

@[expose] public section

/-! Scale-explicit local interior Schauder estimate without a boundary hypothesis on U. The only unspecified
constant depends on alpha, and is chosen before both cutoff scales. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledNested_interior_quantitative_schauder {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    ∃ D : ℝ, 0<D ∧ ∀ {a A k ρ κ l r L R δ : ℝ}
      (hk : 1≤k) (hρ : 0<ρ) (hρ1 : ρ≤1)
      (hκ : 0≤κ) (hlr : l≤r) (hLR : L≤R)
      (ha : a<l) (hcutgap : 2<k*(l-a)) (hLl : L≤l) (hrR : r≤R)
      (hgapL : 2<k*(l-L)) (hgapR : 2<k*(R-r)) (hδ : 0<δ) (hgap : 2<κ*δ)
      (U : FilledC2HolderJet a α),
      0≤A →
      (∀ p : FilledCylinder a, p.1.val∈Icc (L-δ) (R+δ) → |values (U.val 0) p|≤A) →
      ‖filledC2JetProduct (filledIntervalCutoffJet hα1.le (le_trans (by norm_num) hk) hlr) U‖≤
        (192*D*k^3*filledIntervalCutoffProfileBound*ρ^(1-(α : ℝ)))*
          ‖filledC2JetProduct (filledIntervalCutoffJet hα1.le hκ hLR) U‖+
        D*(‖filledIntervalLocalizedJacobiSource hα1.le (le_trans (by norm_num) hk) hlr U‖+
          (1+240*k^3*filledIntervalCutoffProfileBound/ρ^2)*A) := by
  obtain ⟨D,hD,hbound⟩ := filledJacobiNeumann_schauder_norm_bound hα hα1
  refine ⟨D,hD,?_⟩
  intro a A k ρ κ l r L R δ hk hρ hρ1 hκ hlr hLR ha hcutgap hLl hrR hgapL hgapR hδ hgap U hA hv
  have hk0 : 0≤k := le_trans (by norm_num) hk
  let χ : FilledC2HolderJet a α := filledIntervalCutoffJet hα1.le hk0 hlr
  let η : FilledC2HolderJet a α := filledIntervalCutoffJet hα1.le hκ hLR
  let V := filledC2JetProduct η U
  let W := filledC2JetProduct χ U
  have hvV : ∀ p, |values (V.val 0) p|≤A :=
    filledIntervalCutoff_product_local_value_bound hα1.le hκ hLR hδ hgap U hA hv
  have hnested : filledC2JetProduct χ V=W :=
    filledNestedIntervalCutoff_product_eq hα1.le hk0 hκ hlr hLR hLl hrR hgapL hgapR U
  have hvW : ∀ p, |values (W.val 0) p|≤A := by
    rw [← hnested]
    exact filledIntervalCutoff_product_value_bound hα1.le hk0 hlr V hvV
  have hBW : ∀ θ, filledJetRobinValue 0 W θ=0 := by
    intro θ
    have hp : 2 < |k*(a-l)| := by
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk0 (by linarith : a-l≤0))]
      nlinarith only [hcutgap]
    have hzero := filledIntervalCutoffJet_zero_left hα1.le hk0 hlr
      ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ) ha hp
    change filledJetRobinValue 0 (filledC2JetProduct χ U) θ=0
    rw [filledJetRobin_product_identity]
    change values (χ.val 0) _ * _+values (χ.val 1) _ * _=0
    rw [hzero 0,hzero 1,zero_mul,zero_mul,zero_add]
  have hW := hbound W hBW hA hvW
  have hJ : ‖filledJetJacobiSource hα1.le W‖≤
      ‖filledIntervalLocalizedJacobiSource hα1.le hk0 hlr U‖+‖filledJetJacobiCommutator χ U‖ := by
    change ‖filledJetJacobiSource hα1.le (filledC2JetProduct χ U)‖≤_
    rw [filledJetJacobi_product_identity]
    exact norm_add_le _ _
  have hsmall := filledNestedIntervalCutoff_commutator_quantitative hα1.le hk hρ hρ1
    hκ hlr hLR hLl hrR hgapL hgapR hδ hgap U hA hv
  calc
    ‖W‖≤D*(‖filledJetJacobiSource hα1.le W‖+A) := hW
    _ ≤ D*(‖filledIntervalLocalizedJacobiSource hα1.le hk0 hlr U‖+
        ‖filledJetJacobiCommutator χ U‖+A) :=
      mul_le_mul_of_nonneg_left (add_le_add hJ le_rfl) hD.le
    _ ≤ D*(‖filledIntervalLocalizedJacobiSource hα1.le hk0 hlr U‖+
        ((192*k^3*filledIntervalCutoffProfileBound*ρ^(1-(α : ℝ)))*‖V‖+
          (240*k^3*filledIntervalCutoffProfileBound/ρ^2)*A)+A) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hsmall) le_rfl) hD.le
    _ = _ := by ring

end Steklov.Realization.Analytic
