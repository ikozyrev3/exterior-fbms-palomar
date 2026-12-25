module

public import SteklovLean.Realization.Analytic.FilledCutoffLocalValueBound
public import SteklovLean.Realization.Analytic.FilledNestedIntervalCutoff
public import SteklovLean.Realization.Analytic.FilledQuantitativeInterpolation

@[expose] public section

/-! Explicit width/scale dependence of the genuinely local commutator
estimate, without an existential interpolation constant. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledNestedIntervalCutoff_commutator_quantitative {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) {k ρ : ℝ} (hk : 1≤k) (hρ : 0<ρ) (hρ1 : ρ≤1)
    {a A κ l r L R δ : ℝ} (hκ : 0≤κ) (hlr : l≤r) (hLR : L≤R)
    (hLl : L≤l) (hrR : r≤R) (hgapL : 2<k*(l-L)) (hgapR : 2<k*(R-r))
    (hδ : 0<δ) (hgap : 2<κ*δ) (U : FilledC2HolderJet a α)
    (hA : 0≤A)
    (hv : ∀ p : FilledCylinder a, p.1.val∈Icc (L-δ) (R+δ) → |values (U.val 0) p|≤A) :
    ‖filledJetJacobiCommutator
      (filledIntervalCutoffJet hα1 (le_trans (by norm_num) hk) hlr) U‖≤
      (192*k^3*filledIntervalCutoffProfileBound*ρ^(1-(α : ℝ)))*
        ‖filledC2JetProduct (filledIntervalCutoffJet hα1 hκ hLR) U‖+
      (240*k^3*filledIntervalCutoffProfileBound/ρ^2)*A := by
  have hk0 : 0≤k := le_trans (by norm_num) hk
  have hM : 0≤2*k^3*filledIntervalCutoffProfileBound :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hk0 3))
      ((by norm_num : (0 : ℝ)≤1).trans filledIntervalCutoffProfileBound_one_le)
  have he := filledJetJacobiCommutator_quantitative_interpolation hα1 hρ hρ1 hM
    (filledIntervalCutoffJet hα1 hk0 hlr)
    (filledC2JetProduct (filledIntervalCutoffJet hα1 hκ hLR) U)
    (norm_filledIntervalCutoffJet_le_cubic hα1 hk hlr) hA
    (filledIntervalCutoff_product_local_value_bound hα1 hκ hLR hδ hgap U hA hv)
  rw [filledNestedIntervalCutoff_commutator_eq hα1 hk0 hκ hlr hLR hLl hrR hgapL hgapR U] at he
  exact he.trans_eq (by ring)

end Steklov.Realization.Analytic
