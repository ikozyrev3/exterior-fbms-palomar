module

public import SteklovLean.Realization.Analytic.FilledCylinderC2ValueExt
public import SteklovLean.Realization.Analytic.FilledCylinderCompleteInverse

@[expose] public section

/-! Unique complete weighted solution pair for the filled-cylinder source.
The choice is made from the proved PDE inverse, then full-jet uniqueness
is proved; linearity will follow from that uniqueness. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hc1 : c≤4/5)
    (hd : d≤1/2) (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)

def filledCylinderInversePair (f : FilledCylinderSource a α) : ℝ×FilledC2HolderJet a α :=
  let h := exists_filledCylinder_complete_inverse hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f
  (h.choose,h.choose_spec.choose)

local notation "S" => filledCylinderInversePair hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical

theorem filledCylinderInversePair_spec (f : FilledCylinderSource a α) :
    (∀ p, filledWeightedEndValue δ (S f).1 (S f).2 p=filledCylinderCandidate hα c d δ f p) ∧
    (∀ p, a<p.1.val → filledWeightedEndJacobi δ (S f).1 (S f).2 p=Real.exp (-δ*p.1.val)*values f p) ∧
    (∀ θ, filledWeightedEndRobin c δ (S f).1 (S f).2 θ=0) ∧
    |(S f).1|+‖(S f).2‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*‖f‖ ∧
    |(S f).1|+filledC2ClassicalSumNorm (S f).2≤12*filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values f‖+(nnHolderNorm α (values f) : ℝ)) ∧
    (∀ (C : ℝ) (U : FilledC2HolderJet a α),
      (∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p) →
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) → (C,U)=S f) := by
  let h := exists_filledCylinder_complete_inverse hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f
  have hs := h.choose_spec.choose_spec
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,?_⟩
  intro C U hU hRobin
  have hu := hs.2.2.2.2.2 C U hU hRobin
  exact Prod.ext hu.1 (filledC2HolderJet_ext_value _ _ hu.2)

theorem filledCylinderInversePair_norm_le (f : FilledCylinderSource a α) :
    ‖S f‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*‖f‖ := by
  have h := (filledCylinderInversePair_spec hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f).2.2.2.1
  change max ‖(S f).1‖ ‖(S f).2‖≤_
  rw [Real.norm_eq_abs]
  exact max_le ((le_add_of_nonneg_right (norm_nonneg (S f).2)).trans h)
    ((le_add_of_nonneg_left (abs_nonneg (S f).1)).trans h)

end
end Steklov.Realization.Analytic
