module

public import SteklovLean.Realization.Analytic.FilledCylinderInverseCLM
public import SteklovLean.Realization.Analytic.FilledPeriodizedCylinderForcing

@[expose] public section

/-! Exact geometric specialization and identification of every existing
periodized correction pair with the bounded linear filled inverse. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_ec265e85_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hδ : 0<δ) (hδ1 : δ<1)

def filledDoublingInverseCLM : FilledCylinderSource (filledDoublingA d) α →L[ℝ]
    ℝ×FilledC2HolderJet (filledDoublingA d) α :=
  filledCylinderInverseCLM hα hα1 (filledDoublingC_lower hd) (filledDoublingC_upper hd0.le)
    hd hd0.ne' (filledDoublingA_nonneg hd) hδ hδ1
    (zeroField_filledDoublingA hd0.le hd) (filledDoubling_critical_relation hd)

local notation "S" => filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1


theorem filledDoublingInverseCLM_spec (f : FilledCylinderSource (filledDoublingA d) α) :
    (∀ p, filledWeightedEndValue δ (S f).1 (S f).2 p=filledCylinderCandidate hα (filledDoublingC d) d δ f p) ∧
    (∀ p, filledDoublingA d<p.1.val → filledWeightedEndJacobi δ (S f).1 (S f).2 p=Real.exp (-δ*p.1.val)*values f p) ∧
    (∀ θ, filledWeightedEndRobin (filledDoublingC d) δ (S f).1 (S f).2 θ=0) ∧
    |(S f).1|+‖(S f).2‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*‖f‖ ∧
    |(S f).1|+filledC2ClassicalSumNorm (S f).2≤12*filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values f‖+(nnHolderNorm α (values f) : ℝ)) ∧
    (∀ (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α),
      (∀ p, filledDoublingA d<p.1.val → filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p) →
      (∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0) → (C,U)=S f) := by
  simpa only [filledDoublingInverseCLM] using
    filledCylinderInverseCLM_spec hα hα1 (filledDoublingC_lower hd) (filledDoublingC_upper hd0.le)
      hd hd0.ne' (filledDoublingA_nonneg hd) hδ hδ1
      (zeroField_filledDoublingA hd0.le hd) (filledDoubling_critical_relation hd) f

theorem filledPeriodizedCorrection_eq_filledDoublingInverseCLM
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (G : FilledCylinderSource (filledDoublingA d) α) (C : ℝ)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p)
    (hP : ∀ p, filledWeightedEndJacobi δ C U p=filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0) :
    (C,U)=S G := by
  apply (filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 G).2.2.2.2.2 C U _ hRobin
  intro p _
  rw [hP,hG]
  have he : Real.exp (-δ*p.1.val)*Real.exp (δ*p.1.val)=1 := by
    rw [← Real.exp_add]
    have hx : -δ*p.1.val+δ*p.1.val=0 := by ring
    rw [hx,Real.exp_zero]
  rw [← mul_assoc,← mul_assoc,he,one_mul]

end
end Steklov.Realization.Analytic
