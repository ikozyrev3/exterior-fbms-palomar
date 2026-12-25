module

public import SteklovLean.Realization.Analytic.FilledCylinderInversePair
public import SteklovLean.Realization.Analytic.FilledWeightedEndLinearReadings

@[expose] public section

/-! A genuine bounded linear inverse, derived from unique classical
solvability in the complete weighted Holder class. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hc1 : c≤4/5)
    (hd : d≤1/2) (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
local notation "S" => filledCylinderInversePair hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical
local notation "spec" => filledCylinderInversePair_spec hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical

theorem filledCylinderInversePair_add (f g : FilledCylinderSource a α) : S (f+g)=S f+S g := by
  have hf := spec f
  have hg := spec g
  symm
  apply (spec (f+g)).2.2.2.2.2 ((S f).1+(S g).1) ((S f).2+(S g).2)
  · intro p hp
    rw [filledWeightedEndJacobi_add,hf.2.1 p hp,hg.2.1 p hp]
    change Real.exp (-δ*p.1.val)*values f p+Real.exp (-δ*p.1.val)*values g p=
      Real.exp (-δ*p.1.val)*(values f p+values g p)
    ring
  · intro θ
    rw [filledWeightedEndRobin_add,hf.2.2.1 θ,hg.2.2.1 θ,add_zero]

theorem filledCylinderInversePair_smul (s : ℝ) (f : FilledCylinderSource a α) : S (s • f)=s • S f := by
  have hf := spec f
  symm
  apply (spec (s • f)).2.2.2.2.2 (s*(S f).1) (s • (S f).2)
  · intro p hp
    rw [filledWeightedEndJacobi_smul,hf.2.1 p hp]
    change s*(Real.exp (-δ*p.1.val)*values f p)=Real.exp (-δ*p.1.val)*(s*values f p)
    ring
  · intro θ
    rw [filledWeightedEndRobin_smul,hf.2.2.1 θ,mul_zero]

def filledCylinderInverseLinearMap : FilledCylinderSource a α →ₗ[ℝ] ℝ×FilledC2HolderJet a α where
  toFun := S
  map_add' := filledCylinderInversePair_add hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical
  map_smul' := filledCylinderInversePair_smul hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical

def filledCylinderInverseCLM : FilledCylinderSource a α →L[ℝ] ℝ×FilledC2HolderJet a α :=
  (filledCylinderInverseLinearMap hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical).mkContinuous
    (filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹))
    (fun f => filledCylinderInversePair_norm_le hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)


theorem filledCylinderInverseCLM_spec (f : FilledCylinderSource a α) :
    (∀ p, filledWeightedEndValue δ ((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).1 ((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).2 p=filledCylinderCandidate hα c d δ f p) ∧
    (∀ p, a<p.1.val → filledWeightedEndJacobi δ ((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).1 ((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).2 p=Real.exp (-δ*p.1.val)*values f p) ∧
    (∀ θ, filledWeightedEndRobin c δ ((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).1 ((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).2 θ=0) ∧
    |((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).1|+‖((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).2‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*‖f‖ ∧
    |((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).1|+filledC2ClassicalSumNorm ((filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)).2≤12*filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values f‖+(nnHolderNorm α (values f) : ℝ)) ∧
    (∀ (C : ℝ) (U : FilledC2HolderJet a α),
      (∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p) →
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) → (C,U)=(filledCylinderInverseCLM hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f)) := by
  exact filledCylinderInversePair_spec hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f

end
end Steklov.Realization.Analytic
