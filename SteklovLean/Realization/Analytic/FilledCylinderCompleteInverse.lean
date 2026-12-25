module

public import SteklovLean.Realization.Analytic.FilledCylinderCandidateJetEquation
public import SteklovLean.Realization.Analytic.FilledCylinderCompleteC2Estimate
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedUniqueness

@[expose] public section

/-! The actual filled inverse in the complete weighted C2 Holder class:
existence, physical equation, Robin trace, uniform bound and uniqueness.
The larger merely bounded classical solution class needs a separate bridge. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def filledC2ClassicalSumNorm {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) : ℝ :=
  ∑ i : Fin 6, (‖values (U.val i)‖+(nnHolderNorm α (values (U.val i)) : ℝ))

theorem filledC2ClassicalSumNorm_le_twelve {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) :
    filledC2ClassicalSumNorm U≤12*‖U‖ := by
  have h : ∀ i : Fin 6, ‖values (U.val i)‖+(nnHolderNorm α (values (U.val i)) : ℝ)≤2*‖U‖ := by
    intro i
    exact (sum_nnHolderNorm_le_two_norm_source (U.val i)).trans
      (mul_le_mul_of_nonneg_left (norm_filledC2HolderJet_coordinate_le U i) (by norm_num))
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by norm_num; ring)


theorem filledCylinderCompleteC2Constant_nonneg (α : ℝ≥0) {δ : ℝ}
    (hδ : 0<δ) (hδ1 : δ<1) : 0≤filledCylinderCompleteC2Constant α δ := by
  unfold filledCylinderCompleteC2Constant
  positivity [filledFirstSizeConstant_nonneg hδ1]

theorem exists_filledCylinder_complete_inverse {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hc1 : c≤4/5)
    (hd : d≤1/2) (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α) :
    ∃ (C : ℝ) (U : FilledC2HolderJet a α),
      (∀ p, filledWeightedEndValue δ C U p=filledCylinderCandidate hα c d δ f p) ∧
      (∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p) ∧
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) ∧
      |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*‖f‖ ∧
      |C|+filledC2ClassicalSumNorm U≤12*filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖values f‖+(nnHolderNorm α (values f) : ℝ)) ∧
      (∀ (D : ℝ) (V : FilledC2HolderJet a α),
        (∀ p, a<p.1.val → filledWeightedEndJacobi δ D V p=Real.exp (-δ*p.1.val)*values f p) →
        (∀ θ, filledWeightedEndRobin c δ D V θ=0) →
        D=C ∧ ∀ p, values (V.val 0) p=values (U.val 0) p) := by
  obtain ⟨U,hU,hn⟩ := exists_filledCylinderCandidate_complete_C2_jet
    hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f
  let C := filledCylinderEndConstant hα c d δ f
  let E := filledCylinderEndC2Jet hα1.le ha hδ.le hδ1.le C U
  have hv : ∀ p, values (E.val 0) p=filledCylinderCandidate hα c d δ f p := by
    intro p
    rw [filledCylinderEndC2Jet_value,hU]
    have he : Real.exp (-δ*p.1.val)*Real.exp (δ*p.1.val)=1 := by
      rw [← Real.exp_add,show -δ*p.1.val+δ*p.1.val=0 by ring,Real.exp_zero]
    change C+Real.exp (-δ*p.1.val)*(Real.exp (δ*p.1.val)*(_-C))=_
    rw [← mul_assoc,he,one_mul]
    ring
  have heq : ∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p := by
    intro p hp
    rw [← filledCylinderEndC2Jet_jacobi hα1.le ha hδ.le hδ1.le]
    exact filledCylinderCandidateJet_equation hα hα1.le hc hd hd0 ha hw hδ hδ1 f E hv p hp
  have hrobin : ∀ θ, filledWeightedEndRobin c δ C U θ=0 := by
    intro θ
    rw [← filledCylinderEndC2Jet_robin hα1.le ha hδ.le hδ1.le]
    exact filledCylinderCandidateJet_robin hα hα1.le hc hd hd0 ha hw hδ hδ1 f E hv hcritical θ
  have hclassic : |C|+filledC2ClassicalSumNorm U≤
      12*filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖values f‖+(nnHolderNorm α (values f) : ℝ)) := by
    have hC : |C|+filledC2ClassicalSumNorm U≤12*(|C|+‖U‖) := by
      linarith only [filledC2ClassicalSumNorm_le_twelve U,abs_nonneg C]
    have hK : 0≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹) :=
      mul_nonneg (filledCylinderCompleteC2Constant_nonneg α hδ hδ1) (by positivity)
    calc
      _ ≤ 12*(|C|+‖U‖) := hC
      _ ≤ 12*(filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*‖f‖) :=
        mul_le_mul_of_nonneg_left hn (by norm_num)
      _ ≤ 12*(filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
          (‖values f‖+(nnHolderNorm α (values f) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_source_le_sum_nnHolderNorm f) hK) (by norm_num)
      _ = _ := by ring
  refine ⟨C,U,hv,heq,hrobin,hn,hclassic,?_⟩
  intro D V hV hRV
  apply filledWeightedEnd_robin_representation_unique hα1.le ha hδ hδ1.le V U hc hd hd0 hw hcritical
  · intro p hp; exact (hV p hp).trans (heq p hp).symm
  · intro θ; rw [hRV,hrobin]
end Steklov.Realization.Analytic
