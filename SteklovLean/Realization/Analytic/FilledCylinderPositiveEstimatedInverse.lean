module

public import SteklovLean.Realization.Analytic.FilledClassicalPositiveBoundedAdapter
public import SteklovLean.Realization.Analytic.FilledCylinderCompleteInverse
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveCandidateJetEquation
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveCompleteC2Estimate

@[expose] public section

/-! Explicit full-source bound for the actual filled inverse at every
positive c, with arbitrary bounded classical comparison. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem filledCylinderPositiveCompleteC2Constant_nonneg (a c : ℝ) (α : ℝ≥0) {δ : ℝ}
    (hc : 0<c) (hδ : 0<δ) (hδ1 : δ<1) :
    0≤filledCylinderPositiveCompleteC2Constant a c α δ := by
  unfold filledCylinderPositiveCompleteC2Constant
  positivity [filledFirstPositiveSizeConstant_nonneg hc hδ1]

theorem exists_filledCylinder_positive_estimated_inverse {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c)
    (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α) :
    ∃ (C : ℝ) (U : FilledC2HolderJet a α),
      (∀ p, filledWeightedEndValue δ C U p=filledCylinderCandidate hα c d δ f p) ∧
      (∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p) ∧
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) ∧
      |C|+‖U‖≤filledCylinderPositiveCompleteC2Constant a c α δ*(1+|d|⁻¹)*‖f‖ ∧
      |C|+filledC2ClassicalSumNorm U≤12*filledCylinderPositiveCompleteC2Constant a c α δ*(1+|d|⁻¹)*
        (‖values f‖+(nnHolderNorm α (values f) : ℝ)) ∧
      (∀ (F : FilledClassicalField a) (M : ℝ), (∀ p, |F.value p|≤M) →
        (∀ p, a<p.1.val → F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=
          Real.exp (-δ*p.1.val)*values f p) →
        (∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)-
          c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)=0) →
        ∀ p, F.value p=filledWeightedEndValue δ C U p) := by
  obtain ⟨U,hU,hn⟩ := exists_filledCylinderCandidate_positive_complete_C2_bound
    hα hα1 hc hd0 ha hδ hδ1 hw hcritical f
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
    exact filledCylinderCandidateJet_equation_positive hα hα1.le hc hcritical hd0 ha hw hδ hδ1 f E hv p hp
  have hrobin : ∀ θ, filledWeightedEndRobin c δ C U θ=0 := by
    intro θ
    rw [← filledCylinderEndC2Jet_robin hα1.le ha hδ.le hδ1.le]
    exact filledCylinderCandidateJet_robin_positive hα hα1.le hc hcritical hd0 ha hw hδ hδ1 f E hv θ
  have hclassic : |C|+filledC2ClassicalSumNorm U≤
      12*filledCylinderPositiveCompleteC2Constant a c α δ*(1+|d|⁻¹)*
        (‖values f‖+(nnHolderNorm α (values f) : ℝ)) := by
    have hC : |C|+filledC2ClassicalSumNorm U≤12*(|C|+‖U‖) := by
      linarith only [filledC2ClassicalSumNorm_le_twelve U,abs_nonneg C]
    have hK : 0≤filledCylinderPositiveCompleteC2Constant a c α δ*(1+|d|⁻¹) :=
      mul_nonneg (filledCylinderPositiveCompleteC2Constant_nonneg a c α hc hδ hδ1) (by positivity)
    calc
      _ ≤ 12*(|C|+‖U‖) := hC
      _ ≤ 12*(filledCylinderPositiveCompleteC2Constant a c α δ*(1+|d|⁻¹)*‖f‖) :=
        mul_le_mul_of_nonneg_left hn (by norm_num)
      _ ≤ 12*(filledCylinderPositiveCompleteC2Constant a c α δ*(1+|d|⁻¹)*
          (‖values f‖+(nnHolderNorm α (values f) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_source_le_sum_nnHolderNorm f) hK) (by norm_num)
      _ = _ := by ring
  refine ⟨C,U,hv,heq,hrobin,hn,hclassic,?_⟩
  intro F M hbound hF hRF
  exact filledClassical_bounded_solution_eq_weighted_positive hα1.le ha hδ.le hδ1.le
    hc hd0 hw hcritical U F (fun p => Real.exp (-δ*p.1.val)*values f p) hbound hF heq hRF hrobin

end Steklov.Realization.Analytic
