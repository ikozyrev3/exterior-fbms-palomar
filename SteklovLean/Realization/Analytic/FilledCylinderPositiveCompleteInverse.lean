module

public import SteklovLean.Realization.Analytic.FilledClassicalPositiveBoundedAdapter
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveCandidateJetEquation
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedHigherFiniteC2Jet
public import SteklovLean.Realization.Analytic.FilledFirstPositiveCompleteC2Jet

@[expose] public section

/-! Actual complete weighted existence without an upper c restriction.
Uniform original-source norm bounds are retained separately on c<=4/5. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem exists_filledCylinderCandidate_positive_complete_C2_jet {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c)
    (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α) :
    ∃ U : FilledC2HolderJet a α,
      (∀ p, values (U.val 0) p=Real.exp (δ*p.1.val)*
        (filledCylinderCandidate hα c d δ f p-filledCylinderEndConstant hα c d δ f)) := by
  have hcabs : |c|≤1 := by
    rw [← hw]
    exact abs_zeroField_le a
  obtain ⟨Z,hZ,nZ⟩ := exists_filledCylinderZero_complete_C2_jet hd0 hcabs ha hδ
    (by linarith : δ≤2) hα hα1.le f
  obtain ⟨C,hC,nC⟩ := exists_filledCylinderFirst_positive_complete_C2_jet hα hα1.le hc ha hw hδ.le hδ1 f false
  obtain ⟨S,hS,nS⟩ := exists_filledCylinderFirst_positive_complete_C2_jet hα hα1.le hc ha hw hδ.le hδ1 f true
  let H := filledCylinderWeightedHigherFiniteC2Jet_positive hα hα1 hc hcritical ha hδ.le hδ1 hw f

  let U : FilledC2HolderJet a α := Z+C+S+H
  refine ⟨U,?_⟩
  intro p
  change values (Z.val 0) p+values (C.val 0) p+values (S.val 0) p+values (H.val 0) p=_
  rw [hZ,hC,hS]
  rw [filledCylinderCandidate_weighted_residual hα f p]
  rfl

theorem exists_filledCylinder_positive_bounded_classical_inverse {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c)
    (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α) :
    ∃ (C : ℝ) (U : FilledC2HolderJet a α),
      (∀ p, filledWeightedEndValue δ C U p=filledCylinderCandidate hα c d δ f p) ∧
      (∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p) ∧
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) ∧
      (∀ (F : FilledClassicalField a) (M : ℝ), (∀ p, |F.value p|≤M) →
        (∀ p, a<p.1.val → F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=
          Real.exp (-δ*p.1.val)*values f p) →
        (∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)-
          c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)=0) →
        ∀ p, F.value p=filledWeightedEndValue δ C U p) := by
  obtain ⟨U,hU⟩ := exists_filledCylinderCandidate_positive_complete_C2_jet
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
  refine ⟨C,U,hv,heq,hrobin,?_⟩
  intro F M hbound hF hRF
  exact filledClassical_bounded_solution_eq_weighted_positive hα1.le ha hδ.le hδ1.le
    hc hd0 hw hcritical U F (fun p => Real.exp (-δ*p.1.val)*values f p) hbound hF heq hRF hrobin

end Steklov.Realization.Analytic
