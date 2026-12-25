module

public import SteklovLean.Realization.Analytic.FilledClassicalInteriorUniqueness
public import SteklovLean.Realization.Analytic.FilledCylinderCompleteInverse

@[expose] public section

/-! The constructed filled inverse is unique among arbitrary bounded
classical solutions, with no global derivative or weighted Holder bound
assumed of a competing solution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem filledClassical_bounded_solution_eq_weighted {a c d δ C M : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (U : FilledC2HolderJet a α) (F : FilledClassicalField a) (q : FilledCylinder a → ℝ)
    (hbound : ∀ p, |F.value p|≤M)
    (hF : ∀ p, a<p.1.val → F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=q p)
    (hU : ∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=q p)
    (hRF : ∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)-
      c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)=0)
    (hRU : ∀ θ, filledWeightedEndRobin c δ C U θ=0) :
    ∀ p, F.value p=filledWeightedEndValue δ C U p := by
  let E := filledCylinderEndC2Jet hα1 ha hδ hδ1 C U
  apply filledClassicalField_interior_robin_values_eq F (filledClassicalFieldOfJet E)
    hbound (fun p => abs_values_le_norm (E.val 0) p) hc hd hd0 hw hcritical
  · intro p hp
    change F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=
      values (E.val 3) p+values (E.val 5) p+2*neckPotential p.1.val*values (E.val 0) p
    rw [filledCylinderEndC2Jet_jacobi]
    exact (hF p hp).trans (hU p hp).symm
  · intro θ
    change F.radial _-c*F.value _=values (E.val 1) _-c*values (E.val 0) _
    rw [filledCylinderEndC2Jet_robin,hRF,hRU]


theorem exists_filledCylinder_bounded_classical_inverse {a c d δ : ℝ} {α : ℝ≥0}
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
      (∀ (F : FilledClassicalField a) (M : ℝ), (∀ p, |F.value p|≤M) →
        (∀ p, a<p.1.val → F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=
          Real.exp (-δ*p.1.val)*values f p) →
        (∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)-
          c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)=0) →
        ∀ p, F.value p=filledWeightedEndValue δ C U p) := by
  obtain ⟨C,U,hv,hP,hR,hn,hclassic,_⟩ := exists_filledCylinder_complete_inverse
    hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f
  refine ⟨C,U,hv,hP,hR,hn,hclassic,?_⟩
  intro F M hbound hF hRF
  exact filledClassical_bounded_solution_eq_weighted hα1.le ha hδ.le hδ1.le
    hc hd hd0 hw hcritical U F (fun p => Real.exp (-δ*p.1.val)*values f p) hbound hF hP hRF hR
end Steklov.Realization.Analytic
