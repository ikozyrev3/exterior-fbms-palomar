module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import SteklovLean.Realization.Analytic.FilledClassicalPositiveUniqueness
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedUniqueness

@[expose] public section

/-! Arbitrary bounded classical comparison for positive Robin parameter. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem filledClassical_bounded_solution_eq_weighted_positive {a c d δ C M : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hc : 0<c) (hd0 : d≠0) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (U : FilledC2HolderJet a α) (F : FilledClassicalField a) (q : FilledCylinder a → ℝ)
    (hbound : ∀ p, |F.value p|≤M)
    (hF : ∀ p, a<p.1.val → F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=q p)
    (hU : ∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=q p)
    (hRF : ∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)-
      c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)=0)
    (hRU : ∀ θ, filledWeightedEndRobin c δ C U θ=0) :
    ∀ p, F.value p=filledWeightedEndValue δ C U p := by
  let E := filledCylinderEndC2Jet hα1 ha hδ hδ1 C U
  apply filledClassicalField_positive_interior_robin_values_eq F (filledClassicalFieldOfJet E)
    hbound (fun p => abs_values_le_norm (E.val 0) p) hc hd0 hw hcritical
  · intro p hp
    change F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=
      values (E.val 3) p+values (E.val 5) p+2*neckPotential p.1.val*values (E.val 0) p
    rw [filledCylinderEndC2Jet_jacobi]
    exact (hF p hp).trans (hU p hp).symm
  · intro θ
    change F.radial _-c*F.value _=values (E.val 1) _-c*values (E.val 0) _
    rw [filledCylinderEndC2Jet_robin,hRF,hRU]


end Steklov.Realization.Analytic
