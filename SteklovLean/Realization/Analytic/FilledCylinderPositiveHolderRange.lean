module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledClassicalPositiveHolderInverse

@[expose] public section

/-! Global positive-c existence and arbitrary bounded classical uniqueness,
with the proved uniform estimate on the parameter range used in the paper. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck

theorem exists_filledCylinder_positive_classical_Holder_inverse {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c)
    (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (q : FilledCylinder a → ℝ) (Q : FilledCylinder a →ᵇ ℝ) (hQ : MemHolder α Q)
    (hweight : ∀ p, Q p=Real.exp (δ*p.1.val)*q p) :
    ∃ (C : ℝ) (U : FilledC2HolderJet a α),
      (∀ p, filledWeightedEndJacobi δ C U p=q p) ∧
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) ∧
      (1/2≤c → c≤4/5 →
          |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ∧
          |C|+filledC2ClassicalSumNorm U≤12*filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ) ∧
      (∀ (F : FilledClassicalField a) (M : ℝ), (∀ p, |F.value p|≤M) →
        (∀ p, a<p.1.val → F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=q p) →
        (∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)-
          c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)=0) →
        ∀ p, F.value p=filledWeightedEndValue δ C U p) := by
  by_cases hcompact : 1/2≤c ∧ c≤4/5
  · have hd : d≤1/2 := by
      rw [hcritical]
      nlinarith [hcompact.1, sq_nonneg (c-1/2)]
    obtain ⟨C,U,hP,hR,hn,hclassic,hunique⟩ := exists_filledCylinder_classical_Holder_inverse
      hα hα1 hcompact.1 hcompact.2 hd hd0 ha hδ hδ1 hw hcritical q Q hQ hweight
    exact ⟨C,U,hP,hR,(fun _ _ => ⟨hn,hclassic⟩),hunique⟩
  · obtain ⟨C,U,hP,hR,hunique⟩ := exists_filledCylinder_positive_classical_Holder_exists
      hα hα1 hc hd0 ha hδ hδ1 hw hcritical q Q hQ hweight
    refine ⟨C,U,hP,hR,?_,hunique⟩
    intro hc0 hc1
    exact (hcompact ⟨hc0,hc1⟩).elim

end Steklov.Realization.Analytic
