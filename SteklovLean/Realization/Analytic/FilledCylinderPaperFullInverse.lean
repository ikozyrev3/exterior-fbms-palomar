module

public import SteklovLean.Realization.Analytic.FilledCylinderC2ValueExt
public import SteklovLean.Realization.Analytic.FilledCylinderPaperEstimatedInverse
public import SteklovLean.Realization.Analytic.FilledCylinderPaperPositiveInverse

@[expose] public section

/-! Filled inverse in the exact article parameters: general existence and
source norm bound, uniform bounds on the used compact range, and arbitrary
bounded classical uniqueness, all for the same complete C2 solution. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck

theorem exists_paperFilled_full_classical_Holder_inverse {c δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hc1 : c<1)
    (hd0 : 1-2*c^2≠0) (hδ : 0<δ) (hδ1 : δ<1)
    (q : FilledCylinder (Real.artanh c) → ℝ)
    (Q : FilledCylinder (Real.artanh c) →ᵇ ℝ) (hQ : MemHolder α Q)
    (hweight : ∀ p, Q p=Real.exp (δ*p.1.val)*q p) :
    ∃ (C : ℝ) (U : FilledC2HolderJet (Real.artanh c) α),
      (∀ p, filledWeightedEndJacobi δ C U p=q p) ∧
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) ∧
      |C|+‖U‖≤filledCylinderPositiveCompleteC2Constant (Real.artanh c) c α δ*(1+|(1-2*c^2)|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ∧
      |C|+filledC2ClassicalSumNorm U≤12*filledCylinderPositiveCompleteC2Constant (Real.artanh c) c α δ*(1+|(1-2*c^2)|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ∧
      (1/2≤c → c≤4/5 →
          |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|(1-2*c^2)|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ∧
          |C|+filledC2ClassicalSumNorm U≤12*filledCylinderCompleteC2Constant α δ*(1+|(1-2*c^2)|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ) ∧
      (∀ (F : FilledClassicalField (Real.artanh c)) (M : ℝ), (∀ p, |F.value p|≤M) →
        (∀ p, (Real.artanh c)<p.1.val → F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=q p) →
        (∀ θ, F.radial ((⟨(Real.artanh c),(show (Real.artanh c)≤(Real.artanh c) from le_rfl)⟩ : Set.Ici (Real.artanh c)),θ)-
          c*F.value ((⟨(Real.artanh c),(show (Real.artanh c)≤(Real.artanh c) from le_rfl)⟩ : Set.Ici (Real.artanh c)),θ)=0) →
        ∀ p, F.value p=filledWeightedEndValue δ C U p) := by
  obtain ⟨C,U,hP,hR,hn,hclassic,hunique⟩ := exists_paperFilled_estimated_classical_Holder_inverse
    hα hα1 hc hc1 hd0 hδ hδ1 q Q hQ hweight
  have ha : 0≤Real.artanh c := Real.artanh_nonneg hc.le
  have hcompact : (1/2≤c → c≤4/5 →
          |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|(1-2*c^2)|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ∧
          |C|+filledC2ClassicalSumNorm U≤12*filledCylinderCompleteC2Constant α δ*(1+|(1-2*c^2)|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ) := by
    intro hc0 hcU
    obtain ⟨D,V,hPV,hRV,hN,_⟩ := exists_paperFilled_classical_Holder_inverse
      hα hα1 hc hc1 hd0 hδ hδ1 q Q hQ hweight
    have hNV := hN hc0 hcU
    let E := filledCylinderEndC2Jet hα1.le ha hδ.le hδ1.le D V
    let F := filledClassicalFieldOfJet E
    have hF : ∀ p, Real.artanh c<p.1.val →
        F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=q p := by
      intro p hp
      change values (E.val 3) p+values (E.val 5) p+2*neckPotential p.1.val*values (E.val 0) p=q p
      rw [filledCylinderEndC2Jet_jacobi]
      exact hPV p
    have hRF : ∀ θ, F.radial ((⟨Real.artanh c,(show Real.artanh c≤Real.artanh c from le_rfl)⟩ : Set.Ici (Real.artanh c)),θ)-
        c*F.value ((⟨Real.artanh c,(show Real.artanh c≤Real.artanh c from le_rfl)⟩ : Set.Ici (Real.artanh c)),θ)=0 := by
      intro θ
      change values (E.val 1) _-c*values (E.val 0) _=0
      rw [filledCylinderEndC2Jet_robin]
      exact hRV θ
    have hvalues := hunique F ‖E.val 0‖ (fun p => abs_values_le_norm (E.val 0) p) hF hRF
    have heq : ∀ p, filledWeightedEndValue δ D V p=filledWeightedEndValue δ C U p := by
      intro p
      have hEval : F.value p=filledWeightedEndValue δ D V p := by
        change values (E.val 0) p=_
        exact filledCylinderEndC2Jet_value hα1.le ha hδ.le hδ1.le D V p
      exact hEval.symm.trans (hvalues p)
    obtain ⟨hDC,hVU⟩ := filledWeightedEnd_representation_unique_complete hδ V U heq
    rw [hDC,hVU] at hNV
    exact hNV
  exact ⟨C,U,hP,hR,hn,hclassic,hcompact,hunique⟩

end Steklov.Realization.Analytic
