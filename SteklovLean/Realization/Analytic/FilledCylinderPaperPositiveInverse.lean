module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveHolderRange

@[expose] public section

/-! Exact paper parameter adapter: t0=artanh(c), d=1-2*c^2.
Source: paper_exterior_realization.tex, lines 340-350 and 1499-1506.
Existence is global for 0<c<1. Uniform bounds use only the explicit
compact range; this does not assert a c-uniform estimate near c=0 or c=1. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck

theorem exists_paperFilled_classical_Holder_inverse {c δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hc1 : c<1)
    (hd0 : 1-2*c^2≠0) (hδ : 0<δ) (hδ1 : δ<1)
    (q : FilledCylinder (Real.artanh c) → ℝ)
    (Q : FilledCylinder (Real.artanh c) →ᵇ ℝ) (hQ : MemHolder α Q)
    (hweight : ∀ p, Q p=Real.exp (δ*p.1.val)*q p) :
    ∃ (C : ℝ) (U : FilledC2HolderJet (Real.artanh c) α),
      (∀ p, filledWeightedEndJacobi δ C U p=q p) ∧
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) ∧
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
  have hw : zeroField (Real.artanh c)=c := by
    exact Real.tanh_artanh ⟨by linarith, hc1⟩
  exact exists_filledCylinder_positive_classical_Holder_inverse hα hα1 hc hd0
    (Real.artanh_nonneg hc.le) hδ hδ1 hw rfl q Q hQ hweight

end Steklov.Realization.Analytic
