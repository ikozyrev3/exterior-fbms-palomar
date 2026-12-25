module

public import SteklovLean.Realization.Analytic.FilledClassicalBoundedInverse

@[expose] public section

/-! An ordinary bounded Holder weighted source, without an assumed
Source graph representative, feeds the actual filled inverse. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck

def filledClassicalHolderSource {a : ℝ} {α : ℝ≥0} (Q : FilledCylinder a →ᵇ ℝ)
    (hQ : MemHolder α Q) : FilledCylinderSource a α :=
  ofBounded Q (nnHolderNorm α Q : ℝ) (fun p z => by
    simpa only [Real.dist_eq] using! hQ.holderWith.dist_le p z)

theorem filledClassicalHolderSource_values {a : ℝ} {α : ℝ≥0}
    (Q : FilledCylinder a →ᵇ ℝ) (hQ : MemHolder α Q) (p : FilledCylinder a) :
    values (filledClassicalHolderSource Q hQ) p=Q p := rfl

theorem norm_filledClassicalHolderSource_le {a : ℝ} {α : ℝ≥0}
    (Q : FilledCylinder a →ᵇ ℝ) (hQ : MemHolder α Q) :
    ‖filledClassicalHolderSource Q hQ‖≤‖Q‖+(nnHolderNorm α Q : ℝ) :=
  norm_source_le_sum_nnHolderNorm _

theorem filledClassicalHolderSource_physical_values {a δ : ℝ} {α : ℝ≥0}
    (q : FilledCylinder a → ℝ) (Q : FilledCylinder a →ᵇ ℝ) (hQ : MemHolder α Q)
    (hweight : ∀ p, Q p=Real.exp (δ*p.1.val)*q p) (p : FilledCylinder a) :
    Real.exp (-δ*p.1.val)*values (filledClassicalHolderSource Q hQ) p=q p := by
  rw [filledClassicalHolderSource_values,hweight,← mul_assoc,← Real.exp_add,
    show -δ*p.1.val+δ*p.1.val=0 by ring,Real.exp_zero,one_mul]

theorem exists_filledCylinder_classical_Holder_inverse {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hc1 : c≤4/5)
    (hd : d≤1/2) (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (q : FilledCylinder a → ℝ) (Q : FilledCylinder a →ᵇ ℝ) (hQ : MemHolder α Q)
    (hweight : ∀ p, Q p=Real.exp (δ*p.1.val)*q p) :
    ∃ (C : ℝ) (U : FilledC2HolderJet a α),
      (∀ p, filledWeightedEndJacobi δ C U p=q p) ∧
      (∀ θ, filledWeightedEndRobin c δ C U θ=0) ∧
      |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ∧
      |C|+filledC2ClassicalSumNorm U≤12*filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖Q‖+(nnHolderNorm α Q : ℝ)) ∧
      (∀ (F : FilledClassicalField a) (M : ℝ), (∀ p, |F.value p|≤M) →
        (∀ p, a<p.1.val → F.radial2 p+F.angular2 p+2*neckPotential p.1.val*F.value p=q p) →
        (∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)-
          c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Set.Ici a),θ)=0) →
        ∀ p, F.value p=filledWeightedEndValue δ C U p) := by
  let f := filledClassicalHolderSource Q hQ
  obtain ⟨C,U,_,hP,hR,hn,hclassic,hunique⟩ := exists_filledCylinder_bounded_classical_inverse
    hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical f
  have hq : ∀ p, Real.exp (-δ*p.1.val)*values f p=q p :=
    filledClassicalHolderSource_physical_values q Q hQ hweight
  have hP' : ∀ p, a<p.1.val → filledWeightedEndJacobi δ C U p=q p := by
    intro p hp
    exact (hP p hp).trans (hq p)
  have hK : 0≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹) :=
    mul_nonneg (filledCylinderCompleteC2Constant_nonneg α hδ hδ1) (by positivity)
  have hn' := hn.trans (mul_le_mul_of_nonneg_left (norm_filledClassicalHolderSource_le Q hQ) hK)
  have hclassic' : |C|+filledC2ClassicalSumNorm U≤
      12*filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*(‖Q‖+(nnHolderNorm α Q : ℝ)) := hclassic
  have hphys : ∀ p, filledWeightedEndJacobi δ C U p=q p := by
    let E := filledCylinderEndC2Jet hα1.le ha hδ.le hδ1.le C U
    let F := filledClassicalFieldOfJet E
    -- Both sides are continuous on the closed end; the source is the
    -- actual inverse exponential weight of its bounded Holder datum.
    have hsource : Continuous q := by
      have h : q=fun p => Real.exp (-δ*p.1.val)*Q p := by
        funext p
        exact (hq p).symm
      rw [h]
      exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).mul Q.continuous
    intro p
    have hcP : Continuous (fun s : ℝ => F.radial2 (halfLineRetraction a s,p.2)+
        F.angular2 (halfLineRetraction a s,p.2)+
        2*neckPotential s*F.value (halfLineRetraction a s,p.2)) := by
      have hcPot : Continuous neckPotential := continuous_iff_continuousAt.mpr
        (fun t => (hasDerivAt_neckPotential t).continuousAt)
      exact ((F.radial2.continuous.comp ((halfLineRetraction a).continuous.prodMk continuous_const)).add
        (F.angular2.continuous.comp ((halfLineRetraction a).continuous.prodMk continuous_const))).add
        ((continuous_const.mul hcPot).mul (F.value.continuous.comp ((halfLineRetraction a).continuous.prodMk continuous_const)))
    have heq : Set.EqOn (fun s => F.radial2 (halfLineRetraction a s,p.2)+
        F.angular2 (halfLineRetraction a s,p.2)+2*neckPotential s*F.value (halfLineRetraction a s,p.2))
        (fun s => q (halfLineRetraction a s,p.2)) (Set.Ioi a) := by
      intro s hs
      change a<s at hs
      have h := hP' (halfLineRetraction a s,p.2) (by simpa only [halfLineRetraction_eq hs.le] using hs)
      rw [← filledCylinderEndC2Jet_jacobi hα1.le ha hδ.le hδ1.le] at h
      simpa only [F,E,filledClassicalFieldOfJet,ContinuousMap.coe_mk,halfLineRetraction_eq hs.le] using! h
    have hclosed := heq.closure hcP (hsource.comp ((halfLineRetraction a).continuous.prodMk continuous_const))
    rw [closure_Ioi] at hclosed
    have h := hclosed p.1.property
    have hr : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
    have h' : values (E.val 3) p+values (E.val 5) p+
        2*neckPotential p.1.val*values (E.val 0) p=q p := by
      simpa only [F,filledClassicalFieldOfJet,ContinuousMap.coe_mk,hr] using! h
    exact (filledCylinderEndC2Jet_jacobi hα1.le ha hδ.le hδ1.le C U p).symm.trans h'
  refine ⟨C,U,hphys,hR,hn',hclassic',?_⟩
  intro F M hbound hF hRF
  apply hunique F M hbound
  · intro p hp; exact (hF p hp).trans (hq p).symm
  · exact hRF
end Steklov.Realization.Analytic
