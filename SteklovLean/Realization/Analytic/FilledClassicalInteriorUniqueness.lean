module

public import SteklovLean.Realization.Analytic.FilledClassicalBoundedKernel

@[expose] public section

/-! Robin uniqueness requires only the ordinary interior coordinate PDE.
The endpoint equation follows from continuity of the actual jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem continuous_filledClassicalRadialExtension {a : ℝ}
    (q : C(FilledCylinder a,ℝ)) (θ : AddCircle (2*Real.pi)) :
    Continuous (fun s => q (halfLineRetraction a s,θ)) :=
  q.continuous.comp ((halfLineRetraction a).continuous.prodMk continuous_const)

theorem filledClassicalField_equation_to_closed {a : ℝ}
    (U : FilledClassicalField a)
    (heq : ∀ p : FilledCylinder a, a<p.1.val →
      U.radial2 p+U.angular2 p+2*neckPotential p.1.val*U.value p=0) :
    ∀ p : FilledCylinder a,
      U.radial2 p+U.angular2 p+2*neckPotential p.1.val*U.value p=0 := by
  intro p
  have hp : Continuous neckPotential := continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_neckPotential t).continuousAt)
  let F : ℝ → ℝ := fun s => U.radial2 (halfLineRetraction a s,p.2)+
    U.angular2 (halfLineRetraction a s,p.2)+
    2*neckPotential s*U.value (halfLineRetraction a s,p.2)
  have hc : Continuous F :=
    ((continuous_filledClassicalRadialExtension U.radial2 p.2).add
      (continuous_filledClassicalRadialExtension U.angular2 p.2)).add
      ((continuous_const.mul hp).mul (continuous_filledClassicalRadialExtension U.value p.2))
  have hz : EqOn F (fun _ => 0) (Ioi a) := by
    intro t ht
    change a<t at ht
    have h := heq (halfLineRetraction a t,p.2)
    simpa only [F,halfLineRetraction_eq ht.le] using h (by simpa only [halfLineRetraction_eq ht.le] using ht)
  have hclosed := hz.closure hc continuous_const
  rw [closure_Ioi] at hclosed
  have h := hclosed p.1.property
  have hr : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  simpa only [F,hr] using h

theorem filledClassicalField_interior_robin_value_zero {a c d M : ℝ}
    (U : FilledClassicalField a) (hbound : ∀ p, |U.value p|≤M) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, a<p.1.val →
      U.radial2 p+U.angular2 p+2*neckPotential p.1.val*U.value p=0)
    (hrobin : ∀ θ, U.radial ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*U.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=0) :
    ∀ p : FilledCylinder a, U.value p=0 :=
  filledClassicalField_homogeneous_robin_value_zero U hbound hc hd hd0 hw hcritical
    (filledClassicalField_equation_to_closed U heq) hrobin

theorem filledClassicalField_interior_robin_values_eq {a c d M N : ℝ}
    (U V : FilledClassicalField a)
    (hU : ∀ p, |U.value p|≤M) (hV : ∀ p, |V.value p|≤N) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, a<p.1.val →
      U.radial2 p+U.angular2 p+2*neckPotential p.1.val*U.value p=
      V.radial2 p+V.angular2 p+2*neckPotential p.1.val*V.value p)
    (hrobin : ∀ θ, U.radial ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*U.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=
      V.radial ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*V.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) :
    ∀ p : FilledCylinder a, U.value p=V.value p := by
  have hz := filledClassicalField_interior_robin_value_zero (filledClassicalFieldSub U V)
    (fun p => (abs_sub _ _).trans (add_le_add (hU p) (hV p))) hc hd hd0 hw hcritical
    (by
      intro p ht
      change (U.radial2 p-V.radial2 p)+(U.angular2 p-V.angular2 p)+
        2*neckPotential p.1.val*(U.value p-V.value p)=0
      nlinarith only [heq p ht])
    (by
      intro θ
      change (U.radial _-V.radial _)-c*(U.value _-V.value _)=0
      nlinarith only [hrobin θ])
  intro p
  exact sub_eq_zero.mp (hz p)
end Steklov.Realization.Analytic
