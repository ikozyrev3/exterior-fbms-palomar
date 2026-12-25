module

public import SteklovLean.Realization.Analytic.FilledCylinderCompleteKernel

@[expose] public section

/-! Robin uniqueness requires only the ordinary interior coordinate PDE.
The endpoint equation follows from continuity of the actual jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledC2HolderJet_equation_to_closed {a : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α)
    (heq : ∀ p : FilledCylinder a, a<p.1.val →
      values (U.val 3) p+values (U.val 5) p+2*neckPotential p.1.val*values (U.val 0) p=0) :
    ∀ p : FilledCylinder a,
      values (U.val 3) p+values (U.val 5) p+2*neckPotential p.1.val*values (U.val 0) p=0 := by
  intro p
  have hp : Continuous neckPotential := continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_neckPotential t).continuousAt)
  let F : ℝ → ℝ := fun s => values (U.val 3) (halfLineRetraction a s,p.2)+
    values (U.val 5) (halfLineRetraction a s,p.2)+
    2*neckPotential s*values (U.val 0) (halfLineRetraction a s,p.2)
  have hc : Continuous F :=
    ((continuous_filledSourceRadialExtension (U.val 3) p.2).add
      (continuous_filledSourceRadialExtension (U.val 5) p.2)).add
      ((continuous_const.mul hp).mul (continuous_filledSourceRadialExtension (U.val 0) p.2))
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

theorem filledC2HolderJet_interior_robin_value_zero {a c d : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, a<p.1.val →
      values (U.val 3) p+values (U.val 5) p+2*neckPotential p.1.val*values (U.val 0) p=0)
    (hrobin : ∀ θ, values (U.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*values (U.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=0) :
    ∀ p : FilledCylinder a, values (U.val 0) p=0 :=
  filledC2HolderJet_homogeneous_robin_value_zero U hc hd hd0 hw hcritical
    (filledC2HolderJet_equation_to_closed U heq) hrobin

theorem filledC2HolderJet_interior_robin_values_eq {a c d : ℝ} {α : ℝ≥0}
    (U V : FilledC2HolderJet a α) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, a<p.1.val →
      values (U.val 3) p+values (U.val 5) p+2*neckPotential p.1.val*values (U.val 0) p=
      values (V.val 3) p+values (V.val 5) p+2*neckPotential p.1.val*values (V.val 0) p)
    (hrobin : ∀ θ, values (U.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*values (U.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=
      values (V.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*values (V.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) :
    ∀ p : FilledCylinder a, values (U.val 0) p=values (V.val 0) p := by
  have hz := filledC2HolderJet_interior_robin_value_zero (U-V) hc hd hd0 hw hcritical
    (by
      intro p ht
      change (values (U.val 3) p-values (V.val 3) p)+(values (U.val 5) p-values (V.val 5) p)+
        2*neckPotential p.1.val*(values (U.val 0) p-values (V.val 0) p)=0
      nlinarith only [heq p ht])
    (by
      intro θ
      change (values (U.val 1) _-values (V.val 1) _)-c*(values (U.val 0) _-values (V.val 0) _)=0
      nlinarith only [hrobin θ])
  intro p
  exact sub_eq_zero.mp (hz p)
end Steklov.Realization.Analytic
