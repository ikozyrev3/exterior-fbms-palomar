module

public import SteklovLean.Realization.Analytic.FilledClassicalInteriorUniqueness
public import SteklovLean.Realization.Analytic.FilledHigherPositiveUniqueness

@[expose] public section

/-! Bounded classical Robin uniqueness for every c>0 and nonzero critical
parameter, with no compact-c or globally bounded derivative hypothesis. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_b5794948_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {a : ℝ} (F : FilledClassicalField a)
theorem positive_moment_bound {M : ℝ} (hbound : ∀ p, |F.value p|≤M)
    (sine : Bool) (n : ℤ) (t : ℝ) :
    |filledClassicalRadialMoment F.value sine n t|≤M := by
  have hM : 0≤M := (abs_nonneg (F.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),0))).trans (hbound _)
  apply (norm_continuous_angularMoment_le
    (filledClassicalSlice F.value (halfLineRetraction a t)) sine n).trans
  exact (ContinuousMap.norm_le _ hM).mpr (fun θ => hbound _)

theorem filledClassicalField_positive_homogeneous_robin_value_zero {c d M : ℝ}
    (hbound : ∀ p, |F.value p|≤M)
    (hc : 0<c) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, F.radial2 p+F.angular2 p+
      2*neckPotential p.1.val*F.value p=0)
    (hrobin : ∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=0) :
    ∀ p : FilledCylinder a, F.value p=0 := by
  have hF (sine : Bool) (n : ℤ) :=
    hasDerivWithinAt_filledClassicalRadialMoment F.value F.radial (fun t ht θ => F.radial_deriv ⟨t,ht⟩ θ) sine n
  have hG (sine : Bool) (n : ℤ) :=
    hasDerivWithinAt_filledClassicalRadialMoment F.radial F.radial2 (fun t ht θ => F.radial2_deriv ⟨t,ht⟩ θ) sine n
  have hm (sine : Bool) (n : ℕ) :
      ∀ t : ℝ, a≤t → filledClassicalRadialMoment F.value sine (n : ℤ) t=0 := by
    rcases n with _|n
    · apply filledZero_homogeneous_robin_unique (d := d) hd0 hw hcritical (hF sine 0) (hG sine 0)
      · intro t ht
        have h := filledClassicalField_homogeneous_moment_equation F heq sine 0 t ht
        norm_num only [Int.cast_zero,zero_pow (by norm_num : (2 : ℕ)≠0),zero_sub] at h
        linarith
      · exact filledClassicalField_robin_moment F hrobin sine 0
      · intro t ht; exact positive_moment_bound F hbound sine 0 t
    · rcases n with _|n
      · apply filledFirst_homogeneous_robin_unique (by linarith : 0<c) hw (hF sine 1) (hG sine 1)
        · intro t ht
          simpa only [Int.cast_one,one_pow] using filledClassicalField_homogeneous_moment_equation F heq sine 1 t ht
        · exact filledClassicalField_robin_moment F hrobin sine 1
        · intro t ht; exact positive_moment_bound F hbound sine 1 t
      · apply filledHigher_positive_homogeneous_robin_unique (k := ((n+2 : ℕ) : ℝ)) (by exact_mod_cast (show 2≤n+2 by omega)) hc hw hcritical
          (hF sine (n+2)) (hG sine (n+2))
        · intro t ht
          exact_mod_cast filledClassicalField_homogeneous_moment_equation F heq sine (n+2) t ht
        · exact filledClassicalField_robin_moment F hrobin sine (n+2)
        · intro t ht; exact positive_moment_bound F hbound sine (n+2) t
  intro p
  have hs := circleReal_eq_zero_of_angularMoments (2*Real.pi)
    (filledClassicalSlice F.value p.1) (by
      intro sine n
      have h := hm sine n p.1.val p.1.property
      have he : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
      simpa only [filledClassicalRadialMoment,he] using h)
  exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F p.2) hs
end
theorem filledClassicalField_positive_interior_robin_value_zero {a c d M : ℝ}
    (U : FilledClassicalField a) (hbound : ∀ p, |U.value p|≤M) (hc : 0<c) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, a<p.1.val →
      U.radial2 p+U.angular2 p+2*neckPotential p.1.val*U.value p=0)
    (hrobin : ∀ θ, U.radial ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*U.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=0) :
    ∀ p : FilledCylinder a, U.value p=0 :=
  filledClassicalField_positive_homogeneous_robin_value_zero U hbound hc hd0 hw hcritical
    (filledClassicalField_equation_to_closed U heq) hrobin

theorem filledClassicalField_positive_interior_robin_values_eq {a c d M N : ℝ}
    (U V : FilledClassicalField a)
    (hU : ∀ p, |U.value p|≤M) (hV : ∀ p, |V.value p|≤N) (hc : 0<c) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, a<p.1.val →
      U.radial2 p+U.angular2 p+2*neckPotential p.1.val*U.value p=
      V.radial2 p+V.angular2 p+2*neckPotential p.1.val*V.value p)
    (hrobin : ∀ θ, U.radial ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*U.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=
      V.radial ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*V.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) :
    ∀ p : FilledCylinder a, U.value p=V.value p := by
  have hz := filledClassicalField_positive_interior_robin_value_zero (filledClassicalFieldSub U V)
    (fun p => (abs_sub _ _).trans (add_le_add (hU p) (hV p))) hc hd0 hw hcritical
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
