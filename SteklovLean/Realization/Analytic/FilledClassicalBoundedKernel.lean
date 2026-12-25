module

public import SteklovLean.Realization.Analytic.FilledClassicalField
public import SteklovLean.Realization.Analytic.FilledClassicalRadialMoments
public import SteklovLean.Realization.Analytic.FilledFirstUniqueness
public import SteklovLean.Realization.Analytic.FilledHigherUniqueness
public import SteklovLean.Realization.Analytic.Holder.CircleMomentExt
public import SteklovLean.Realization.Analytic.Holder.CircleParametricSynthesis
public import SteklovLean.Realization.Analytic.Holder.CircleWeakSecond
public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckHigherHeightLipschitz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Robin uniqueness for arbitrary bounded classical fields. Derivative
fields need only be continuous, with no global boundedness or Holder hypothesis. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_251ad4a2_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {a : ℝ} (F : FilledClassicalField a)

private theorem moment_bound {M : ℝ} (hbound : ∀ p, |F.value p|≤M)
    (sine : Bool) (n : ℤ) (t : ℝ) :
    |filledClassicalRadialMoment F.value sine n t|≤M := by
  have hM : 0≤M := (abs_nonneg (F.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),0))).trans (hbound _)
  apply (norm_continuous_angularMoment_le
    (filledClassicalSlice F.value (halfLineRetraction a t)) sine n).trans
  exact (ContinuousMap.norm_le _ hM).mpr (fun θ => hbound _)

theorem filledClassicalField_homogeneous_moment_equation
    (heq : ∀ p : FilledCylinder a, F.radial2 p+F.angular2 p+
      2*neckPotential p.1.val*F.value p=0)
    (sine : Bool) (n : ℤ) (t : ℝ) (ht : a≤t) :
    filledClassicalRadialMoment F.radial2 sine n t=
      ((n : ℝ)^2-2*neckPotential t)*filledClassicalRadialMoment F.value sine n t := by
  let T : Ici a := halfLineRetraction a t
  let V := filledClassicalSlice F.value T
  let RR := filledClassicalSlice F.radial2 T
  let AA := filledClassicalSlice F.angular2 T
  have hzero : RR+AA+(2*neckPotential t) • V=0 := by
    ext θ
    change F.radial2 (T,θ)+F.angular2 (T,θ)+
      2*neckPotential t*F.value (T,θ)=0
    have h := heq (T,θ)
    simpa only [T,halfLineRetraction_eq ht] using h
  have ha := angularMoment_second_coordinate_derivative V
    (filledClassicalSlice F.angular T) AA
    (F.angular_deriv T)
    (F.angular2_deriv T) sine n
  have hm := congrArg (continuousAngularMomentCLM sine n) hzero
  simp only [map_add,map_smul,map_zero,smul_eq_mul] at hm
  change angularMoment (2*Real.pi) RR sine n+angularMoment (2*Real.pi) AA sine n+
    (2*neckPotential t)*angularMoment (2*Real.pi) V sine n=0 at hm
  rw [ha] at hm
  change angularMoment (2*Real.pi) RR sine n=
    ((n : ℝ)^2-2*neckPotential t)*angularMoment (2*Real.pi) V sine n
  nlinarith only [hm]

theorem filledClassicalField_robin_moment {c : ℝ}
    (hrobin : ∀ θ, F.radial ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*F.value ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=0)
    (sine : Bool) (n : ℤ) :
    filledClassicalRadialMoment F.radial sine n a-
      c*filledClassicalRadialMoment F.value sine n a=0 := by
  have hs : filledClassicalSlice F.radial (halfLineRetraction a a)=
      c • filledClassicalSlice F.value (halfLineRetraction a a) := by
    ext θ
    have h := hrobin θ
    have he : halfLineRetraction a a=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) :=
      Subtype.ext (halfLineRetraction_eq le_rfl)
    change F.radial (halfLineRetraction a a,θ)=c*F.value (halfLineRetraction a a,θ)
    rw [he]
    exact sub_eq_zero.mp h
  have h := congrArg (continuousAngularMomentCLM sine n) hs
  simp only [map_smul,smul_eq_mul] at h
  exact sub_eq_zero.mpr h


theorem filledClassicalField_homogeneous_robin_value_zero {c d M : ℝ}
    (hbound : ∀ p, |F.value p|≤M)
    (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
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
      · intro t ht; exact moment_bound F hbound sine 0 t
    · rcases n with _|n
      · apply filledFirst_homogeneous_robin_unique (by linarith : 0<c) hw (hF sine 1) (hG sine 1)
        · intro t ht
          simpa only [Int.cast_one,one_pow] using filledClassicalField_homogeneous_moment_equation F heq sine 1 t ht
        · exact filledClassicalField_robin_moment F hrobin sine 1
        · intro t ht; exact moment_bound F hbound sine 1 t
      · apply filledHigher_homogeneous_robin_unique (k := ((n+2 : ℕ) : ℝ)) (by exact_mod_cast (show 2≤n+2 by omega)) hc hd hw hcritical
          (hF sine (n+2)) (hG sine (n+2))
        · intro t ht
          exact_mod_cast filledClassicalField_homogeneous_moment_equation F heq sine (n+2) t ht
        · exact filledClassicalField_robin_moment F hrobin sine (n+2)
        · intro t ht; exact moment_bound F hbound sine (n+2) t
  intro p
  have hs := circleReal_eq_zero_of_angularMoments (2*Real.pi)
    (filledClassicalSlice F.value p.1) (by
      intro sine n
      have h := hm sine n p.1.val p.1.property
      have he : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
      simpa only [filledClassicalRadialMoment,he] using h)
  exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F p.2) hs
end
end Steklov.Realization.Analytic
