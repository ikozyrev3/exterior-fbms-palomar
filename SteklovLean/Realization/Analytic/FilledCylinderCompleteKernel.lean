module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.FilledCylinderRadialMomentDerivative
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

/-! Bounded classical Robin kernel uniqueness on the entire closed end.
Modal equations are derived from the actual coordinate PDE and derivatives. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_80e38aed_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)

private theorem moment_bound (sine : Bool) (n : ℤ) (t : ℝ) :
    |filledSourceRadialMoment (U.val 0) sine n t|≤‖U.val 0‖ := by
  apply (norm_continuous_angularMoment_le
    (filledSourceAngularSliceCLM α (halfLineRetraction a t) (U.val 0)) sine n).trans
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    (fun θ => abs_values_le_norm (U.val 0) (halfLineRetraction a t,θ))

theorem filledC2HolderJet_homogeneous_moment_equation
    (heq : ∀ p : FilledCylinder a, values (U.val 3) p+values (U.val 5) p+
      2*neckPotential p.1.val*values (U.val 0) p=0)
    (sine : Bool) (n : ℤ) (t : ℝ) (ht : a≤t) :
    filledSourceRadialMoment (U.val 3) sine n t=
      ((n : ℝ)^2-2*neckPotential t)*filledSourceRadialMoment (U.val 0) sine n t := by
  let T : Ici a := halfLineRetraction a t
  let V := filledSourceAngularSliceCLM α T (U.val 0)
  let RR := filledSourceAngularSliceCLM α T (U.val 3)
  let AA := filledSourceAngularSliceCLM α T (U.val 5)
  have hzero : RR+AA+(2*neckPotential t) • V=0 := by
    ext θ
    change values (U.val 3) (T,θ)+values (U.val 5) (T,θ)+
      2*neckPotential t*values (U.val 0) (T,θ)=0
    have h := heq (T,θ)
    simpa only [T,halfLineRetraction_eq ht] using h
  have ha := angularMoment_second_coordinate_derivative V
    (filledSourceAngularSliceCLM α T (U.val 2)) AA
    (filledC2HolderJet_angular_derivative U 0 T)
    (filledC2HolderJet_angular_derivative U 2 T) sine n
  have hm := congrArg (continuousAngularMomentCLM sine n) hzero
  simp only [map_add,map_smul,map_zero,smul_eq_mul] at hm
  change angularMoment (2*Real.pi) RR sine n+angularMoment (2*Real.pi) AA sine n+
    (2*neckPotential t)*angularMoment (2*Real.pi) V sine n=0 at hm
  rw [ha] at hm
  change angularMoment (2*Real.pi) RR sine n=
    ((n : ℝ)^2-2*neckPotential t)*angularMoment (2*Real.pi) V sine n
  nlinarith only [hm]

theorem filledC2HolderJet_robin_moment {c : ℝ}
    (hrobin : ∀ θ, values (U.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*values (U.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=0)
    (sine : Bool) (n : ℤ) :
    filledSourceRadialMoment (U.val 1) sine n a-
      c*filledSourceRadialMoment (U.val 0) sine n a=0 := by
  have hs : filledSourceAngularSliceCLM α (halfLineRetraction a a) (U.val 1)=
      c • filledSourceAngularSliceCLM α (halfLineRetraction a a) (U.val 0) := by
    ext θ
    have h := hrobin θ
    have he : halfLineRetraction a a=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) :=
      Subtype.ext (halfLineRetraction_eq le_rfl)
    change values (U.val 1) (halfLineRetraction a a,θ)=c*values (U.val 0) (halfLineRetraction a a,θ)
    rw [he]
    exact sub_eq_zero.mp h
  have h := congrArg (continuousAngularMomentCLM sine n) hs
  simp only [map_smul,smul_eq_mul] at h
  exact sub_eq_zero.mpr h


theorem filledC2HolderJet_homogeneous_robin_value_zero {c d : ℝ}
    (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, values (U.val 3) p+values (U.val 5) p+
      2*neckPotential p.1.val*values (U.val 0) p=0)
    (hrobin : ∀ θ, values (U.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*values (U.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=0) :
    ∀ p : FilledCylinder a, values (U.val 0) p=0 := by
  have hcompat := (mem_filledC2JetSubmodule_iff U.val).mp U.property
  have hF (sine : Bool) (n : ℤ) :=
    hasDerivWithinAt_filledSourceRadialMoment (U.val 0) (U.val 1) hcompat.1 sine n
  have hG (sine : Bool) (n : ℤ) :=
    hasDerivWithinAt_filledSourceRadialMoment (U.val 1) (U.val 3) hcompat.2.1 sine n
  have hm (sine : Bool) (n : ℕ) :
      ∀ t : ℝ, a≤t → filledSourceRadialMoment (U.val 0) sine (n : ℤ) t=0 := by
    rcases n with _|n
    · apply filledZero_homogeneous_robin_unique (d := d) hd0 hw hcritical (hF sine 0) (hG sine 0)
      · intro t ht
        have h := filledC2HolderJet_homogeneous_moment_equation U heq sine 0 t ht
        norm_num only [Int.cast_zero,zero_pow (by norm_num : (2 : ℕ)≠0),zero_sub] at h
        linarith
      · exact filledC2HolderJet_robin_moment U hrobin sine 0
      · intro t ht; exact moment_bound U sine 0 t
    · rcases n with _|n
      · apply filledFirst_homogeneous_robin_unique (by linarith : 0<c) hw (hF sine 1) (hG sine 1)
        · intro t ht
          simpa only [Int.cast_one,one_pow] using filledC2HolderJet_homogeneous_moment_equation U heq sine 1 t ht
        · exact filledC2HolderJet_robin_moment U hrobin sine 1
        · intro t ht; exact moment_bound U sine 1 t
      · apply filledHigher_homogeneous_robin_unique (k := ((n+2 : ℕ) : ℝ)) (by exact_mod_cast (show 2≤n+2 by omega)) hc hd hw hcritical
          (hF sine (n+2)) (hG sine (n+2))
        · intro t ht
          exact_mod_cast filledC2HolderJet_homogeneous_moment_equation U heq sine (n+2) t ht
        · exact filledC2HolderJet_robin_moment U hrobin sine (n+2)
        · intro t ht; exact moment_bound U sine (n+2) t
  intro p
  have hs := circleReal_eq_zero_of_angularMoments (2*Real.pi)
    (filledSourceAngularSliceCLM α p.1 (U.val 0)) (by
      intro sine n
      have h := hm sine n p.1.val p.1.property
      have he : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
      simpa only [filledSourceRadialMoment,he] using h)
  exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F p.2) hs
end
end Steklov.Realization.Analytic
