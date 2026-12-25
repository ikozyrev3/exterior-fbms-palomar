module

public import SteklovLean.Realization.Analytic.Holder.CircleMomentExt
public import SteklovLean.Realization.Analytic.NeckAngularReflectionMoments
public import SteklovLean.Realization.Analytic.NeckEvenCircleC2
public import SteklovLean.Realization.Analytic.NeckHalfFourierReflection

@[expose] public section

/-! Exact Fourier characterization of angular reflection invariance for continuous circle functions. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory
local instance localInstance_fc5c6564_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def halfReflectionModeSign (sine : Bool) (n : ℕ) : ℝ := if sine then -((-1 : ℝ)^n) else (-1 : ℝ)^n

theorem realAngularMode_halfReflection (sine : Bool) (n : ℕ) (θ : AddCircle (2*Real.pi)) :
    realAngularMode (2*Real.pi) sine (n : ℤ) ((Real.pi : AddCircle (2*Real.pi))-θ) =
      halfReflectionModeSign sine n*realAngularMode (2*Real.pi) sine (n : ℤ) θ := by
  cases sine
  · exact circleCosine_nat_reflection n θ
  · change circleSine (2*Real.pi) (n : ℤ) ((Real.pi : AddCircle (2*Real.pi))-θ) =
      -((-1 : ℝ)^n)*circleSine (2*Real.pi) (n : ℤ) θ
    rw [circleSine_nat_reflection]
    ring

theorem halfReflectionModeSign_sq (sine : Bool) (n : ℕ) :
    halfReflectionModeSign sine n*halfReflectionModeSign sine n = 1 := by
  have h : (-1 : ℝ)^n*(-1 : ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  cases sine <;> simpa only [halfReflectionModeSign,Bool.false_eq_true,ite_false,ite_true,neg_mul_neg] using h

theorem angularMoment_halfReflection (F : C(AddCircle (2*Real.pi),ℝ)) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (halfReflectedCircleMap F) =
      halfReflectionModeSign sine n*continuousAngularMomentCLM sine (n : ℤ) F := by
  let s := halfReflectionModeSign sine n
  have h : s*continuousAngularMomentCLM sine (n : ℤ) (halfReflectedCircleMap F) =
      continuousAngularMomentCLM sine (n : ℤ) F := by
    change s*(∫ θ, realAngularMode (2*Real.pi) sine (n : ℤ) θ*F ((Real.pi : AddCircle (2*Real.pi))-θ) ∂AddCircle.haarAddCircle) = _
    rw [← integral_const_mul]
    have ht := integral_sub_left_eq_self (fun θ : AddCircle (2*Real.pi) => realAngularMode (2*Real.pi) sine (n : ℤ) θ*F θ)
      AddCircle.haarAddCircle (Real.pi : AddCircle (2*Real.pi))
    calc
      _ = ∫ θ, realAngularMode (2*Real.pi) sine (n : ℤ) ((Real.pi : AddCircle (2*Real.pi))-θ)*
          F ((Real.pi : AddCircle (2*Real.pi))-θ) ∂AddCircle.haarAddCircle := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun θ => by dsimp only; rw [realAngularMode_halfReflection]; dsimp only [s]; ring)
      _ = _ := ht
  calc
    _ = s*(s*continuousAngularMomentCLM sine (n : ℤ) (halfReflectedCircleMap F)) := by
      rw [← mul_assoc,halfReflectionModeSign_sq,one_mul]
    _ = _ := congrArg (fun a : ℝ => s*a) h

theorem reflectionInvariant_iff_forbidden_moments_zero (F : C(AddCircle (2*Real.pi),ℝ)) :
    (∀ θ, F ((Real.pi : AddCircle (2*Real.pi))-θ) = F θ) ↔
      (∀ k : ℕ, continuousAngularMomentCLM false ((2*k+1 : ℕ) : ℤ) F = 0) ∧
      (∀ k : ℕ, continuousAngularMomentCLM true ((2*k : ℕ) : ℤ) F = 0) := by
  constructor
  · intro hF
    have he : halfReflectedCircleMap F = F := ContinuousMap.ext hF
    constructor
    · intro k
      have h := angularMoment_halfReflection F false (2*k+1)
      rw [he] at h
      simp only [halfReflectionModeSign,Bool.false_eq_true,ite_false] at h
      have hp : (-1 : ℝ)^(2*k+1) = -1 := by norm_num [pow_add,pow_mul]
      rw [hp,neg_one_mul] at h
      linarith
    · intro k
      have h := angularMoment_halfReflection F true (2*k)
      rw [he] at h
      simp only [halfReflectionModeSign,ite_true] at h
      have hp : (-1 : ℝ)^(2*k) = 1 := by norm_num [pow_mul]
      rw [hp,neg_one_mul] at h
      linarith
  · rintro ⟨hc,hs⟩
    have hz : F-halfReflectedCircleMap F = 0 := by
      apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
      intro sine n
      change continuousAngularMomentCLM sine (n : ℤ) (F-halfReflectedCircleMap F) = 0
      rw [map_sub,angularMoment_halfReflection]
      have hn : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
      rcases hn with hn | hn
      · cases sine
        · simp only [halfReflectionModeSign,Bool.false_eq_true,ite_false]
          rw [hn]
          norm_num [pow_mul]
        · rw [hn,hs]
          ring
      · cases sine
        · rw [hn,hc]
          ring
        · simp only [halfReflectionModeSign,ite_true]
          rw [hn]
          norm_num [pow_add,pow_mul]
    intro θ
    have h := congrArg (fun G : C(AddCircle (2*Real.pi),ℝ) => G θ) hz
    change F θ-F ((Real.pi : AddCircle (2*Real.pi))-θ) = 0 at h
    exact (sub_eq_zero.mp h).symm

theorem evenCircleC2_iff_forbidden_moments_zero {α : ℝ≥0} (F : CircleC2Jet α) :
    F ∈ evenCircleC2Submodule α ↔
      (∀ k : ℕ, continuousAngularMomentCLM false ((2*k+1 : ℕ) : ℤ) F.val.1 = 0) ∧
      (∀ k : ℕ, continuousAngularMomentCLM true ((2*k : ℕ) : ℤ) F.val.1 = 0) :=
  (mem_evenCircleC2Submodule_iff α F).trans (reflectionInvariant_iff_forbidden_moments_zero F.val.1)

end Steklov.Realization.Analytic.Neck
