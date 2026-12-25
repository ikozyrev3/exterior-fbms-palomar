module

public import SteklovLean.Realization.Analytic.NeckHigherModeMomentSeries
public import SteklovLean.Realization.Analytic.NeckNonconstantAbsDerivative

@[expose] public section

/-! Exact frequency readings of the original principal realization, obtained
from its genuine norm-convergent circle series and Haar orthogonality. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_f8cdfa1d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem continuousHigherModeTerm_positive_moment (a : ℕ → ℝ) (sine read : Bool) (k n : ℕ) (hn : 0<n) :
    continuousAngularMomentCLM read (n : ℤ) (continuousHigherModeTerm a sine k)=
      if n=k+2 then (if read=sine then a k/2 else 0) else 0 := by
  have he : (fun θ => a k*realAngularMode (2*Real.pi) sine ((k+2 : ℕ) : ℤ) θ)=
      realCirclePair (2*Real.pi) (k+2) (if sine then 0 else a k) (if sine then a k else 0) := by
    funext θ
    cases sine <;> simp only [realAngularMode,realCirclePair,Bool.false_eq_true,ite_false,ite_true,
      zero_mul,zero_add,add_zero]
  change angularMoment (2*Real.pi) (fun θ => a k*realAngularMode (2*Real.pi) sine ((k+2 : ℕ) : ℤ) θ)
    read (n : ℤ)=_
  rw [he,realCirclePair_moment (2*Real.pi) (k+2) n (by omega) hn]
  cases sine <;> cases read <;> simp

theorem continuousHigherModeSum_positive_moment {a : ℕ → ℝ} (ha : Summable (fun k => |a k|))
    (sine read : Bool) {n : ℕ} (hn : 2≤n) :
    continuousAngularMomentCLM read (n : ℤ) (continuousHigherModeSum a sine)=
      if read=sine then a (n-2)/2 else 0 := by
  have hs := (continuousAngularMomentCLM read (n : ℤ)).hasSum (hasSum_continuousHigherModeTerm ha sine)
  have he : (fun k => continuousAngularMomentCLM read (n : ℤ) (continuousHigherModeTerm a sine k))=
      fun k => if n=k+2 then (if read=sine then a k/2 else 0) else 0 :=
    funext (fun k => continuousHigherModeTerm_positive_moment a sine read k n (by omega))
  have ht := hs.tsum_eq.symm
  rw [he] at ht
  have hz : (∑' k : ℕ, if n=k+2 then (if read=sine then a k/2 else 0) else 0)=
      (if n=(n-2)+2 then (if read=sine then a (n-2)/2 else 0) else 0) :=
    tsum_eq_single (n-2) (fun k (hk : k≠n-2) => by
      have hnk : n≠k+2 := by omega
      simp only [hnk,ite_false])
  exact ht.trans (hz.trans (if_pos (by omega)))

def principalHigherAmplitudes {α : ℝ≥0} (f : CircleC2Jet α) (sine : Bool) (k : ℕ) : ℝ :=
  ((k+2 : ℕ) : ℝ)*circleC2RealCoefficient f sine (k+2)

theorem summable_principalHigherAmplitudes {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) (sine : Bool) :
    Summable (fun k => |principalHigherAmplitudes f sine k|) := by
  have he : (fun k => |principalHigherAmplitudes f sine k|)=
      fun k => ((k+2 : ℕ) : ℝ)*|circleC2RealCoefficient f sine (k+2)| := by
    funext k
    simp only [principalHigherAmplitudes,abs_mul,abs_of_nonneg (show 0≤((k+2 : ℕ) : ℝ) by positivity)]
  rw [he]
  exact summable_circleC2RealCoefficient_first_moment hα0 hα1 f sine

theorem continuousHigherModeSum_principal_value {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α)
    (sine : Bool) (θ : AddCircle (2*Real.pi)) :
    continuousHigherModeSum (principalHigherAmplitudes f sine) sine θ=higherPrincipalBoundaryFamily f sine θ :=
  continuousHigherModeSum_value (summable_principalHigherAmplitudes hα0 hα1 f sine) sine θ

theorem nonconstantAbsDerivativeCLM_continuous_modes {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    sourceToContinuousCLM α (nonconstantAbsDerivativeCLM hα0 hα1 f).val.1=
      (⟨realCirclePair (2*Real.pi) 1 (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1),
        continuous_realCirclePair _ _ _ _⟩ : C(AddCircle (2*Real.pi),ℝ))+
      (continuousHigherModeSum (principalHigherAmplitudes f false) false+
        continuousHigherModeSum (principalHigherAmplitudes f true) true) := by
  ext θ
  change values (nonconstantAbsDerivativeCLM hα0 hα1 f).val.1 θ=_
  rw [nonconstantAbsDerivativeCLM_value]
  change nonconstantPrincipalBoundaryValue f θ=realCirclePair (2*Real.pi) 1
    (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1) θ+
      (continuousHigherModeSum (principalHigherAmplitudes f false) false θ+
        continuousHigherModeSum (principalHigherAmplitudes f true) true θ)
  rw [continuousHigherModeSum_principal_value hα0 hα1.le f false θ,
    continuousHigherModeSum_principal_value hα0 hα1.le f true θ]
  rfl

theorem nonconstantAbsDerivativeCLM_positive_moment {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (read : Bool) {n : ℕ} (hn : 0<n) :
    continuousAngularMomentCLM read (n : ℤ)
      (sourceToContinuousCLM α (nonconstantAbsDerivativeCLM hα0 hα1 f).val.1)=
      (n : ℝ)*angularMoment (2*Real.pi) f.val.1 read (n : ℤ) := by
  rw [nonconstantAbsDerivativeCLM_continuous_modes hα0 hα1 f,map_add,map_add]
  change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) 1
    (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1)) read (n : ℤ)+_= _
  rw [realCirclePair_moment (2*Real.pi) 1 n (by norm_num) hn]
  by_cases h1 : n=1
  · subst n
    simp only [Nat.cast_one]
    have hf := continuousHigherModeSum_low_moment (summable_principalHigherAmplitudes hα0 hα1.le f false) false read ⟨1,by decide⟩
    have hg := continuousHigherModeSum_low_moment (summable_principalHigherAmplitudes hα0 hα1.le f true) true read ⟨1,by decide⟩
    change continuousAngularMomentCLM read 1 (continuousHigherModeSum (principalHigherAmplitudes f false) false)=0 at hf
    change continuousAngularMomentCLM read 1 (continuousHigherModeSum (principalHigherAmplitudes f true) true)=0 at hg
    rw [hf,hg]
    cases read <;> simp [circleC2RealCoefficient] <;> ring
  · have hn2 : 2≤n := by omega
    have hf := continuousHigherModeSum_positive_moment (summable_principalHigherAmplitudes hα0 hα1.le f false) false read hn2
    have hg := continuousHigherModeSum_positive_moment (summable_principalHigherAmplitudes hα0 hα1.le f true) true read hn2
    rw [hf,hg,if_neg h1]
    cases read <;> simp [principalHigherAmplitudes,Nat.sub_add_cancel hn2,circleC2RealCoefficient] <;> ring

end Steklov.Realization.Analytic.Neck
