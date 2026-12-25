module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugateSquare
public import SteklovLean.Realization.Analytic.Holder.CircleRobinSeriesMoments

@[expose] public section

/-! Genuine same-exponent Holder Hessian for the circle Robin inverse.
The Hilbert-transform identity reconstructs the Hessian without requiring
absolute convergence of its Fourier series. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Neck
local instance localInstance_760bba22_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def circleRobinHessianSource {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α) : Source (AddCircle (2*Real.pi)) α :=
  -(circleConjugateBoundaryHolderCLM hα hα1 g.val.2)+c • g.val.1-
    c^2 • circleRobinValueSource hα hα1.le hc g

theorem circleRobinValueSource_moment {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ)
      (sourceToContinuousCLM α (circleRobinValueSource hα hα1 hc g))=
      continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (sourceToContinuousCLM α g.val.1)/
        (((k+1 : ℕ) : ℝ)+c) := by
  change continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (circleRobinSeries c g false)=_
  rw [circleRobinSeries_moment hα hc]
  unfold circleRobinSeriesAmplitude circleRobinCoefficient
  simp only [Bool.false_eq_true,ite_false]
  ring

theorem circleRobinHessianSource_moment {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ)
      (sourceToContinuousCLM α (circleRobinHessianSource hα hα1 hc g))=
      -((k+1 : ℕ) : ℝ)^2*
        (continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (sourceToContinuousCLM α g.val.1)/
          (((k+1 : ℕ) : ℝ)+c)) := by
  have hd := angularMoment_coordinate_derivative
    (sourceToContinuousCLM α g.val.1) (sourceToContinuousCLM α g.val.2)
    (circleC1Jet_hasDerivAt g) (!sine) (((k+1 : ℕ) : ℤ))
  have hconj := circleConjugateBoundaryHolderCLM_moment hα hα1 g.val.2 sine (by omega : 0<k+1)
  change continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ)
      (sourceToContinuousCLM α (circleConjugateBoundaryHolderCLM hα hα1 g.val.2))=
      (if sine then 1 else (-1 : ℝ))*continuousAngularMomentCLM (!sine) ((k+1 : ℕ) : ℤ)
        (sourceToContinuousCLM α g.val.2) at hconj
  change continuousAngularMomentCLM (!sine) ((k+1 : ℕ) : ℤ)
      (sourceToContinuousCLM α g.val.2)=
      (if !sine then -(((k+1 : ℕ) : ℤ) : ℝ) else (((k+1 : ℕ) : ℤ) : ℝ))*
        continuousAngularMomentCLM (!!sine) ((k+1 : ℕ) : ℤ) (sourceToContinuousCLM α g.val.1) at hd
  unfold circleRobinHessianSource
  rw [map_sub,map_add,map_neg,map_smul,map_smul,map_sub,map_add,map_neg,map_smul,map_smul,
    circleRobinValueSource_moment hα hα1.le hc,hconj,hd]
  have hden : ((k+1 : ℕ) : ℝ)+c≠0 := ne_of_gt (by positivity)
  cases sine <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,Int.cast_natCast,
    smul_eq_mul] <;> field_simp <;> ring

theorem hasDerivAt_circleRobinSeriesFirst {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α)
    (hg : continuousAngularMomentCLM false 0 (sourceToContinuousCLM α g.val.1)=0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => circleRobinSeries c g true (y : AddCircle (2*Real.pi)))
      (values (circleRobinHessianSource hα hα1 hc g) (x : AddCircle (2*Real.pi))) x := by
  apply hasDerivAt_circleLift_of_moments
  intro sine n
  cases n with
  | zero =>
    simp only [Nat.cast_zero]
    cases sine
    · have hm := circleConjugateBoundaryHolderCLM_mean hα hα1 g.val.2
      change continuousAngularMomentCLM false 0 (sourceToContinuousCLM α
        (circleConjugateBoundaryHolderCLM hα hα1 g.val.2))=0 at hm
      change continuousAngularMomentCLM false 0 (sourceToContinuousCLM α (circleRobinHessianSource hα hα1 hc g))=_
      unfold circleRobinHessianSource
      rw [map_sub,map_add,map_neg,map_smul,map_smul,map_sub,map_add,map_neg,map_smul,map_smul,hm,hg]
      change -0+c*0-c^2*continuousAngularMomentCLM false 0 (circleRobinSeries c g false)=_
      rw [circleRobinSeries_moment_zero hα hc]
      simp
    · change angularMoment (2*Real.pi) _ true 0=_
      simp [angularMoment,realAngularMode,circleSine]
  | succ k =>
    change continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ)
      (sourceToContinuousCLM α (circleRobinHessianSource hα hα1 hc g))=_
    rw [circleRobinHessianSource_moment hα hα1 hc,circleRobinSeries_moment hα hc]
    unfold circleRobinSeriesAmplitude circleRobinCoefficient
    cases sine <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true] <;> ring

def circleRobinC2Jet {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α)
    (hg : continuousAngularMomentCLM false 0 (sourceToContinuousCLM α g.val.1)=0) : CircleC2Jet α :=
  ⟨(circleRobinSeries c g false,circleRobinSeries c g true,circleRobinHessianSource hα hα1 hc g),
    (mem_circleC2JetSubmodule_iff _).mpr
      ⟨hasDerivAt_circleRobinSeries hα hc g,hasDerivAt_circleRobinSeriesFirst hα hα1 hc g hg⟩⟩

end Steklov.Realization.Analytic.Holder
