module

public import SteklovLean.Realization.Analytic.Holder.CircleDerivativeHolderLift
public import SteklovLean.Realization.Analytic.Holder.CircleRobinSeries
public import SteklovLean.Realization.Analytic.NeckCircleAngularDerivativeFromMoments

@[expose] public section

/-! All actual normalized moments of the convergent Robin value/first
series, and genuine angular differentiation of the resulting value. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Neck
local instance localInstance_4e5a2d7a_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circleRobinSeriesTerm_moment {α : ℝ≥0} (c : ℝ) (g : CircleC1Jet α)
    (first sine : Bool) (k j : ℕ) :
    continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (circleRobinSeriesTerm c g first j)=
      if j=k then circleRobinSeriesAmplitude c g first sine k/2 else 0 := by
  change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) (j+1)
    (circleRobinSeriesAmplitude c g first false j) (circleRobinSeriesAmplitude c g first true j)) sine ((k+1 : ℕ) : ℤ)=_
  rw [realCirclePair_moment _ _ _ (by omega) (by omega)]
  by_cases he : j=k
  · subst j
    cases sine <;> simp
  · have hne : k+1≠j+1 := by omega
    simp only [hne,he,ite_false]

theorem circleRobinSeriesTerm_moment_zero {α : ℝ≥0} (c : ℝ) (g : CircleC1Jet α)
    (first sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine 0 (circleRobinSeriesTerm c g first k)=0 := by
  have hm := angularMoment_fourierCoeff (2*Real.pi) (circleRobinSeriesTerm c g first k).continuous sine 0
  have hf := fourierCoeff_real_mode_pair (2*Real.pi) ((k+1 : ℕ) : ℤ) 0
    (circleRobinSeriesAmplitude c g first false k) (circleRobinSeriesAmplitude c g first true k)
  have hn : (0 : ℤ)≠((k+1 : ℕ) : ℤ) := by omega
  have hn' : (0 : ℤ)≠ -((k+1 : ℕ) : ℤ) := by omega
  simp only [hn,hn',ite_false,mul_zero,add_zero] at hf
  change fourierCoeff (fun θ => ((circleRobinSeriesTerm c g first k) θ : ℂ)) 0=0 at hf
  rw [hf] at hm
  change angularMoment (2*Real.pi) (circleRobinSeriesTerm c g first k) sine 0=0
  cases sine <;> simpa only [Bool.false_eq_true,ite_false,ite_true,Complex.zero_re,Complex.zero_im,neg_zero] using hm

theorem circleRobinSeries_moment {α : ℝ≥0} (hα : 0<(α : ℝ)) {c : ℝ} (hc : 0≤c)
    (g : CircleC1Jet α) (first sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (circleRobinSeries c g first)=
      circleRobinSeriesAmplitude c g first sine k/2 := by
  have hs := (continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ)).hasSum (hasSum_circleRobinSeriesTerm hα hc g first)
  simp only [circleRobinSeriesTerm_moment] at hs
  have he := hs.tsum_eq.symm
  simpa only [tsum_ite_eq] using he

theorem circleRobinSeries_moment_zero {α : ℝ≥0} (hα : 0<(α : ℝ)) {c : ℝ} (hc : 0≤c)
    (g : CircleC1Jet α) (first sine : Bool) :
    continuousAngularMomentCLM sine 0 (circleRobinSeries c g first)=0 := by
  have hs := (continuousAngularMomentCLM sine 0).hasSum (hasSum_circleRobinSeriesTerm hα hc g first)
  have hz : HasSum (fun _ : ℕ => (0 : ℝ)) (continuousAngularMomentCLM sine 0 (circleRobinSeries c g first)) := by
    simpa only [circleRobinSeriesTerm_moment_zero] using hs
  exact hz.unique hasSum_zero

theorem hasDerivAt_circleRobinSeries {α : ℝ≥0} (hα : 0<(α : ℝ)) {c : ℝ} (hc : 0≤c)
    (g : CircleC1Jet α) (x : ℝ) :
    HasDerivAt (fun y : ℝ => circleRobinSeries c g false (y : AddCircle (2*Real.pi)))
      (circleRobinSeries c g true (x : AddCircle (2*Real.pi))) x := by
  apply hasDerivAt_circleLift_of_moments
  intro sine n
  cases n with
  | zero =>
    simp only [Nat.cast_zero,circleRobinSeries_moment_zero hα hc]
    cases sine <;> simp
  | succ k =>
    rw [circleRobinSeries_moment hα hc,circleRobinSeries_moment hα hc]
    unfold circleRobinSeriesAmplitude
    cases sine <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true] <;> ring

def circleRobinValueSource {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α) : Source (AddCircle (2*Real.pi)) α :=
  circleDerivativeHolderSource hα1 (circleRobinSeries c g false) (circleRobinSeries c g true)
    (hasDerivAt_circleRobinSeries hα hc g)

end Steklov.Realization.Analytic.Holder
