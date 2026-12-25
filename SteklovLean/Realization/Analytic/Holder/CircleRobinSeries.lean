module

public import SteklovLean.Realization.Analytic.Holder.CircleFirstHolderDecay

@[expose] public section

/-! Actual zero-mean circle resolvent series for the multiplier 1/(n+c).
Both height and angular-first series converge in the continuous circle norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Neck
local instance localInstance_546e490c_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def circleRobinCoefficient {α : ℝ≥0} (c : ℝ) (g : CircleC1Jet α) (sine : Bool) (k : ℕ) : ℝ :=
  2*continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (sourceToContinuousCLM α g.val.1)/
    (((k+1 : ℕ) : ℝ)+c)

def circleRobinSeriesAmplitude {α : ℝ≥0} (c : ℝ) (g : CircleC1Jet α)
    (first sine : Bool) (k : ℕ) : ℝ :=
  if first then (if sine then -((k+1 : ℕ) : ℝ) else ((k+1 : ℕ) : ℝ))*circleRobinCoefficient c g (!sine) k
  else circleRobinCoefficient c g sine k

def circleRobinSeriesTerm {α : ℝ≥0} (c : ℝ) (g : CircleC1Jet α) (first : Bool) (k : ℕ) :
    C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => circleRobinSeriesAmplitude c g first false k*circleCosine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ+
    circleRobinSeriesAmplitude c g first true k*circleSine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ,
    (continuous_const.mul (continuous_circleCosine _ _)).add
      (continuous_const.mul (continuous_circleSine _ _))⟩

def circleRobinSeriesMajorant {α : ℝ≥0} (g : CircleC1Jet α) (k : ℕ) : ℝ :=
  2*‖g.val.2‖*(Real.pi/((k+1 : ℕ) : ℝ))^(α : ℝ)/((k+1 : ℕ) : ℝ)

theorem summable_circleRobinSeriesMajorant {α : ℝ≥0} (hα : 0<(α : ℝ)) (g : CircleC1Jet α) :
    Summable (circleRobinSeriesMajorant g) := by
  have hs := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1<1+(α : ℝ)))).mul_left
    (2*‖g.val.2‖*Real.pi^(α : ℝ))
  apply hs.congr
  intro k
  unfold circleRobinSeriesMajorant
  rw [Real.div_rpow Real.pi_pos.le (by positivity),Real.rpow_add (by positivity),Real.rpow_one]
  ring

theorem circleRobinCoefficient_weighted_bound {α : ℝ≥0} {c : ℝ} (hc : 0≤c)
    (g : CircleC1Jet α) (sine : Bool) (k : ℕ) :
    ((k+1 : ℕ) : ℝ)*|circleRobinCoefficient c g sine k|≤circleRobinSeriesMajorant g k/2 := by
  have hn : 0<((k+1 : ℕ) : ℝ) := by positivity
  have hden : 0<((k+1 : ℕ) : ℝ)+c := by positivity
  have hm : (((k+1 : ℕ) : ℝ)+c)*|circleRobinCoefficient c g sine k|=
      2*|continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (sourceToContinuousCLM α g.val.1)| := by
    unfold circleRobinCoefficient
    rw [abs_div,abs_of_pos hden,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    field_simp
  have hsmall : ((k+1 : ℕ) : ℝ)*|circleRobinCoefficient c g sine k|≤
      2*|continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (sourceToContinuousCLM α g.val.1)| := by
    nlinarith only [hm,mul_nonneg hc (abs_nonneg (circleRobinCoefficient c g sine k))]
  have hd := circleC1Jet_weighted_moment_decay g sine (k+1) (by omega)
  have h := (mul_le_mul_of_nonneg_left hsmall hn.le).trans hd
  have he : circleRobinSeriesMajorant g k/2=
      (‖g.val.2‖*(Real.pi/((k+1 : ℕ) : ℝ))^(α : ℝ))/((k+1 : ℕ) : ℝ) := by
    unfold circleRobinSeriesMajorant
    ring
  rw [he]
  exact (le_div_iff₀ hn).mpr (by nlinarith only [h])

theorem circleRobinSeriesAmplitude_bound {α : ℝ≥0} {c : ℝ} (hc : 0≤c)
    (g : CircleC1Jet α) (first sine : Bool) (k : ℕ) :
    |circleRobinSeriesAmplitude c g first sine k|≤circleRobinSeriesMajorant g k/2 := by
  have h := circleRobinCoefficient_weighted_bound hc g sine k
  have h' := circleRobinCoefficient_weighted_bound hc g (!sine) k
  have hn : (1 : ℝ)≤((k+1 : ℕ) : ℝ) := by exact_mod_cast (show 1≤k+1 by omega)
  cases first
  · change |circleRobinCoefficient c g sine k|≤_
    nlinarith only [h,mul_le_mul_of_nonneg_right hn (abs_nonneg (circleRobinCoefficient c g sine k))]
  · unfold circleRobinSeriesAmplitude
    cases sine <;> simpa only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
      abs_mul,abs_neg,abs_of_nonneg (show (0 : ℝ)≤((k+1 : ℕ) : ℝ) by positivity)] using h'

theorem norm_circleRobinSeriesTerm_le {α : ℝ≥0} {c : ℝ} (hc : 0≤c)
    (g : CircleC1Jet α) (first : Bool) (k : ℕ) :
    ‖circleRobinSeriesTerm c g first k‖≤circleRobinSeriesMajorant g k := by
  apply (ContinuousMap.norm_le _ (by unfold circleRobinSeriesMajorant; positivity)).mpr
  intro θ
  have h0 := circleRobinSeriesAmplitude_bound hc g first false k
  have h1 := circleRobinSeriesAmplitude_bound hc g first true k
  have hcθ := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((k+1 : ℕ) : ℤ) θ)
    (abs_nonneg (circleRobinSeriesAmplitude c g first false k))
  have hsθ := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((k+1 : ℕ) : ℤ) θ)
    (abs_nonneg (circleRobinSeriesAmplitude c g first true k))
  change |circleRobinSeriesAmplitude c g first false k*circleCosine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ+
    circleRobinSeriesAmplitude c g first true k*circleSine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ|≤_
  have h := abs_add_le (circleRobinSeriesAmplitude c g first false k*circleCosine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ)
    (circleRobinSeriesAmplitude c g first true k*circleSine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ)
  rw [abs_mul,abs_mul] at h
  nlinarith only [h,h0,h1,hcθ,hsθ]

def circleRobinSeries {α : ℝ≥0} (c : ℝ) (g : CircleC1Jet α) (first : Bool) :
    C(AddCircle (2*Real.pi),ℝ) := ∑' k, circleRobinSeriesTerm c g first k

theorem hasSum_circleRobinSeriesTerm {α : ℝ≥0} (hα : 0<(α : ℝ)) {c : ℝ} (hc : 0≤c)
    (g : CircleC1Jet α) (first : Bool) :
    HasSum (circleRobinSeriesTerm c g first) (circleRobinSeries c g first) :=
  ((summable_circleRobinSeriesMajorant hα g).of_norm_bounded (norm_circleRobinSeriesTerm_le hc g first)).hasSum

end Steklov.Realization.Analytic.Holder
