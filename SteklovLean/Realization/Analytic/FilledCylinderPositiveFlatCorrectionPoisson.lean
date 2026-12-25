module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrectionBoundary
public import SteklovLean.Realization.Analytic.Holder.CircleRobinShift

@[expose] public section

/-! Actual closed-end Poisson correction derivatives for every positive c.
The boundary jet is constructed from the original Green correction. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_86a7190b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderFlatCorrection_eq_Poisson_positive
    {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    halfCylinderPoisson
      (filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f).val.1
      ((⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)),θ)=
      filledCylinderFlatCorrection_positive hα hα1.le hc hcritical ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ) := by
  let g := filledCylinderFlatRobinData_positive hα hα1 hc hcritical ha hδ hδ1 f
  let r := Real.exp (-(t-a))
  have hr0 : 0≤r := (Real.exp_pos _).le
  have hr1 : r≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpair (k : ℕ) : circlePoissonFamily r (circleRobinSeriesTerm c g false k)=
      (r^(k+1)) • circleRobinSeriesTerm c g false k := by
    change circlePoissonFamily r
      ⟨realCirclePair (2*Real.pi) (k+1) (circleRobinSeriesAmplitude c g false false k)
        (circleRobinSeriesAmplitude c g false true k),_⟩=_
    exact circlePoissonFamily_pair hr0 hr1 _ _ _
  have hs := (ContinuousMap.evalCLM ℝ θ).hasSum
    ((circlePoissonFamily r).hasSum (hasSum_circleRobinSeriesTerm hα (by linarith : 0≤c) g false))
  change HasSum (fun k => circlePoissonFamily r (circleRobinSeriesTerm c g false k) θ)
    (circlePoissonFamily r (circleRobinSeries c g false) θ) at hs
  simp_rw [hpair,ContinuousMap.smul_apply,smul_eq_mul] at hs
  have h0 : circleRobinSeriesTerm c g false 0=0 :=
    circleRobinSeriesTerm_first_zero c g (filledCylinderFlatRobinData_first_zero_positive hα hα1 hc hcritical ha hδ hδ1 f)
  have he := hs.tsum_eq.symm
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs.summable),h0,ContinuousMap.zero_apply,mul_zero,zero_add] at he
  change circlePoissonFamily r (circleRobinSeries c g false) θ=_
  rw [he]
  unfold filledCylinderFlatCorrection_positive
  apply tsum_congr
  intro k
  have hexp : r^((k+1)+1)=Real.exp (-((k+2 : ℕ) : ℝ)*(t-a)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp]
  simp only [circleRobinSeriesTerm,circleRobinSeriesAmplitude,circleRobinCoefficient,ContinuousMap.coe_mk,
    Bool.false_eq_true,ite_false,Nat.add_assoc,show (1 : ℕ)+1=2 by norm_num,filledCylinderFlatCorrectionTerm_positive]
  rw [← filledCylinderFlatCorrectionAmplitude_eq_data_moment_positive hα hα1 hc hcritical ha hδ hδ1 hw f false k,
    ← filledCylinderFlatCorrectionAmplitude_eq_data_moment_positive hα hα1 hc hcritical ha hδ hδ1 hw f true k]


end Steklov.Realization.Analytic
