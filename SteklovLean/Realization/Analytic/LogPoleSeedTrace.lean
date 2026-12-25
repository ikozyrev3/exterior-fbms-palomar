module

public import SteklovLean.Realization.Analytic.Holder.CircleC1MeanDecomposition
public import SteklovLean.Realization.Analytic.LogPoleCartesianSeed
public import SteklovLean.Realization.Analytic.NeckHalfC1Restriction
public import SteklovLean.Realization.Analytic.NeckHalfC2MeanProjection

@[expose] public section

/-! The actual periodized logarithmic seed has exact physical-radius
value log R and scaled conormal -1, including the half-cut endpoints.
These are seed traces, before solving away its native residual. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_eccf1923_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def logPolePeriodizedCircleValue (L r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  verticalPeriodization L logPoleComplexSeed (holePolarPoint r 1 θ)

theorem logPolePeriodizedCircleValue_inner {L r : ℝ} (hL : 3≤L) (hr : 0<r) (hr1 : r<1)
    (θ : AddCircle (2*Real.pi)) : logPolePeriodizedCircleValue L r θ=Real.log r := by
  have hn : ‖holePolarPoint r 1 θ‖=r := by rw [holePolarPoint_norm hr.le (by norm_num),mul_one]
  have hz : holePolarPoint r 1 θ≠0 := norm_pos_iff.mp (hr.trans_eq hn.symm)
  exact (logPoleComplexSeed_periodization_inner hL _ hz (hn.trans_lt hr1)).trans (congrArg Real.log hn)

theorem logPolePeriodizedCircleValue_hasDerivAt {L R : ℝ} (hL : 3≤L) (hR : 0<R) (hR1 : R<1)
    (θ : AddCircle (2*Real.pi)) : HasDerivAt (fun r ↦ logPolePeriodizedCircleValue L r θ) (1/R) R := by
  have he : (fun r ↦ logPolePeriodizedCircleValue L r θ)=ᶠ[nhds R] Real.log := by
    filter_upwards [Ioo_mem_nhds hR hR1] with r hr
    exact logPolePeriodizedCircleValue_inner hL hr.1 hr.2 θ
  have hd : HasDerivAt Real.log (1/R) R := by simpa only [one_div] using Real.hasDerivAt_log hR.ne'
  exact hd.congr_of_eventuallyEq he


def logPoleHalfValueJet (α : ℝ≥0) (R : ℝ) : HalfNeumannC2Jet α := halfConstantC2Jet α (Real.log R)

def logPoleHalfNormalJet (α : ℝ≥0) : HalfIntervalC1Jet α :=
  halfCircleC1RestrictionCLM α (circleConstantC1Jet α (-1))


end Steklov.Realization.Analytic
