module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.HoleSeedPeriodizedOperator

@[expose] public section

/-! Nonzero Poisson seed values at arbitrary receiving observations outside
the source hole. The true quotient distance and source radius remain explicit. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_b42fc431_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeExteriorSeedValueBound (α : ℝ≥0) (R b N : ℝ) : ℝ :=
  4*(filledRadialCutoffBound 0*((12*R/b)*(firstHolderProjectionConstant α*N)))


theorem holeExteriorSeedValueBound_data_norm_le {α : ℝ≥0} {R b n m : ℝ}
    (hR : 0≤R) (hb : 0≤b) (hnm : n≤m) :
    holeExteriorSeedValueBound α R b n≤holeExteriorSeedValueBound α R b m := by
  have hc := filledRadialCutoffBound_nonneg 0
  have hp : 0≤firstHolderProjectionConstant α := by unfold firstHolderProjectionConstant; positivity
  unfold holeExteriorSeedValueBound
  gcongr

theorem holeCartesianFixedCutoffComplexValue_abs_le_exterior {R b : ℝ}
    (hR : 0<R) (hb : R≤b) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (z : ℂ) (hz : b≤‖z‖) :
    |holeCartesianFixedCutoffComplexValue R f z|≤
      filledRadialCutoffBound 0*((12*R/b)*(firstHolderProjectionConstant α*‖f‖)) := by
  have hb0 := hR.trans_le hb
  have hzR := hb.trans hz
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z := by
    apply Prod.ext
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  let V := circleC2ValueHolderSource hα1 f
  have hV : (∫ θ, values V θ ∂AddCircle.haarAddCircle)=0 := hf
  have hread : holeExteriorPoissonValue R f.val.1 ‖z‖ (z.arg : AddCircle (2*Real.pi))=
      values (holeExteriorPoissonSource hR hzR V) (z.arg : AddCircle (2*Real.pi)) := by
    rw [holeExteriorPoissonValue_eq_continuous hR hzR]
    exact holeExteriorPoissonContinuous_source_values hR V ⟨‖z‖,hzR⟩ _
  have hval := abs_holeExteriorPoissonSource_le hR hzR V hV (z.arg : AddCircle (2*Real.pi))
  have hdiv : 12*R/‖z‖≤12*R/b :=
    div_le_div_of_nonneg_left (by positivity) (hR.trans_le hb) hz
  have hnorm := norm_circleC2ValueHolderSource_le hα1 f
  have hbound : |holeExteriorPoissonValue R f.val.1 ‖z‖ (z.arg : AddCircle (2*Real.pi))|≤
      (12*R/b)*(firstHolderProjectionConstant α*‖f‖) := by
    rw [hread]
    exact hval.trans (mul_le_mul hdiv hnorm (norm_nonneg V) (by positivity))
  unfold holeCartesianFixedCutoffComplexValue
  rw [← he,holeCartesianFixedCutoffValue_polar R f.val.1 (hR.trans_le hzR),holeFixedCutoffValue,abs_mul]
  exact mul_le_mul (abs_filledRadialCutoffDerivative_le 0 ‖z‖) hbound (abs_nonneg _)
    (filledRadialCutoffBound_nonneg 0)


end Steklov.Realization.Analytic
