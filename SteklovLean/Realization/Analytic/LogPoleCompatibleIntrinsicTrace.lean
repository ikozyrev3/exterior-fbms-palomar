module

public import SteklovLean.Realization.Analytic.FilledBoundaryNormalIdentity
public import SteklovLean.Realization.Analytic.LogPoleClosedCutNormal
public import SteklovLean.Realization.Analytic.LogPoleCompatibleHalfTraces
public import SteklovLean.Realization.Analytic.ReceivingNativeHalfJets

@[expose] public section

/-! A genuine C1,alpha induced-metric conormal trace of the same logarithmic
field. Its metric-ratio difference is retained as a compatible C1 jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_647d44d6_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
def halfIntrinsicConormalError {α : ℝ≥0} (u : HalfIntervalC1Jet α) (v : CircleC1Jet α) :
    HalfIntervalC1Jet α := u-halfCircleC1RestrictionCLM α v

theorem norm_halfIntrinsicConormalError_le {α : ℝ≥0} (u : HalfIntervalC1Jet α)
    (v : CircleC1Jet α) {b : ℝ} (hv : ‖v‖ ≤ b) :
    ‖halfIntrinsicConormalError u v‖ ≤ ‖u‖+b :=
  (norm_sub_le _ _).trans
    (add_le_add le_rfl ((norm_halfCircleC1RestrictionCLM_apply_le α v).trans hv))

section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R < 1)
local notation "Z" => logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
local notation "hB" => logPoleFilledCorrection_robin hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
local notation "D" => filledConormalMultiplierDifferenceC1Jet hd0.le hd t0 hR.le hR1.le hα1.le
local notation "E" => receivingNativeHalfConormalJet hd0.le hd hα hα1.le hδ.le hδ1.le Z.1 Z.2 hB t0 θ0 hR.le hR1.le
local notation "F" => logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le

def logPoleHalfIntrinsicNormalErrorJet : HalfIntervalC1Jet α := halfIntrinsicConormalError E D

def logPoleCorrectedHalfIntrinsicNormalJet : HalfIntervalC1Jet α :=
  logPoleHalfNormalJet α + logPoleHalfIntrinsicNormalErrorJet hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1

theorem logPoleCorrectedHalfIntrinsicNormalJet_reading
    (hbase : t0.val = filledDoublingA d) (x : NeckHalfAngle) :
    (logPoleCorrectedHalfIntrinsicNormalJet hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).val.1 x =
      filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t0.val) (t0.val,θ0)
        (x.val : AddCircle (2*Real.pi)) R F := by
  let a := filledDoublingScale d t0.val/
    filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t0.val)
      (t0.val,θ0) (x.val : AddCircle (2*Real.pi)) R).1
  let v := deriv (filledNativeCorrectionRadialTrace hd hα1.le hδ.le hδ1.le t0 θ0 Z.1 Z.2
    (x.val : AddCircle (2*Real.pi))) R
  have he := receivingNativeHalfConormalJet_factor hd0.le hd hα hα1.le hδ.le hδ1.le
    Z.1 Z.2 hB t0 θ0 hR.le hR1.le x
  have hw := filledNativeBoundaryCircleNormalJet_actual_deriv hd0.le hd hα hα1.le hδ.le hδ1.le
    Z.1 Z.2 hB t0 hbase θ0 hR hR1.le (x.val : AddCircle (2*Real.pi))
      (by rw [circleFirstCosine_real]; exact Real.cos_nonneg_of_mem_Icc x.property)
  have hdif : (halfCircleC1RestrictionCLM α D).val.1 x = a-1 := by
    change filledDoublingScale d t0.val/
      filledDoublingScale d (t0.val+R*circleCosine (2*Real.pi) 1 (x.val : AddCircle (2*Real.pi))/
        filledDoublingScale d t0.val)-1 = _
    simp only [a,filledPhysicalRadialCurve,filledDoublingCentreCover,holePolarPoint,mul_one]
    rfl
  have hE : (E).val.1 x = a*(R*v) := he.trans (congrArg (a * ·) hw)
  have hF : filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t0.val) (t0.val,θ0)
      (x.val : AddCircle (2*Real.pi)) R F = a*(-1+R*v) :=
    logPoleHomogeneousField_halfCut_intrinsic_normal hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1 hbase _
      (by rw [circleFirstCosine_real]; exact Real.cos_nonneg_of_mem_Icc x.property)
  change -1+((E).val.1 x-(halfCircleC1RestrictionCLM α D).val.1 x) = _
  rw [hE,hdif,hF]
  ring

theorem norm_logPoleHalfIntrinsicNormalErrorJet_le :
    ‖logPoleHalfIntrinsicNormalErrorJet hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1‖ ≤
      ‖E‖+64*(1+2*Real.exp 2)*R := by
  unfold logPoleHalfIntrinsicNormalErrorJet
  with_reducible
    exact norm_halfIntrinsicConormalError_le E D
      (norm_filledConormalMultiplierDifferenceC1Jet_le hd0.le hd t0 hR.le hR1.le hα1.le)

end
end Steklov.Realization.Analytic
