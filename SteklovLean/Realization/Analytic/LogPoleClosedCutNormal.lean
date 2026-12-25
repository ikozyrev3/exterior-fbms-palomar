module

public import SteklovLean.Realization.Analytic.FilledPhysicalCutConormal
public import SteklovLean.Realization.Analytic.HalfCutEndpointCorrectionTrace
public import SteklovLean.Realization.Analytic.LogPoleCorrectedCutTrace

@[expose] public section

/-! Genuine radial derivatives and induced-metric conormal estimates on the
entire closed boundary-centre half cut, including both corners. Bounds retain
the ACTUAL filled correction; no smallness of that correction is assumed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R < 1)

local notation "Z" => logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
local notation "F" => logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
local notation "V" => filledNativeCorrectionRadialTrace hd hα1.le hδ.le hδ1.le t0 θ0 Z.1 Z.2

theorem logPoleCorrectionRadialTrace_halfCut_differentiable
    (hbase : t0.val = filledDoublingA d) (θ : AddCircle (2*Real.pi))
    (hcos : 0 ≤ circleCosine (2*Real.pi) 1 θ) : DifferentiableAt ℝ (V θ) R := by
  by_cases hz : circleCosine (2*Real.pi) 1 θ = 0
  · exact (filledNativeCorrectionRadialTrace_boundary_hasDerivAt hd0.le hd hα1.le hδ.le hδ1.le
      t0 hbase θ0 Z.1 Z.2 θ hz).differentiableAt
  · have hc : 0 < circleCosine (2*Real.pi) 1 θ := lt_of_le_of_ne hcos (Ne.symm hz)
    apply differentiableAt_filledNativeCorrectionRadialTrace hd0.le hd hα1.le hδ.le hδ1.le
      t0 θ0 Z.1 Z.2 θ
    change filledDoublingA d < t0.val+(R*1*circleCosine (2*Real.pi) 1 θ)/filledDoublingScale d t0.val
    rw [hbase]
    have hp : 0 < (R*1*circleCosine (2*Real.pi) 1 θ)/filledDoublingScale d (filledDoublingA d) :=
      div_pos (by positivity) (filledDoublingScale_pos_all hd0.le hd _)
    linarith

theorem logPoleHomogeneousField_halfCut_normal
    (hbase : t0.val = filledDoublingA d) (θ : AddCircle (2*Real.pi))
    (hcos : 0 ≤ circleCosine (2*Real.pi) 1 θ) :
    -R*derivWithin (fun r => F (filledPhysicalRadialCurve (filledDoublingScale d t0.val)
      (t0.val,θ0) θ r)) (Ici R) R = -1+R*deriv (V θ) R := by
  have hu : HasDerivWithinAt (fun r => logPolePhysicalPeriodizedSeed t0 θ0
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r))
      (-(-1)/R) (Ici R) R := by
    simpa only [neg_neg] using logPolePhysicalPeriodizedSeed_radial_hasDerivWithinAt hd0.le hd t0 θ0 hR hR1 θ
  exact scaledNormal_sub_identity hR hu
    (logPoleCorrectionRadialTrace_halfCut_differentiable hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1 hbase θ hcos)


theorem logPoleHomogeneousField_halfCut_intrinsic_normal
    (hbase : t0.val = filledDoublingA d) (θ : AddCircle (2*Real.pi))
    (hcos : 0 ≤ circleCosine (2*Real.pi) 1 θ) :
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t0.val) (t0.val,θ0) θ R F =
      (filledDoublingScale d t0.val/
        filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R).1)*
      (-1+R*deriv (V θ) R) := by
  have he := logPoleHomogeneousField_halfCut_normal hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1 hbase θ hcos
  unfold filledPhysicalCutScaledConormalTrace
  calc
    _ = (filledDoublingScale d t0.val/
        filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R).1)*
      (-R*derivWithin (fun r => F (filledPhysicalRadialCurve (filledDoublingScale d t0.val)
        (t0.val,θ0) θ r)) (Ici R) R) := by ring
    _ = _ := congrArg (_ * ·) he


end
end Steklov.Realization.Analytic
