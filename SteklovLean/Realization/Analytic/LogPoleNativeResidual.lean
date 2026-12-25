module

public import SteklovLean.Realization.Analytic.HoleResidualConformalNormalization
public import SteklovLean.Realization.Analytic.LogPoleCartesianSeed
public import SteklovLean.Realization.Analytic.LogPoleCircularResidual

@[expose] public section

/-! Exact logarithmic-seed residual for the actual global conjugated end
operator. Physical flat and metric-normalized residuals stay distinct.
Angular Holder bounds are uniform in admissible geometry; no joint radial
Holder extension or global solved monopole is asserted. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_774763ec_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


section
variable {d s : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0<s) (hα1 : (α : ℝ)≤1)

def logPoleNativeCircularResidualSource (x : Icc (1 : ℝ) 2) : Source (AddCircle (2*Real.pi)) α :=
  logPoleCircularResidualSource (s*x.val)
    (holeDyadicSourceSlice (filledDoublingGlobalCentreRadialDriftSource hd0 hd t hs.le hα1) x)
    (holeDyadicSourceSlice (filledDoublingGlobalCentrePotentialSource hd0 hd t hs.le hα1) x)

theorem logPoleNativeCircularResidualSource_actual (θ0 : ℝ) (x : Icc (1 : ℝ) 2) (θ : ℝ)
    (hend : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val)
      (x,(θ : AddCircle (2*Real.pi)))) :
    filledDoublingCentreNativeGlobalPhysicalOperator (k := filledDoublingScale d t.val) hd0 hd (t.val,θ0)
      logPoleCartesianSeed (realPolarPoint (s*x.val) θ)=
      values (logPoleNativeCircularResidualSource hd0 hd t hs hα1 x) (θ : AddCircle (2*Real.pi)) := by
  have hr : 0<s*x.val := mul_pos hs (by linarith [x.property.1])
  rw [filledDoublingCentreNativeGlobalPhysicalOperator_polar hd0 hd t θ0 hs hα1 x θ
    (contDiffAt_logPoleCartesianSeed hr θ) hend]
  unfold logPoleCartesianSeed
  rw [holePolarOperatorValue_reconstruction _ _ _ _ hr]
  exact logPoleCircularResidualSource_operator hr _ _ _ θ


end

def logPoleNativeMetricResidual {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (z : ℝ×ℝ) : ℝ :=
  filledDoublingNativeGlobalConjugatedJacobi hd0 hd
    (fun p ↦ logPoleCartesianSeed (filledDoublingCentreCoordinates (filledDoublingScale d t.val) (t.val,θ0) p))
    (filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0) z)

theorem logPoleNativeMetricResidual_normalization {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (z : ℝ×ℝ) :
    logPoleNativeMetricResidual hd0 hd t θ0 z=
      filledDoublingCentreInverseMetricProfile d t.val
        (filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0) z).1*
      filledDoublingCentreNativeGlobalPhysicalOperator (k := filledDoublingScale d t.val)
        hd0 hd (t.val,θ0) logPoleCartesianSeed z :=
  filledDoublingNativeGlobalPhysicalOperator_unscale hd0 hd t.val θ0 logPoleCartesianSeed z

end Steklov.Realization.Analytic
