module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledDoublingAnnulusMetric
public import SteklovLean.Realization.Analytic.ImmersionConnectionDifferentialCongr
public import SteklovLean.Realization.Analytic.NeckCatenoidNativeConnection
public import SteklovLean.Realization.Analytic.TranslatedCatenoidImmersion

@[expose] public section

/-! The literal article annulus as a native C2 immersion on its real
covering plane, retaining the vertical offset. -/
noncomputable section
open Manifold
open scoped ContDiff Manifold Bundle
namespace Steklov.Realization.Analytic
open Neck
open SteklovLean.ImmersionCoordinates (Ambient3 C2Immersion)
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionLeviCivita

def filledDoublingAmbientOffset (d : ℝ) : Ambient3 :=
  neckEuclideanCoordinates (0,0,filledDoublingWaist d*filledDoublingA d-
    Real.sqrt (1-(filledDoublingC d)^2))

def filledDoublingNativeImmersion {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    C2Immersion 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) :=
  translatedCatenoidImmersion (filledDoublingWaist_pos hd0 hd) (filledDoublingAmbientOffset d)

theorem filledDoublingNativeImmersion_toFun {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p : ℝ × ℝ) :
    (filledDoublingNativeImmersion hd0 hd).toFun p=
      neckEuclideanCoordinates (filledDoublingAnnulus d p.1 p.2) := by
  rw [filledDoublingAnnulus_eq_scaled_translation,map_sub]
  rfl

theorem filledDoublingNativeImmersion_ambientDifferential {d : ℝ} (hd0 : FilledRange d)
    (hd : d≤1/2) (p : ℝ × ℝ) :
    ambientDifferential (filledDoublingNativeImmersion hd0 hd) p=
      ambientDifferential (euclideanCatenoidImmersion (filledDoublingWaist_pos hd0 hd)) p :=
  translatedCatenoidImmersion_ambientDifferential _ _ _

theorem filledDoublingNativeImmersion_connection_const {d : ℝ} (hd0 : FilledRange d)
    (hd : d≤1/2) (p v w : ℝ × ℝ) :
    inducedLeviConnection (filledDoublingNativeImmersion hd0 hd) (fun _ => v) p w=
      (Real.tanh p.1*(v.1*w.1-v.2*w.2),Real.tanh p.1*(v.1*w.2+v.2*w.1)) := by
  rw [immersion_inducedLeviConnection_congr _ _
    (filledDoublingNativeImmersion_ambientDifferential hd0 hd)
    (mdifferentiableAt_catenoidConstantSection p v)]
  exact euclideanCatenoidImmersion_inducedLeviConnection_const _ p v w

theorem filledDoublingNativeImmersion_firstFundamentalForm {d : ℝ} (hd0 : FilledRange d)
    (hd : d≤1/2) (p v w : ℝ × ℝ) :
    firstFundamentalForm (filledDoublingNativeImmersion hd0 hd) p v w=
      (filledDoublingScale d p.1)^2*(v.1*w.1+v.2*w.2) := by
  unfold firstFundamentalForm
  rw [filledDoublingNativeImmersion_ambientDifferential hd0 hd]
  change firstFundamentalForm (euclideanCatenoidImmersion (filledDoublingWaist_pos hd0 hd)) p v w=_
  rw [euclideanCatenoidImmersion_firstFundamentalForm]
  rw [← filledDoubling_metric_eq_scale]

end Steklov.Realization.Analytic
