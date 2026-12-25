module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ExactFullRegularPartChart
public import SteklovLean.Realization.Finite.UniformGeometryActualFieldJets

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem full_chart_minus_self_smooth
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (i : I) (x : ℝ × ℝ)
    (hd : 0 < d) (hdhalf : d < 1 / 2)
    {U : Set (ℝ × ℝ)} (hUopen : IsOpen U) (hxU : x ∈ U)
    (hfar : ∀ y ∈ U,
      Real.artanh (realizationCriticalParameter d) + 1 <
        realizationCriticalHeight d + y.1)
    (hsource : ∀ j : I,
      Real.artanh (realizationCriticalParameter d) + 1 <
        ((A.fullPole j).1.1 : ℝ))
    (hgap : ∀ y ∈ U, ∀ j : I, j ≠ i →
      0 < articlePoleNativeChordSeparation
        (finitePoleTargetSourceCoordinates
          (realizationCriticalHeight d + y.1)
          ((A.fullPole j).1.1 : ℝ) y.2 ((A.fullPole j).1.2)))
    :
    ContDiffAt ℝ ∞ (fun y => finiteDoublingFullRegularPartChartLift d A i y -
      finiteDoublingSelectedFullPoleRegularPartChartLift d A i y) x := by
  classical
  let c := realizationCriticalParameter d
  let H := realizationCriticalHeight d
  let p := A.fullPole i
  let s : ℝ := (p.1.1 : ℝ)
  let beta : ℝ := Real.Angle.toReal (p.1.2 : Real.Angle)
  let off : I → ℝ := fun j => ((A.fullPole j).1.1 : ℝ) - H
  let ang : I → AddCircle (2 * Real.pi) := fun j => (A.fullPole j).1.2
  let T := {j : I // j ≠ i}
  let bg : ℝ × ℝ → ℝ := fun y => A.background / d * upsilon c (H+y.1)
  let bd : ℝ × ℝ → ℝ :=
    finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight
  let rest : ℝ × ℝ → ℝ := finiteInteriorCylinderPolePullbackSumLift d
    (fun j : T => off j.1) (fun j => ang j.1)
    (fun j => A.fullWeight j.1)
  let self : ℝ × ℝ → ℝ :=
    finiteDoublingSelectedFullPoleRegularPartChartLift d A i
  let components : ℝ × ℝ → ℝ := fun y => bg y + bd y + rest y + self y
  have hdIoo : d ∈ Set.Ioo (0 : ℝ) 1 := ⟨hd, by linarith⟩
  have hc : 0 < c := (realizationCriticalParameter_mem_Ioo hdIoo).1
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo hdIoo).2
  have hcrit : criticality c ≠ 0 := by
    rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]
    exact ne_of_gt hd
  have htarget : Real.artanh c + 1 < H + x.1 := by
    simpa [c, H] using hfar x hxU
  have hbg : ContDiffAt ℝ ∞ bg x := by
    dsimp [bg]
    fun_prop
  have hbd : ContDiffAt ℝ ∞ bd x := by
    dsimp [bd]
    exact finiteBoundaryPoleSumLift_contDiffAt_far d A.boundaryAngle
      A.boundaryWeight x hd hdhalf htarget
  have hsource' : ∀ j : T, Real.artanh c + 1 < H + off j.1 := by
    intro j
    simpa [c, H, off] using hsource j.1
  have hgap' : ∀ j : T,
      0 < articlePoleNativeChordSeparation
        (finitePoleTargetSourceCoordinates (H+x.1)
          (H+off j.1) x.2 (ang j.1)) := by
    intro j
    have h := hgap x hxU j.1 j.2
    simpa [off, ang, H] using h
  have hrest : ContDiffAt ℝ ∞ rest x := by
    dsimp [rest]
    exact finiteInteriorPoleSumLift_contDiffAt_separated d
      (fun j : T => off j.1) (fun j => ang j.1)
      (fun j => A.fullWeight j.1) x hd hdhalf htarget hsource' hgap'
  have hregular : ContDiffAt ℝ ∞ (fun y => bg y+bd y+rest y) x := (hbg.add hbd).add hrest
  apply hregular.congr_of_eventuallyEq
  filter_upwards [hUopen.mem_nhds hxU] with y hy
  have he := finiteDoublingFullRegularPartChartLift_eq_components d A i y
    (hfar y hy) (fun j hji => by simpa [H] using hgap y hy j hji)
  change finiteDoublingFullRegularPartChartLift d A i y = bg y+bd y+rest y+self y at he
  change finiteDoublingFullRegularPartChartLift d A i y-self y = bg y+bd y+rest y
  rw [he]
  ring


end SteklovLean.Realization.Finite.BridgeScale


