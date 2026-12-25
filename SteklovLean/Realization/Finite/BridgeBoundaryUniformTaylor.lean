module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.BoundaryPoleJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Smoothness of the actual boundary pole at a far point, with the
original boundary coefficient and Fourier series. -/
theorem boundaryPole_critical_contDiffAt_far {d t : ℝ}
    (hd : 0 < d) (hdhalf : d < 1/2) (v : AddCircle (2*Real.pi)) {φ : ℝ}
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < t) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => boundaryCylinderPolePullback
      (realizationCriticalParameter d) v z.1 z.2) (t,φ) := by
  let c := realizationCriticalParameter d
  have hc : (1/2 : ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩).2
  have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith : d ≤ 1)
  let model : ℝ × ℝ → ℝ := fun z => boundaryPoleJetSeries 0 0 c z.1 z.2 + radialW z.1/(2*d)
  have hmodel : ContDiffOn ℝ ∞ model (Ioi (Real.artanh c+1) ×ˢ (univ : Set ℝ)) := by
    dsimp [model]
    exact (boundaryPoleJetSeries_joint_contDiffOn 0 0 hc hc1).add
      ((radialW_contDiff.comp contDiff_fst).div_const (2*d)).contDiffOn
  have ht : (t,φ) ∈ Ioi (Real.artanh c+1) ×ˢ (univ : Set ℝ) := ⟨hfar,mem_univ _⟩
  have hnear := (isOpen_Ioi.prod isOpen_univ).mem_nhds ht
  have hlocal : (fun z : ℝ × ℝ => boundaryCylinderPolePullback c v z.1 z.2) =ᶠ[𝓝 (t,φ)] model := by
    filter_upwards [hnear] with z hz
    have hvalue := boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1 (le_of_lt hz.1) v z.2
    rw [hcrit] at hvalue
    dsimp [model]
    linarith
  exact (hmodel.contDiffAt hnear).congr_of_eventuallyEq hlocal


end SteklovLean.Realization.Finite


