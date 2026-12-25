module

public import SteklovLean.Realization.Finite.GreenRegularizedModeC1
public import SteklovLean.Realization.Finite.SelfForceAllOrdersBound

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- ACTUAL radial self force of the original regular part. The source
height s is FIXED while differentiating the evaluation height t. The old
native punctured-field/C1 theorem identifies this lift with the genuine field. -/
def interiorPoleRadialSelfForce (c s : ℝ) : ℝ :=
  deriv (fun t => interiorPoleRegularPartLift c s (t,0)) s

theorem interiorPoleRadialSelfForce_eq {c s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (hs : Real.artanh c < s) :
    interiorPoleRadialSelfForce c s = (1 + deriv (selfForceR1 c) s) / 2 :=
  (interiorPoleRegularPartLift_hasDerivAt_radial hc hc1 hd hs).deriv

/-- A PROVED local equality of the ORIGINAL centered self force, not a
replacement definition by an R1 derivative. -/
theorem interiorPoleRadialSelfForce_centered_eventually_eq {c s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (hs : Real.artanh c < s) :
    (fun y => interiorPoleRadialSelfForce c y - (1 / 2 : ℝ)) =ᶠ[𝓝 s]
      (fun y => (1 / 2 : ℝ) * deriv (selfForceR1 c) y) := by
  filter_upwards [Ioi_mem_nhds hs] with y hy
  rw [interiorPoleRadialSelfForce_eq hc hc1 hd hy]
  ring


/-- Genuine C-infinity regularity of the ORIGINAL centered self force in
its source coordinate, with actual derivatives, on the original far tail. -/
theorem interiorPoleRadialSelfForce_centered_contDiffOn_far {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) :
    ContDiffOn ℝ ∞ (fun s => interiorPoleRadialSelfForce c s - (1 / 2 : ℝ))
      (Ioi (Real.artanh c + 1)) := by
  have hR : ContDiffOn ℝ ∞ (deriv (selfForceR1 c)) (Ioi (Real.artanh c + 1)) :=
    (selfForceR1_contDiffOn_far hc hc1).deriv_of_isOpen isOpen_Ioi (by simp)
  have hF : ContDiffOn ℝ ∞ (fun y => (1 / 2 : ℝ) * deriv (selfForceR1 c) y)
      (Ioi (Real.artanh c + 1)) := contDiffOn_const.mul hR
  intro s hs
  exact ((hF.contDiffAt (Ioi_mem_nhds hs)).congr_of_eventuallyEq
    (interiorPoleRadialSelfForce_centered_eventually_eq hc hc1 hd
      (lt_trans (lt_add_one (Real.artanh c)) hs))).contDiffWithinAt


end SteklovLean.Realization.Finite


