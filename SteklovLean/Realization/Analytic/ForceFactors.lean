module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Analytic.DoublingCutContinuity

@[expose] public section

/-! **The factors between fluxes and forces depend continuously on the force.** The actual force at a centre is the flux times `-L / (4 π a²)` (full bridges) or `-l / (2 π a²)` (half bridges), where `a` is the waist of the bridge.
For the doublings the factors are positive, continuous on the ball of forces, and equal at the centres `i` and `-i`. The finite data of the doublings are symmetric under the reflection. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ}

/-- The factor at the full centre `i`. -/
def fullForceFactor (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (F : IndependentDoublingForces γ b) (i : ZMod γ) : ℝ :=
  annulusRadius (realizationCriticalParameter d) ((referenceLift γ b d F).1 i).1 / (4 * Real.pi * (referenceWaist γ b d * (referenceLift γ b d F).2.2.1 i) ^ 2)

/-- The factor at the half centre `j`. -/
def halfForceFactor (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (F : IndependentDoublingForces γ b) (j : ZMod b) : ℝ :=
  realizationCriticalParameter d / (2 * Real.pi * (referenceWaist γ b d * (referenceLift γ b d F).2.2.2.1 j) ^ 2)

/-- The normalized finite data are symmetric under the reflection `θ ↦ -θ`. -/
theorem referenceData_reflected (z : AdmissibleCriticalDoublingCoordinates γ b d) : FiniteDoublingDataReflected (ForceBallField.referenceData γ b d z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := criticalFiniteDoublingData_reflected d z.val z.property.2.2 z.property.2.1.2.2.1
  let l := finiteDoublingWaistScale (doublingVarsigma z.val) d / referenceWaist γ b d
  exact ⟨fun i => congrArg (l * ·) (h1 i), fun j => congrArg (l * ·) (h2 j), h3, h4, h5⟩

/-- The normalized weights are positive. -/
theorem referenceData_weights_pos (z : AdmissibleCriticalDoublingCoordinates γ b d) :
    (∀ i, 0 < (ForceBallField.referenceData γ b d z).fullWeight i) ∧ ∀ j, 0 < (ForceBallField.referenceData γ b d z).boundaryWeight j := by
  obtain ⟨h1, h2⟩ := criticalFiniteDoublingData_positive d z.val z.property.2.2 z.property.2.1.1
  have l : 0 < finiteDoublingWaistScale (doublingVarsigma z.val) d / referenceWaist γ b d := div_pos (finiteDoublingWaistScale_pos _ _) (finiteDoublingWaistScale_pos _ _)
  exact ⟨fun i => mul_pos l (h1 i), fun j => mul_pos l (h2 j)⟩

section
variable {F : IndependentDoublingForces γ b} {z : AdmissibleCriticalDoublingCoordinates γ b d} (hz : z.val = input γ b (branchRadius γ b) d F)
include hz

/-- The factor of `fullActualForce` at the centre `i` of the doubling. -/
theorem fullForceFactor_eq (i : ZMod γ) : fullForceFactor γ b d F i =
    annulusRadius (realizationCriticalParameter d) ((ForceBallField.referenceData γ b d z).fullPole i).val.1 / (4 * Real.pi * (referenceWaist γ b d * (ForceBallField.referenceData γ b d z).fullWeight i) ^ 2) := by
  obtain ⟨h1, -, -, h2, -, -⟩ := referenceLift_isLift γ b hz
  rw [fullForceFactor, h1 i, congrFun h2 i]

theorem halfForceFactor_eq (j : ZMod b) : halfForceFactor γ b d F j = realizationCriticalParameter d / (2 * Real.pi * (referenceWaist γ b d * (ForceBallField.referenceData γ b d z).boundaryWeight j) ^ 2) := by
  obtain ⟨-, -, -, -, h2, -⟩ := referenceLift_isLift γ b hz
  rw [halfForceFactor, congrFun h2 j]

theorem fullForceFactor_pos (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (i : ZMod γ) : 0 < fullForceFactor γ b d F i := by
  rw [fullForceFactor_eq hz]
  exact div_pos (annulusRadius_pos hc hc1 _) (mul_pos (by positivity) (pow_pos (mul_pos (finiteDoublingWaistScale_pos _ _) ((referenceData_weights_pos z).1 i)) 2))

theorem halfForceFactor_pos (hc : 0 < realizationCriticalParameter d) (j : ZMod b) : 0 < halfForceFactor γ b d F j := by
  rw [halfForceFactor_eq hz]
  exact div_pos hc (mul_pos (by positivity) (pow_pos (mul_pos (finiteDoublingWaistScale_pos _ _) ((referenceData_weights_pos z).2 j)) 2))


end

/-- **The factors are positive and continuous** on the ball of forces, for small `d`. -/
theorem forceFactors_continuousOn (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    (∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → (∀ i, 0 < fullForceFactor γ b d F i) ∧ ∀ j, 0 < halfForceFactor γ b d F j) ∧
    ContinuousOn (fullForceFactor γ b d) (closedBall 0 (d ^ 2)) ∧ ContinuousOn (halfForceFactor γ b d) (closedBall 0 (d ^ 2)) := by
  obtain ⟨_, _, _, rfl, _, _, _, pole⟩ := forceBall_boundaryWaist_log_scale γ b
  filter_upwards [referenceLift_continuousOn γ b, pole, eventually_small_holes γ b one_pos] with d hl pole hc
  have pos (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) : (∀ i, 0 < fullForceFactor γ b d F i) ∧ ∀ j, 0 < halfForceFactor γ b d F j := by
    obtain ⟨z, hz, -⟩ := pole F hF
    exact ⟨fullForceFactor_pos hz hc.1 hc.2.1, halfForceFactor_pos hz hc.1⟩
  have ne {x y : ℝ} (h : 0 < x / y) : y ≠ 0 := fun e => by simp [e] at h
  refine ⟨pos, continuousOn_pi.mpr fun i => ?_, continuousOn_pi.mpr fun j => ?_⟩
  · have a : ContinuousOn (fun F => ((referenceLift γ b d F).1 i).1) (closedBall 0 (d ^ 2)) := (by fun_prop : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => (P.1 i).1).comp_continuousOn hl
    have w : ContinuousOn (fun F => (referenceLift γ b d F).2.2.1 i) (closedBall 0 (d ^ 2)) := (by fun_prop : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => P.2.2.1 i).comp_continuousOn hl
    exact (continuousOn_const.mul (Real.continuous_cosh.comp_continuousOn a)).div (continuousOn_const.mul ((continuousOn_const.mul w).pow 2)) fun F hF => ne ((pos F (mem_closedBall_zero_iff.mp hF)).1 i)
  · have w : ContinuousOn (fun F => (referenceLift γ b d F).2.2.2.1 j) (closedBall 0 (d ^ 2)) := (by fun_prop : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => P.2.2.2.1 j).comp_continuousOn hl
    exact continuousOn_const.div (continuousOn_const.mul ((continuousOn_const.mul w).pow 2)) fun F hF => ne ((pos F (mem_closedBall_zero_iff.mp hF)).2 j)


end Steklov.Realization.Analytic
