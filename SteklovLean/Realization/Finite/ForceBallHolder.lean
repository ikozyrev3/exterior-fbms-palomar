module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.UniformGeometryActualFieldJets

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.ForceBallField


/-- A lift change preserves both the physical point and every target jet,
including at the cut in the principal argument. -/
theorem wrap {I J : Type*} [Fintype I] [Fintype J] {d : ℝ}
    (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (x : ℝ × ℝ) (n : ℕ) :
    let y := (x.1,Real.Angle.toReal (x.2 : Real.Angle))
    finiteInteriorPoleFamilyPhysicalTargetPoint d y =
      finiteInteriorPoleFamilyPhysicalTargetPoint d x ∧
    iteratedFDeriv ℝ n (finiteDoublingNormalizedFieldChartLift d A) y =
      iteratedFDeriv ℝ n (finiteDoublingNormalizedFieldChartLift d A) x := by
  intro y
  let a : ℝ × ℝ := (0,y.2 - x.2)
  have shift (z : ℝ × ℝ) : finiteInteriorPoleFamilyPhysicalTargetPoint d (z + a) =
      finiteInteriorPoleFamilyPhysicalTargetPoint d z := by
    apply Prod.ext
    · simp [finiteInteriorPoleFamilyPhysicalTargetPoint,a]
    · change ((z.2 + (y.2 - x.2) : ℝ) : Real.Angle) = (z.2 : Real.Angle)
      rw [Real.Angle.coe_add,Real.Angle.coe_sub]
      simp [y,Real.Angle.coe_toReal]
  have xy : x + a = y := by ext <;> simp [a,y]
  have eq : (fun z => finiteDoublingNormalizedFieldChartLift d A (z + a)) =
      finiteDoublingNormalizedFieldChartLift d A := by
    funext z
    unfold finiteDoublingNormalizedFieldChartLift
    rw [shift]
  rw [← xy]
  refine ⟨shift x,?_⟩
  rw [← iteratedFDeriv_comp_add_right,eq]

variable (γ b : ℕ) [NeZero γ] [NeZero b]


end SteklovLean.Realization.Finite.ForceBallField


