module

public import SteklovLean.Realization.Finite.LowerStripField
public import SteklovLean.Realization.Finite.UniformGeometryActualFieldJets

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.WholeStrip
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {I J : Type*} [Fintype I] [Fintype J] {d : ℝ}

def extension (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (z : ℝ × ℝ) : ℝ :=
  if z.1 < -2 then LowerStrip.field d A ((realizationCriticalHeight d,0)+z)
  else finiteDoublingNormalizedFieldChartLift d A z

theorem target (x : ℝ × ℝ)
    (ht : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d+x.1) :
    finiteInteriorPoleFamilyPhysicalTargetPoint d x =
      (⟨realizationCriticalHeight d+x.1,ht⟩,(x.2 : AddCircle (2*Real.pi))) := by
  apply Prod.ext
  · apply Subtype.ext
    exact max_eq_left ht
  · rfl

theorem overlap (hd : 0 < d) (hd1 : d < 1/2)
    (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (hA : ∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1)
    (z : ℝ × ℝ) (ht : Real.artanh (realizationCriticalParameter d) <
      realizationCriticalHeight d+z.1) :
    extension d A z = finiteDoublingNormalizedFieldChartLift d A z := by
  unfold extension
  split_ifs with hz
  · rw [finiteDoublingNormalizedFieldChartLift,target z ht.le]
    let c := realizationCriticalParameter d
    let t := realizationCriticalHeight d+z.1
    have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
    simp only [LowerStrip.field,Prod.fst_add,Prod.snd_add,zero_add,normalizedFiniteDoublingField]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      have he := BoundaryCollar.field_eq hc.1 hc.2 ht (A.boundaryAngle j)
        (-Real.Angle.toReal (A.boundaryAngle j)+z.2)
      rw [boundaryCylinderPolePullback,dite_eq_left ht.le,LowerStrip.angle] at he
      exact congrArg (A.boundaryWeight j * ·) he
    · apply Finset.sum_congr rfl
      intro i _
      have hs : t < (A.fullPole i).1.1 := by unfold t; linarith [(abs_le.mp (hA i)).1]
      have he := BulkInterior.extension_eq hc.1 hc.2 (A.fullPole i).1.2 ht.le hs
        (-Real.Angle.toReal (A.fullPole i).1.2+z.2)
      exact congrArg (A.fullWeight i * ·) (he.trans (LowerStrip.interior_eq (A.fullPole i) t z.2 ht.le))
  · rfl


open ForceBallField


