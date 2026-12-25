module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalEndConvex
public import SteklovLean.Realization.Analytic.HolePolarChord
public import SteklovLean.Realization.Analytic.NeckHalfCircleFold

@[expose] public section

/-! The WHOLE half-cut, including both endpoints, lies in the actual
closed filled end at a boundary centre. No full-circle interior gap. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3e5797ef_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePolarPoint_half_mem_end {d k R : ℝ} (hk : 0<k) (hR : 0≤R)
    (base : ℝ×ℝ) (hbase : base.1=filledDoublingA d) (x : NeckHalfAngle) :
    holePolarPoint R 1 (x.val : AddCircle (2*Real.pi))∈filledDoublingComplexEndDomain d k base := by
  rw [mem_filledDoublingComplexEndDomain_iff hk,hbase,sub_self,mul_zero]
  change 0≤R*1*circleCosine (2*Real.pi) 1 (x.val : AddCircle (2*Real.pi))
  rw [circleFirstCosine_real,mul_one]
  exact mul_nonneg hR (Real.cos_nonneg_of_mem_Icc x.property)

end Steklov.Realization.Analytic
