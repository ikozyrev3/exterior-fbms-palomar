module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.Holder.IntervalJetValueExt
public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity
public import SteklovLean.Realization.Analytic.NeckHalfC1Restriction
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

@[expose] public section

/-! The trace problem of lem:sheet for a sheet all of whose holes are half holes. Given one monopole for each centre and
lifts from each cut, with traces known up to errors `ε`, every value trace is attained by a combination of them, and the
derivative trace is `-𝒢⁻¹ 𝗆 + |∂_φ| 𝖿` up to an explicit multiple of `ε`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_47b3529f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The point with angle `x` on the cut of radius `r` around `(a, θ1)`. -/
def cutPoint (d θ1 r : ℝ) (x : NeckHalfAngle) : ℝ × ℝ :=
  filledPhysicalRadialCurve (filledDoublingScale d (filledDoublingA d)) (filledDoublingA d, θ1)
    (x.val : AddCircle (2 * Real.pi)) r


/-- One-sided radial differentiability at the cut. -/
def CutDifferentiable (d θ1 R : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : NeckHalfAngle, DifferentiableWithinAt ℝ (fun r => u (cutPoint d θ1 r x)) (Ici R) R

theorem cutPoint_mem {d θ1 r : ℝ} (hk : 0 < filledDoublingScale d (filledDoublingA d)) (hr : 0 ≤ r) (x : NeckHalfAngle) :
    filledDoublingA d ≤ (cutPoint d θ1 r x).1 := by
  change filledDoublingA d ≤ filledDoublingA d + r * 1 * circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) /
    filledDoublingScale d (filledDoublingA d)
  rw [circleFirstCosine_real, mul_one]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hr (Real.cos_nonneg_of_mem_Icc x.property)) hk.le)


/-- Readings of the value traces and of the derivative traces. -/
def halfValueReading (α : ℝ≥0) : HalfNeumannC2Jet α →ₗ[ℝ] (NeckHalfAngle → ℝ) where
  toFun V := fun x => V.val.val.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def halfNormalReading (α : ℝ≥0) : HalfIntervalC1Jet α →ₗ[ℝ] (NeckHalfAngle → ℝ) where
  toFun W := fun x => W.val.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem halfValueReading_injective (α : ℝ≥0) : Function.Injective (halfValueReading α) := fun _ _ h =>
  Subtype.ext (intervalJet_ext_value (by linarith [Real.pi_pos]) _ _ fun x => congrFun h x)

theorem halfNormalReading_injective (α : ℝ≥0) : Function.Injective (halfNormalReading α) := fun _ _ h =>
  intervalC1Jet_ext_value (by linarith [Real.pi_pos]) _ _ fun x => congrFun h x

/-- The constant one as a derivative trace. -/
def halfOneC1Jet (α : ℝ≥0) : HalfIntervalC1Jet α :=
  ⟨(BoundedContinuousFunction.const NeckHalfAngle 1, 0), by
    intro x y
    change (1 : ℝ) - 1 = intervalIntegralCLM _ x.val y.val 0
    simp⟩

theorem norm_halfOneC1Jet_le (α : ℝ≥0) : ‖halfOneC1Jet α‖ ≤ 1 := by
  change max ‖BoundedContinuousFunction.const NeckHalfAngle (1 : ℝ)‖ ‖(0 : Source NeckHalfAngle α)‖ ≤ 1
  rw [norm_zero]
  exact max_le ((BoundedContinuousFunction.norm_const_le _).trans (by simp)) zero_le_one


end Steklov.Realization.Analytic
