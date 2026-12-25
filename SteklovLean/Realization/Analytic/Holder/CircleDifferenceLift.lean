module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! # A shortest real lift of the actual quotient-circle difference -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_839a3558_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem exists_circle_difference_lift (θ φ : AddCircle (2 * Real.pi)) :
    ∃ h : ℝ, θ-(h : AddCircle (2 * Real.pi)) = φ ∧ |h| = dist θ φ := by
  let z := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (θ-φ)
  have hzlow : -Real.pi < z.val := z.property.1
  have hzhigh : z.val ≤ Real.pi := by
    have hz := z.property.2
    change z.val ≤ -Real.pi + 2*Real.pi at hz
    linarith
  have hzabs : |z.val| ≤ Real.pi := abs_le.mpr ⟨hzlow.le, hzhigh⟩
  have hcoe : (z.val : AddCircle (2 * Real.pi)) = θ-φ :=
    AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := -Real.pi) (y := θ-φ)
  have hn : ‖(z.val : AddCircle (2 * Real.pi))‖ = |z.val| := by
    apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (show 2*Real.pi ≠ 0 by positivity)).mpr
    simpa only [abs_of_pos (show 0 < 2*Real.pi by positivity), mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hzabs
  refine ⟨z.val, ?_, ?_⟩
  · rw [hcoe]
    abel
  · rw [dist_eq_norm, ← hcoe, hn]

end Steklov.Realization.Analytic.Holder
