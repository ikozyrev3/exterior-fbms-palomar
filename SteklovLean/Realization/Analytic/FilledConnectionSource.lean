module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-! Actual connection multiplier on the entire closed filled end.
Uniform bounds are proved from tanh and are independent of its base. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_a8c3d18a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledConnection_lipschitz {a : ℝ} (p q : FilledCylinder a) :
    |Real.tanh p.1.val-Real.tanh q.1.val|≤dist p q := by
  have hb (t : ℝ) : ‖deriv zeroField t‖≤(1 : ℝ) := by
    rw [(hasDerivAt_zeroField t).deriv,Real.norm_eq_abs]
    exact abs_neckPotential_le t
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x∈(univ : Set ℝ)) => (hasDerivAt_zeroField x).differentiableAt)
    (fun x _ => hb x) convex_univ (mem_univ q.1.val) (mem_univ p.1.val)
  have h' : |Real.tanh p.1.val-Real.tanh q.1.val|≤|p.1.val-q.1.val| := by
    simpa only [Real.norm_eq_abs,one_mul,zeroField] using h
  exact h'.trans (le_max_left _ _)


end Steklov.Realization.Analytic
