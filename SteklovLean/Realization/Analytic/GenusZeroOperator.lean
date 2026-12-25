module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.StackGraphChart

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! **prop:operator for the doubling with genus zero: the estimate and the inverse.** -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_daa3db27_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {b : ℕ}

/-- The errors of the pieces are at most `E √τ xᵖ`, `x = 1/d`, `|log τ| = Γ x`. -/
theorem genusZero_error_bounds {q x Γ C₁ C₂ C₃ B : ℝ} (hq : 0 ≤ q) (hx : 1 ≤ x) (hΓ : 0 ≤ Γ) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (hB : 0 ≤ B) (N : ℕ) :
    let E := C₁ + C₃ * (C₂ * Γ + 5 / 2) + B * Γ
    0 ≤ E ∧ C₁ * q ≤ E * q * x ^ (N + 22) ∧ C₃ * (C₂ * (q * (Γ * x)) + 5 / 2 * q) ≤ E * q * x ^ (N + 22) ∧ B * x ^ N * (q * (Γ * x) * x ^ 21) ≤ E * q * x ^ (N + 22) := by
  intro E
  have p1 : 1 ≤ x ^ (N + 22) := one_le_pow₀ hx
  have p2 : x ≤ x ^ (N + 22) := le_self_pow₀ hx (by omega)
  have x0 : 0 ≤ x := by linarith
  have hE : 0 ≤ E := by positivity
  have t1 : 0 ≤ C₁ * q * x ^ (N + 22) := by positivity
  have t2 : 0 ≤ C₃ * (C₂ * Γ + 5 / 2) * q * x ^ (N + 22) := by positivity
  have t3 : 0 ≤ B * Γ * q * x ^ (N + 22) := by positivity
  have e : E * q * x ^ (N + 22) = C₁ * q * x ^ (N + 22) + C₃ * (C₂ * Γ + 5 / 2) * q * x ^ (N + 22) + B * Γ * q * x ^ (N + 22) := by ring
  refine ⟨hE, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left p1 (mul_nonneg h1 hq)
    linarith
  · have a1 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ C₃ * C₂ * Γ * q by positivity)
    have a2 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ C₃ * (5 / 2) * q by positivity)
    linarith
  · have : B * x ^ N * (q * (Γ * x) * x ^ 21) = B * Γ * q * x ^ (N + 22) := by ring
    linarith


end Steklov.Realization.Analytic
