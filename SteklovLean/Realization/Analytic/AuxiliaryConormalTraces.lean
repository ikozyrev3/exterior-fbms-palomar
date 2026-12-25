module

public import SteklovLean.Realization.Analytic.CoefficientComparison

@[expose] public section

/-! **lem:conormal for an arbitrary surface that meets the sphere orthogonally.** In the collar `1 ≤ |x| ≤ 2` the auxiliary metric is
`g_A = |x|⁻² g_E`. In an adapted half strip `(v, φ)`, `φ ∈ [-π/2, π/2]`, with the edges `φ = ±π/2` on the unit sphere, the traces on a cut
`{v = v₀}` of a function with the Neumann condition satisfy the endpoint conditions of `T²_H` (values) and `T¹_H` (auxiliary conormal derivative). -/
noncomputable section
open Set
namespace Steklov.Realization.Analytic.Jets

/-- The interval of the angle at a half cut. -/
abbrev HalfAngle : Set ℝ := Icc (-(Real.pi / 2)) (Real.pi / 2)


/-- The space `T^{1,α}_H = {f ∈ C^{1,α}[-π/2, π/2] : f'(±π/2) = 0}`, with a bound `B` of the norm. -/
def InT1 (α B : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ f' : ℝ → ℝ, (∀ t ∈ HalfAngle, HasDerivWithinAt f (f' t) HalfAngle t) ∧ HB HalfAngle (hd α) B f ∧ HB HalfAngle (hd α) B f' ∧
    f' (Real.pi / 2) = 0 ∧ f' (-(Real.pi / 2)) = 0


/-- The scalar product `X_i · X_j` of two entries of the jet of the chart, the values `i = 0` included. -/
def sp (X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (i j : Fin 6) (p : ℝ × ℝ) : ℝ := X 0 i p * X 0 j p + X 1 i p * X 1 j p + X 2 i p * X 2 j p


section Edge
variable {α K v1 v2 : ℝ} {X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ} {w u : Fin 6 → ℝ × ℝ → ℝ}

theorem edge_mem {φ : ℝ} (h : φ = Real.pi / 2 ∨ φ = -(Real.pi / 2)) : φ ∈ HalfAngle := by
  rcases h with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]


end Edge


end Steklov.Realization.Analytic.Jets
