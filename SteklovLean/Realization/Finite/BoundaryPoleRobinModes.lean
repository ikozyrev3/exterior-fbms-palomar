module

public import SteklovLean.Realization.Finite.BoundaryRobinTruncations

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The radial Robin residual of a single native boundary coefficient
at an arbitrary height, with the boundary parameter held fixed. -/
theorem boundaryPoleCoefficient_robin_at {c t : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) :
    deriv (boundaryPoleCoefficient c n) t - c * boundaryPoleCoefficient c n t =
      Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
        (1 + (radialW t - c) * ((n : ℝ) + radialW t + 2*c) / greenModeNu c n) := by
  rw [(boundaryPoleCoefficient_hasDerivAt c n t).deriv,
    (greenDecayingMode_derivative c n t).deriv]
  unfold boundaryPoleCoefficient
  rw [greenDecayingMode_formula]
  have hν := (greenModeNu_pos hc hn).ne'
  field_simp
  dsimp [greenModeNu, criticality]
  ring

end SteklovLean.Realization.Finite


