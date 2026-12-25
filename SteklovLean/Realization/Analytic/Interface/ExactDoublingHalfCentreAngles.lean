module

public import SteklovLean.Realization.Analytic.Interface.ExactDoublingFullCentreAngles

@[expose] public section

/-!
# Input interface: exact-doubling half-centre angles

Item (1) of the pinned exact finite-doubling theorem states that the boundary
angles converge to the regular `b`-gon as `d → 0+` (source lines 748--759).
This interface records only that convergence on the actual quotient circle.
It contains no pairwise separation, scale, radius, or lifting conclusion.
-/

open Filter Topology

namespace Steklov.Realization.Analytic.Interface

/-- The exact boundary-centre angles from the zero-force finite-doubling data,
with their article regular-polygon limit. It is proved for the balanced data by `pathHalfAngles` in `Analytic.DoublingInstance`. -/
structure ExactDoublingHalfCentreAngles (b : ℕ) where
  b_pos : 0 < b
  angle : ℝ → Fin b → AddCircle (2 * Real.pi)
  angle_tendsto : ∀ j,
    Tendsto (fun d : ℝ => angle d j) (𝓝[>] (0 : ℝ))
      (𝓝 (articleRegularPolygonAngle b j))

end Steklov.Realization.Analytic.Interface
