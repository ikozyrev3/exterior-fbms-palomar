module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.CatenoidHarmonicEndData

@[expose] public section

/-! The exact conformal-Killing jet for the article's pinned sphere chart.
The chart denominator, arbitrary axis, pulled-back rotation polynomial, and
its directional derivatives are kept explicit. -/

noncomputable section
namespace Steklov.Realization.Analytic
open SteklovLean.CatenoidHarmonicEndData (dot3)
open Filter Topology

/-- The pinned chart denominator in scalar coordinates. -/
def articleSphereDenominatorCoord (x y z : ℝ) : ℝ :=
  1 - x + (x ^ 2 + y ^ 2 + z ^ 2) / 4

/-- The polynomial extension of the pullback of the arbitrary-axis rotation
through the article chart. It agrees with the actual inverse-differential
pullback at every regular chart point. -/
def articleSphereAxisRotationPullbackCoord
    (a₀ a₁ a₂ x y z : ℝ) : ℝ × ℝ × ℝ :=
  (-a₁ * x * z / 2 + a₂ * x * y / 2,
    a₂ * (1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4) - a₀ * z - a₁ * y * z / 2,
    a₀ * y - a₁ * (1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4) + a₂ * y * z / 2)

/-- The directional derivative of that polynomial field in a direction
`(dx,dy,dz)`, written in coordinates. -/
def articleSphereAxisRotationPullbackCoordDirectionalDerivative
    (a₀ a₁ a₂ x y z dx dy dz : ℝ) : ℝ × ℝ × ℝ :=
  (-a₁ * (dx * z + x * dz) / 2 + a₂ * (dx * y + x * dy) / 2,
    a₂ * (y * dy - x * dx - z * dz) / 2 - a₀ * dz -
      a₁ * (dy * z + y * dz) / 2,
    a₀ * dy - a₁ * (z * dz - x * dx - y * dy) / 2 +
      a₂ * (dy * z + y * dz) / 2)

/-- The conformal potential gradient `∇u` for `exp(2u)=d^{-2}`, namely
`u=-log d`, on the regular chart domain. -/
def articleSphereConformalPotentialGradientCoord
    (x y z : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - x / 2) / articleSphereDenominatorCoord x y z,
    -(y / 2) / articleSphereDenominatorCoord x y z,
    -(z / 2) / articleSphereDenominatorCoord x y z)

/-- The conformal metric density induced by `Xi`. -/
def articleSphereConformalDensityCoord (x y z : ℝ) : ℝ :=
  (articleSphereDenominatorCoord x y z)⁻¹ ^ 2


/-- The graph-direction derivatives of the conformal density. -/
def articleSphereConformalDensityGraphXDerivative
    (x y z px : ℝ) : ℝ :=
  -2 * ((-1 + x / 2) + px * z / 2) /
    articleSphereDenominatorCoord x y z ^ 3

def articleSphereConformalDensityGraphYDerivative
    (x y z py : ℝ) : ℝ :=
  -2 * (y / 2 + py * z / 2) /
    articleSphereDenominatorCoord x y z ^ 3


/-- The pullback rotation differentiates the log conformal scale by the
explicit infinitesimal conformal factor `c`. -/
theorem articleSphereAxisRotationPullbackCoord_dot_potentialGradient
    (a₀ a₁ a₂ x y z : ℝ)
    (hD : articleSphereDenominatorCoord x y z ≠ 0) :
    dot3 (articleSphereAxisRotationPullbackCoord a₀ a₁ a₂ x y z)
        (articleSphereConformalPotentialGradientCoord x y z) =
      -(a₂ * y - a₁ * z) / 2 := by
  simp [articleSphereConformalPotentialGradientCoord, dot3]
  field_simp [hD]
  unfold articleSphereAxisRotationPullbackCoord articleSphereDenominatorCoord
  ring

/-- Along a graph, the two diagonal tangent restrictions of the article
axis-rotation conformal-Killing equation hold exactly. -/
theorem articleSphereAxisRotationPullbackCoord_graph_diagonal_CK
    (a₀ a₁ a₂ x y z px py : ℝ) :
    dot3
        (articleSphereAxisRotationPullbackCoordDirectionalDerivative
          a₀ a₁ a₂ x y z 1 0 px) (1, 0, px) =
        (a₂ * y - a₁ * z) / 2 * (1 + px ^ 2) ∧
    dot3
        (articleSphereAxisRotationPullbackCoordDirectionalDerivative
          a₀ a₁ a₂ x y z 0 1 py) (0, 1, py) =
        (a₂ * y - a₁ * z) / 2 * (1 + py ^ 2) := by
  constructor <;>
    unfold articleSphereAxisRotationPullbackCoordDirectionalDerivative dot3 <;>
    ring

/-- The mixed tangent restriction of the article axis-rotation
conformal-Killing equation holds exactly. -/
theorem articleSphereAxisRotationPullbackCoord_graph_mixed_CK
    (a₀ a₁ a₂ x y z px py : ℝ) :
    dot3
        (articleSphereAxisRotationPullbackCoordDirectionalDerivative
          a₀ a₁ a₂ x y z 1 0 px) (0, 1, py) +
      dot3
        (articleSphereAxisRotationPullbackCoordDirectionalDerivative
          a₀ a₁ a₂ x y z 0 1 py) (1, 0, px) =
      (a₂ * y - a₁ * z) * px * py := by
  unfold articleSphereAxisRotationPullbackCoordDirectionalDerivative dot3
  ring

/-- The graph-direction derivatives of the Xi conformal density are tied to
the actual chart potential gradient, with no frozen centre factor. -/
theorem articleSphereConformalDensityGraphDerivatives_eq_potential
    (x y z px py : ℝ)
    (hD : articleSphereDenominatorCoord x y z ≠ 0) :
    articleSphereConformalDensityGraphXDerivative x y z px =
      2 * articleSphereConformalDensityCoord x y z *
        ((articleSphereConformalPotentialGradientCoord x y z).1 +
          px * (articleSphereConformalPotentialGradientCoord x y z).2.2) ∧
    articleSphereConformalDensityGraphYDerivative x y z py =
      2 * articleSphereConformalDensityCoord x y z *
        ((articleSphereConformalPotentialGradientCoord x y z).2.1 +
          py * (articleSphereConformalPotentialGradientCoord x y z).2.2) := by
  have hD' : 1 - x + (x ^ 2 + y ^ 2 + z ^ 2) / 4 ≠ 0 := by
    simpa [articleSphereDenominatorCoord] using hD
  constructor
  · unfold articleSphereConformalDensityGraphXDerivative
      articleSphereConformalDensityCoord
      articleSphereConformalPotentialGradientCoord
      articleSphereDenominatorCoord
    field_simp [hD']; ring
  · unfold articleSphereConformalDensityGraphYDerivative
      articleSphereConformalDensityCoord
      articleSphereConformalPotentialGradientCoord
      articleSphereDenominatorCoord
    field_simp [hD']; ring


end Steklov.Realization.Analytic


