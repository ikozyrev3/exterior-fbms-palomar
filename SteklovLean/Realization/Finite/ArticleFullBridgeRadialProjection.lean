module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import SteklovLean.Realization.Finite.ArticleBridgeDefinitions

@[expose] public section

/-! Exact radial control for the horizontal projection of the article's full
bridge. The background graph changes only the vertical coordinate; the normal
correction stays radial in the horizontal plane. -/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Finite


/-- The exact coefficient of the radial horizontal projection of a full
bridge. -/
def articleFullBridgeRadialCoefficient (a k σ : ℝ) (φ : Real.Angle) : ℝ :=
  a * Real.cosh σ -
    ((1 / 4 : ℝ) * k * a ^ 2 * Real.tanh σ * Real.Angle.cos (2 • φ)) /
      Real.cosh σ

/-- The actual full bridge's horizontal point lies on the catenoid radial line,
with this exact signed coefficient. The middle graph is vertical and does not
enter the formula; the later smallness bound makes the coefficient positive. -/
theorem articleFullBridgeMap_horizontal_coordinates
    (a k σ : ℝ) (B : ℝ → ℝ → ℝ) (φ : Real.Angle) :
    articleFullBridgeMap a k B (σ, φ) 0 =
        articleFullBridgeRadialCoefficient a k σ φ * Real.Angle.cos φ ∧
      articleFullBridgeMap a k B (σ, φ) 1 =
        articleFullBridgeRadialCoefficient a k σ φ * Real.Angle.sin φ := by
  constructor
  · simp [articleFullBridgeMap, articleBridgeCatenoid_coord0,
      articleBridgeNormal_coord0, articleFullBridgeRadialCoefficient]
    ring
  · simp [articleFullBridgeMap, articleBridgeCatenoid_coord1,
      articleBridgeNormal_coord1, articleFullBridgeRadialCoefficient]
    ring


end SteklovLean.Realization.Finite
