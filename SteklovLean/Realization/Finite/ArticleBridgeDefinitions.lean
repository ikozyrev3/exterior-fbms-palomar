module

public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! Literal local bridge parametrizations from Section 6 of the pinned article.

The base graph and the geometric parameters are kept as explicit inputs.  In
particular, this module defines the actual formula and its source carrier; it
does not assert that the finite matching data construct a graph with the
required estimates, or that the resulting images form a pregluing. -/
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite

def bridgeVerticalAxis : ExteriorAmbient := EuclideanSpace.single 2 1

/-- The literal catenoid of waist `a` in the source's `(σ,φ)` coordinates.
The angular variable of a full bridge is the genuine quotient `Real.Angle`. -/
def articleBridgeCatenoid (a σ : ℝ) (φ : Real.Angle) : ExteriorAmbient :=
  (a * Real.cosh σ * Real.Angle.cos φ) • EuclideanSpace.single 0 1 +
  (a * Real.cosh σ * Real.Angle.sin φ) • EuclideanSpace.single 1 1 +
  (a * σ) • bridgeVerticalAxis

/-- The unit normal appearing in both bridge formulas. -/
def articleBridgeNormal (σ : ℝ) (φ : Real.Angle) : ExteriorAmbient :=
  (-((Real.cosh σ)⁻¹) * Real.Angle.cos φ) • EuclideanSpace.single 0 1 +
  (-((Real.cosh σ)⁻¹) * Real.Angle.sin φ) • EuclideanSpace.single 1 1 +
  Real.tanh σ • bridgeVerticalAxis

@[simp] theorem articleBridgeCatenoid_coord0 (a σ : ℝ) (φ : Real.Angle) :
    articleBridgeCatenoid a σ φ 0 = a * Real.cosh σ * Real.Angle.cos φ := by
  simp [articleBridgeCatenoid, bridgeVerticalAxis]

@[simp] theorem articleBridgeCatenoid_coord1 (a σ : ℝ) (φ : Real.Angle) :
    articleBridgeCatenoid a σ φ 1 = a * Real.cosh σ * Real.Angle.sin φ := by
  simp [articleBridgeCatenoid, bridgeVerticalAxis]

@[simp] theorem articleBridgeCatenoid_coord2 (a σ : ℝ) (φ : Real.Angle) :
    articleBridgeCatenoid a σ φ 2 = a * σ := by
  simp [articleBridgeCatenoid, bridgeVerticalAxis]

@[simp] theorem articleBridgeNormal_coord0 (σ : ℝ) (φ : Real.Angle) :
    articleBridgeNormal σ φ 0 = -((Real.cosh σ)⁻¹) * Real.Angle.cos φ := by
  simp [articleBridgeNormal, bridgeVerticalAxis]

@[simp] theorem articleBridgeNormal_coord1 (σ : ℝ) (φ : Real.Angle) :
    articleBridgeNormal σ φ 1 = -((Real.cosh σ)⁻¹) * Real.Angle.sin φ := by
  simp [articleBridgeNormal, bridgeVerticalAxis]

@[simp] theorem articleBridgeNormal_coord2 (σ : ℝ) (φ : Real.Angle) :
    articleBridgeNormal σ φ 2 = Real.tanh σ := by
  simp [articleBridgeNormal, bridgeVerticalAxis]

@[simp] theorem articleBridgeVerticalAxis_coord2 : bridgeVerticalAxis 2 = 1 := by
  simp [bridgeVerticalAxis]

@[simp] theorem articleBridgeVerticalAxis_coord0 : bridgeVerticalAxis 0 = 0 := by
  simp [bridgeVerticalAxis]

@[simp] theorem articleBridgeVerticalAxis_coord1 : bridgeVerticalAxis 1 = 0 := by
  simp [bridgeVerticalAxis]

/-- The displayed `n_a` in the source has unit norm; this is independent of
the waist `a`. -/
theorem articleBridgeNormal_unit (σ : ℝ) (φ : Real.Angle) :
    ‖articleBridgeNormal σ φ‖ = 1 := by
  have hcosh : Real.cosh σ ≠ 0 := (Real.cosh_pos σ).ne'
  have hsq : ‖articleBridgeNormal σ φ‖ ^ 2 = 1 := by
    calc
      ‖articleBridgeNormal σ φ‖ ^ 2 =
          (Real.cosh σ)⁻¹ ^ 2 *
            (Real.Angle.cos φ ^ 2 + Real.Angle.sin φ ^ 2) + Real.tanh σ ^ 2 := by
        rw [sphereChart_norm_sq_coords, articleBridgeNormal_coord0,
          articleBridgeNormal_coord1, articleBridgeNormal_coord2]
        ring
      _ = (Real.cosh σ)⁻¹ ^ 2 + (Real.sinh σ / Real.cosh σ) ^ 2 := by
        rw [Real.Angle.cos_sq_add_sin_sq, Real.tanh_eq_sinh_div_cosh]
        ring
      _ = 1 := by
        field_simp [hcosh]
        nlinarith [Real.cosh_sq_sub_sinh_sq σ]
  nlinarith [norm_nonneg (articleBridgeNormal σ φ)]

/-- The source's half-neck correction `a(φ)`. -/
def articleBridgeHalfA (φ : ℝ) : ℝ := -Real.cos φ - φ * Real.sin φ

/-- The source's second half-neck correction `e(φ)`. -/
def articleBridgeHalfE (φ : ℝ) : ℝ :=
  (3 / 2 + Real.pi ^ 2 / 8 - φ ^ 2 / 2) * Real.cos φ +
    (3 / 2) * φ * Real.sin φ

/-- The literal spherical correction `U_sph` from the source. -/
def articleBridgeSphereCorrection (σ φ : ℝ) : ℝ :=
  articleBridgeHalfA φ * Real.cosh σ + articleBridgeHalfE φ / Real.cosh σ

/-- The untransformed height vector used in the half-bridge formula. -/
def articleHalfBridgeRaw (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) : ExteriorAmbient :=
  let C := articleBridgeCatenoid a σ (φ : Real.Angle)
  C + B (C 0) (C 1) • bridgeVerticalAxis +
    (a ^ 2 * (articleBridgeSphereCorrection σ φ +
      (1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ))) •
      articleBridgeNormal σ (φ : Real.Angle)

/-- The source's full bridge map on `ℝ × ℝ/(2πℤ)`. -/
def articleFullBridgeMap (a k : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ × Real.Angle) :
    ExteriorAmbient :=
  let C := articleBridgeCatenoid a p.1 p.2
  C + B (C 0) (C 1) • bridgeVerticalAxis +
    ((1 / 4 : ℝ) * k * a ^ 2 * Real.tanh p.1 * Real.Angle.cos (2 • p.2)) •
      articleBridgeNormal p.1 p.2


theorem articleHalfBridgeRaw_coord0 (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) :
    (articleHalfBridgeRaw a k B σ φ) 0 =
      Real.cos φ * (a * Real.cosh σ - a ^ 2 * (Real.cosh σ)⁻¹ *
        (articleBridgeSphereCorrection σ φ +
          (1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ))) := by
  simp only [articleHalfBridgeRaw, articleBridgeCatenoid_coord0,
    articleBridgeNormal_coord0, PiLp.add_apply, PiLp.smul_apply,
    bridgeVerticalAxis, PiLp.single_apply]
  simp
  ring_nf

theorem articleHalfBridgeRaw_coord1 (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) :
    (articleHalfBridgeRaw a k B σ φ) 1 =
      a * Real.cosh σ * Real.sin φ - a ^ 2 * (Real.cosh σ)⁻¹ * Real.sin φ *
        (articleBridgeSphereCorrection σ φ +
          (1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ)) := by
  simp only [articleHalfBridgeRaw, articleBridgeCatenoid_coord1,
    articleBridgeNormal_coord1, PiLp.add_apply, PiLp.smul_apply,
    bridgeVerticalAxis, PiLp.single_apply]
  simp
  ring_nf

/-- The actual horizontal radius of the source's raw half-bridge formula.
It includes both the spherical correction and the prescribed `k` correction;
the arbitrary graph term `B` is vertical and therefore does not enter it. -/
def articleHalfBridgeRawHorizontalRadius (a k σ φ : ℝ) : ℝ :=
  a * Real.cosh σ - a ^ 2 * (Real.cosh σ)⁻¹ *
    (articleBridgeSphereCorrection σ φ +
      (1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ))


theorem articleHalfBridgeRaw_coord2 (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) :
    (articleHalfBridgeRaw a k B σ φ) 2 =
      a * σ + B (a * Real.cosh σ * Real.cos φ) (a * Real.cosh σ * Real.sin φ) +
        a ^ 2 * (articleBridgeSphereCorrection σ φ +
          (1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ)) * Real.tanh σ := by
  simp only [articleHalfBridgeRaw, articleBridgeCatenoid_coord0,
    articleBridgeCatenoid_coord1, articleBridgeCatenoid_coord2,
    articleBridgeNormal_coord2, PiLp.add_apply, PiLp.smul_apply,
    bridgeVerticalAxis, PiLp.single_apply]
  simp


end SteklovLean.Realization.Finite


