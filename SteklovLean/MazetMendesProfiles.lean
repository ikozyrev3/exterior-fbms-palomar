module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.MazetMendesProfiles

/-- Radial and height profiles in the isothermal coordinate starting at the boundary. -/
def radius (α t : ℝ) : ℝ := Real.cos α * (Real.cosh t + Real.cos α * Real.sinh t)
def radialVelocity (α t : ℝ) : ℝ := Real.cos α * (Real.sinh t + Real.cos α * Real.cosh t)
def height (α t : ℝ) : ℝ := Real.sin α * (1 + Real.cos α * t)
def scale (α : ℝ) : ℝ := Real.sin α * Real.cos α

theorem radius_derivative (α t : ℝ) : HasDerivAt (radius α) (radialVelocity α t) t := by
  exact ((Real.hasDerivAt_cosh t).add ((Real.hasDerivAt_sinh t).const_mul _)).const_mul _

theorem velocity_derivative (α t : ℝ) : HasDerivAt (radialVelocity α) (radius α t) t := by
  exact ((Real.hasDerivAt_sinh t).add ((Real.hasDerivAt_cosh t).const_mul _)).const_mul _

theorem height_derivative (α t : ℝ) : HasDerivAt (height α) (scale α) t := by
  have h := (((hasDerivAt_id t).const_mul (Real.cos α)).const_add 1).const_mul (Real.sin α)
  convert h using 1 <;> first | rfl | simp [scale]


theorem boundary_radius (α : ℝ) : radius α 0 = Real.cos α := by simp [radius]
theorem boundary_height (α : ℝ) : height α 0 = Real.sin α := by simp [height]

theorem boundary_sphere (α : ℝ) : radius α 0 ^ 2 + height α 0 ^ 2 = 1 := by
  rw [boundary_radius,boundary_height]
  nlinarith [Real.sin_sq_add_cos_sq α]

/-- The meridional velocity equals cos(alpha) times the position at the boundary. -/
theorem boundary_radial_velocity (α : ℝ) :
    radialVelocity α 0 = Real.cos α * radius α 0 := by simp [radialVelocity,radius]

theorem boundary_height_velocity (α : ℝ) : scale α = Real.cos α * height α 0 := by
  simp [scale,height,mul_comm]

/-- The induced meridional and angular metric coefficients coincide. -/
theorem conformal_identity (α t : ℝ) :
    radialVelocity α t ^ 2 + scale α ^ 2 = radius α t ^ 2 := by
  have ht := Real.cosh_sq_sub_sinh_sq t
  have ha := Real.sin_sq_add_cos_sq α
  have he : radius α t ^ 2 - radialVelocity α t ^ 2 =
      Real.cos α ^ 2 * (1 - Real.cos α ^ 2) * (Real.cosh t ^ 2 - Real.sinh t ^ 2) := by
    unfold radius radialVelocity
    ring
  rw [ht] at he
  have hsin : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by linarith
  rw [hsin] at he
  unfold scale
  nlinarith [he]

end SteklovLean.MazetMendesProfiles


