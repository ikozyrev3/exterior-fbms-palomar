module

public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics Manifold
open scoped Topology Manifold
namespace SteklovLean.Realization.Finite

/-- Elementary quantitative logarithm bound, derived from the actual log
inequalities on both sides of zero. -/
theorem physicalRadius_log_one_add_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hU := abs_le.mp hu
  have hp : 0 < 1 + u := by linarith
  have hhigh := Real.log_le_sub_one_of_pos hp
  have hlow := Real.one_sub_inv_le_log_of_pos hp
  rw [abs_of_nonpos (by linarith : Real.log (1 + u) - u ≤ 0)]
  have he : u - (1 - (1 + u)⁻¹) = u ^ 2 / (1 + u) := by
    field_simp
    ring
  have hb : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 2 * (1 + u) - 1 by linarith)]
  linarith


/-- Relative squared-radius remainder, with removable value zero at the
pole. Its numerator is the ACTUAL normalized geometric projected radius. -/
def physicalRadiusRelativeError (t : ℝ) (h : ℝ × ℝ) : ℝ :=
  ((physicalRadiusNormalizedCoordinates t h).1 ^ 2 + (physicalRadiusNormalizedCoordinates t h).2 ^ 2 -
    physicalRadiusFlatDisplacement h ^ 2 * (1 + Real.tanh t * h.1)) / physicalRadiusFlatDisplacement h ^ 2


/-- The small logarithm argument obtained from the ACTUAL radius ratio. -/
def physicalRadiusLogIncrement (t : ℝ) (h : ℝ × ℝ) : ℝ :=
  Real.tanh t * h.1 + physicalRadiusRelativeError t h

theorem physicalRadiusFlatDisplacement_continuous : Continuous physicalRadiusFlatDisplacement := by
  unfold physicalRadiusFlatDisplacement
  fun_prop


/-- Positivity of the SOURCE flat Euclidean radius off the pole. -/
theorem physicalRadiusFlatDisplacement_pos {h : ℝ × ℝ} (hne : h ≠ (0, 0)) :
    0 < physicalRadiusFlatDisplacement h :=
  lt_of_lt_of_le (norm_pos_iff.mpr hne) (physicalRadiusFlatDisplacement_norm_bounds h).1

/-- Exact logarithmic identity for the ACTUAL original radius on its
punctured positive neighborhood, with all nonzero factors explicit. -/
theorem annulusPhysicalPoleRadius_log_identity {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t theta : ℝ) {h : ℝ × ℝ} (hne : h ≠ (0, 0)) (hr : 0 < annulusPhysicalPoleRadius c t theta h) :
    Real.log (annulusPhysicalPoleRadius c t theta h) - Real.log (physicalRadiusFlatDisplacement h) -
      Real.log (annulusRadius c t) = Real.log (1 + physicalRadiusLogIncrement t h) / 2 := by
  have hd := physicalRadiusFlatDisplacement_pos hne
  have hl := annulusRadius_pos hc hc1 t
  have he : 1 + physicalRadiusLogIncrement t h =
      annulusPhysicalPoleRadius c t theta h ^ 2 /
        (annulusRadius c t ^ 2 * physicalRadiusFlatDisplacement h ^ 2) := by
    unfold physicalRadiusLogIncrement physicalRadiusRelativeError
    rw [annulusPhysicalPoleRadius_sq_normalized hc hc1]
    field_simp [hd.ne', hl.ne']
    ring
  have hh := congrArg Real.log he
  rw [Real.log_div (pow_ne_zero 2 hr.ne') (mul_ne_zero (pow_ne_zero 2 hl.ne') (pow_ne_zero 2 hd.ne')),
    Real.log_mul (pow_ne_zero 2 hl.ne') (pow_ne_zero 2 hd.ne'), Real.log_pow, Real.log_pow, Real.log_pow] at hh
  norm_num at hh
  linarith


end SteklovLean.Realization.Finite


