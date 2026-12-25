module

public import SteklovLean.Realization.Finite.GraphChangePerturbedPoint

@[expose] public section

/-! Normal components in the Euclidean graph chart. -/
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A positively oriented conformal chart normal has the vertical
component prescribed by the graph slope and the conformal factor. -/
theorem articleGraphChange_normal_vertical_component
    (g h : Plane) (k d : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (horth : ∀ w : Plane, inner ℝ h w + k * inner ℝ g w = 0)
    (hnorm : ‖h‖^2 + k^2 = d^2) :
    k = d / Real.sqrt (1 + ‖g‖^2) := by
  have hh := articleGraphChange_normal_horizontal g h k horth
  have hw : 0 < Real.sqrt (1 + ‖g‖^2) := Real.sqrt_pos.2 (by positivity)
  have hw2 : (Real.sqrt (1 + ‖g‖^2))^2 = 1 + ‖g‖^2 :=
    Real.sq_sqrt (by positivity)
  have he : (k * Real.sqrt (1 + ‖g‖^2))^2 = d^2 := by
    rw [hh, norm_smul, Real.norm_eq_abs, abs_neg] at hnorm
    rw [mul_pow, hw2]
    rw [mul_pow, sq_abs] at hnorm
    nlinarith only [hnorm]
  have he' : k * Real.sqrt (1 + ‖g‖^2) = d := by
    nlinarith [mul_nonneg hk hw.le]
  exact (eq_div_iff hw.ne').2 he'


end SteklovLean.Realization.Finite


