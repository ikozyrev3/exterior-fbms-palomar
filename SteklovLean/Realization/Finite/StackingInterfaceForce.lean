module

public import SteklovLean.Realization.Finite.GenusZeroForces
public import SteklovLean.Realization.Finite.StackingFields

@[expose] public section

noncomputable section
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Native derivative of an actual other-pole boundary field, expressed in
real representatives of the original angular difference. -/
theorem stackingOtherPole_hasDerivAt (v w : Real.Angle) (hne : w ≠ v) :
    HasDerivAt (fun phi : ℝ => boundaryCylinderPoleFieldExtension (4/5) v
      (boundaryCylinderPoint (4/5) (w+(phi : Real.Angle))))
      (deriv (boundaryArticleKernel (4/5)) (Real.Angle.toReal w-Real.Angle.toReal v)) 0 := by
  have hd := ((boundaryCylinderPoleFieldExtension_boundary_contDiffAt
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) v w hne).differentiableAt
    (by simp)).hasDerivAt
  have he := boundaryOtherSource_trace_deriv_real_difference
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1)
    (Real.Angle.toReal v) (Real.Angle.toReal w) (by simpa using hne)
  simp only [Real.Angle.coe_toReal] at he
  exact hd.congr_deriv he

/-- Exact source derivative of a neighbouring active interface sum. The
inactive endpoint fields have derivative zero without separation assumptions. -/
theorem stackingInterfaceField_trace_hasDerivAt (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (i : ℕ) (v : Real.Angle)
    (hsep : 0 < i ∧ i < ell → ∀ j, v ≠ angle i j) :
    HasDerivAt (fun phi : ℝ => stackingInterfaceField ell n angle waist i
      (boundaryCylinderPoint (4/5) (v+(phi : Real.Angle))))
      (if 0 < i ∧ i < ell then ∑ j : Fin (n i), waist i j *
        deriv (boundaryArticleKernel (4/5))
          (Real.Angle.toReal v-Real.Angle.toReal (angle i j)) else 0) 0 := by
  classical
  by_cases hi : 0 < i ∧ i < ell
  · simp only [stackingInterfaceField,ite_eq_left hi]
    exact HasDerivAt.fun_sum (fun j _ =>
      (stackingOtherPole_hasDerivAt (angle i j) v (hsep hi j)).const_mul _)
  · simp only [stackingInterfaceField,ite_eq_right hi]
    exact hasDerivAt_const 0 0

end SteklovLean.Realization.Finite


