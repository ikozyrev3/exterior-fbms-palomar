module

public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.GenusZeroForces

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Genuine second derivatives of the original article kernel are invariant
under native angular representative changes. -/
theorem boundaryArticleKernel_second_eq_of_coe_eq (c theta psi : ℝ)
    (h : (theta : Real.Angle) = (psi : Real.Angle)) :
    deriv (deriv (boundaryArticleKernel c)) theta =
      deriv (deriv (boundaryArticleKernel c)) psi := by
  have he : (fun x : ℝ => deriv (boundaryArticleKernel c) (theta+x)) =
      (fun x : ℝ => deriv (boundaryArticleKernel c) (psi+x)) := by
    funext x
    apply boundaryArticleKernel_deriv_eq_of_coe_eq
    simp only [Real.Angle.coe_add,h]
  have hd := congrArg (fun f : ℝ → ℝ => deriv f 0) he
  simpa only [deriv_comp_const_add,add_zero] using hd

/-- Actual c=4/5 kernel curvature is negative at EVERY nonzero native circle
point, not only at a chosen positive representative. -/
theorem boundaryArticleKernel_four_fifths_second_neg_native {theta : ℝ}
    (hne : (theta : Real.Angle) ≠ 0) :
    deriv (deriv (boundaryArticleKernel (4/5))) theta < 0 := by
  obtain ⟨r,hr,he⟩ := angle_exists_positive_representative (theta : Real.Angle) hne
  rw [boundaryArticleKernel_second_eq_of_coe_eq (4/5) theta r he.symm]
  exact boundaryArticleKernel_four_fifths_second_neg hr.1 hr.2

/-- Every following-interface diagonal slope is strictly negative for any
actual separated native centres of a nonempty preceding interface. -/
theorem stacking_preceding_force_slope_neg {I : Type*} [Fintype I] [Nonempty I]
    (v : I → Real.Angle) (w : Real.Angle) (hsep : ∀ j, w ≠ v j) :
    (∑ j, deriv (deriv (boundaryArticleKernel (4/5)))
      (Real.Angle.toReal w-Real.Angle.toReal (v j))) < 0 := by
  apply Finset.sum_neg _ Finset.univ_nonempty
  intro j hj
  apply boundaryArticleKernel_four_fifths_second_neg_native
  rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  exact sub_ne_zero.mpr (hsep j)


end SteklovLean.Realization.Finite


