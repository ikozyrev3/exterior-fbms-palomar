module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! A genuine bounded inverse for a small perturbation of a Banach-space
isomorphism, constructed from the norm-convergent Neumann series. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Filter Topology
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def smallPerturbationEquiv (e : X ≃L[ℝ] Y) (R : X →L[ℝ] Y)
    (h : ‖e.symm.toContinuousLinearMap.comp R‖<1) : X ≃L[ℝ] Y :=
  (ContinuousLinearEquiv.ofUnit (Units.oneSub
    (-e.symm.toContinuousLinearMap.comp R) (by simpa only [norm_neg] using h))).trans e

theorem smallPerturbationEquiv_apply (e : X ≃L[ℝ] Y) (R : X →L[ℝ] Y)
    (h : ‖e.symm.toContinuousLinearMap.comp R‖<1) (x : X) :
    smallPerturbationEquiv e R h x=e x+R x := by
  change e ((1-(-e.symm.toContinuousLinearMap.comp R)) x)=_
  simp only [sub_neg_eq_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,sub_neg_eq_add,
    ContinuousLinearEquiv.map_add,ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (fun z => e x+z) (e.apply_symm_apply (R x))

theorem norm_smallPerturbationEquiv_symm_apply_le (e : X ≃L[ℝ] Y) (R : X →L[ℝ] Y)
    (C : ℝ) (hC : 0≤C) (he : ∀ y, ‖e.symm y‖≤C*‖y‖)
    (h : ‖e.symm.toContinuousLinearMap.comp R‖<1) (hsmall : C*‖R‖≤1/2) (y : Y) :
    ‖(smallPerturbationEquiv e R h).symm y‖≤(2*C)*‖y‖ := by
  let x := (smallPerturbationEquiv e R h).symm y
  have hx : e x+R x=y := (smallPerturbationEquiv_apply e R h x).symm.trans
    ((smallPerturbationEquiv e R h).apply_symm_apply y)
  have hid : x=e.symm y-e.symm (R x) := by
    have hy : e x=y-R x := eq_sub_iff_add_eq.mpr hx
    exact (e.symm_apply_apply x).symm.trans
      ((congrArg e.symm hy).trans (e.symm.map_sub y (R x)))
  have hb : ‖x‖≤C*‖y‖+(C*‖R‖)*‖x‖ := by
    calc
      ‖x‖ = ‖e.symm y-e.symm (R x)‖ := congrArg norm hid
      _ ≤ ‖e.symm y‖+‖e.symm (R x)‖ := norm_sub_le _ _
      _ ≤ C*‖y‖+C*‖R x‖ := add_le_add (he y) (he (R x))
      _ ≤ C*‖y‖+C*(‖R‖*‖x‖) := add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (R.le_opNorm x) hC)
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
  change ‖x‖≤_
  nlinarith


/-! The estimates above control only an abstract family of operators. They do
not instantiate the geometric operator or the common broken-space
identifications in the article's `lem:continuity` or `thm:actualinverse`. -/

/- These guards record that the new abstract results use no project axioms. -/


end Steklov.Realization.Analytic
