module

public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.GenusZeroForces

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite

/-- Weighted native interaction sums of two interfaces cancel when their
roles are exchanged, by the proved odd derivative of the original kernel. -/
theorem stacking_cross_interaction_antisymm {I J : Type*} [Fintype I] [Fintype J]
    (v : I → Real.Angle) (w : J → Real.Angle) (a : I → ℝ) (b : J → ℝ) :
    (∑ i, ∑ j, a i*b j*deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (v i)-Real.Angle.toReal (w j))) =
    -(∑ j, ∑ i, b j*a i*deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (w j)-Real.Angle.toReal (v i))) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have he := boundaryArticleKernel_deriv_neg (4/5)
    (Real.Angle.toReal (v i)-Real.Angle.toReal (w j))
  rw [neg_sub] at he
  rw [he]
  ring

/-- Within one interface the full weighted pair sum vanishes. This is a
consequence of native kernel oddness, not an equilibrium assumption. -/
theorem stacking_same_interaction_sum_zero {I : Type*} [Fintype I]
    (v : I → Real.Angle) (a : I → ℝ) :
    (∑ i, ∑ j, a i*a j*deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (v i)-Real.Angle.toReal (v j))) = 0 := by
  have h := stacking_cross_interaction_antisymm v v a a
  linarith

/-- The own-source term is excluded exactly as in the source force formula;
its diagonal derivative is zero by proved oddness. -/
theorem stacking_same_erased_interaction_sum_zero {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → Real.Angle) (a : I → ℝ) :
    (∑ i, a i * ∑ j ∈ Finset.univ.erase i, a j *
      deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (v i)-Real.Angle.toReal (v j))) = 0 := by
  have hd : deriv (boundaryArticleKernel (4/5)) 0 = 0 := by
    have h := boundaryArticleKernel_deriv_neg (4/5) 0
    simp only [neg_zero] at h
    linarith
  have he (i : I) : (∑ j ∈ Finset.univ.erase i, a j *
      deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (v i)-Real.Angle.toReal (v j))) =
      ∑ j, a j * deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (v i)-Real.Angle.toReal (v j)) := by
    have h := Finset.sum_erase_add (s := Finset.univ)
      (f := fun j => a j * deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (v i)-Real.Angle.toReal (v j))) (Finset.mem_univ i)
    simpa only [sub_self,hd,mul_zero,add_zero] using h
  simp_rw [he,Finset.mul_sum]
  simp_rw [← mul_assoc]
  exact stacking_same_interaction_sum_zero v a

end SteklovLean.Realization.Finite


