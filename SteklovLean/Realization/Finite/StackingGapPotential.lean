module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness

@[expose] public section

noncomputable section
open Set
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual phase potential from the preceding interface at q=0. Real lifts
are chosen on the gap so every phase difference lies in (0,2pi). -/
def stackingGapPotential {I : Type*} [Fintype I] (v : I → ℝ) (t : ℝ) : ℝ :=
  ∑ j, boundaryArticleKernel (4/5) (t-v j)

def stackingGapForce {I : Type*} [Fintype I] (v : I → ℝ) (t : ℝ) : ℝ :=
  ∑ j, deriv (boundaryArticleKernel (4/5)) (t-v j)

theorem stackingGapPotential_hasDerivAt {I : Type*} [Fintype I] (v : I → ℝ)
    (t : ℝ) (ht : ∀ j, t-v j ∈ Ioo 0 (2*Real.pi)) :
    HasDerivAt (stackingGapPotential v) (stackingGapForce v t) t := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  unfold stackingGapPotential stackingGapForce
  apply HasDerivAt.fun_sum
  intro j hj
  have h := ((boundaryArticleKernel_contDiffAt
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) (ht j)).differentiableAt
    (by simp)).hasDerivAt
  convert! h.comp t ((hasDerivAt_id t).sub_const (v j)) using 1 <;> simp

/-- Every genuine gap critical point is nondegenerate: the derivative of
its actual force is the strictly negative sum of original kernel curvatures. -/
theorem stackingGapForce_hasDerivAt_neg {I : Type*} [Fintype I] [Nonempty I]
    (v : I → ℝ) (t : ℝ) (ht : ∀ j, t-v j ∈ Ioo 0 (2*Real.pi)) :
    HasDerivAt (stackingGapForce v)
      (∑ j, deriv (deriv (boundaryArticleKernel (4/5))) (t-v j)) t ∧
    (∑ j, deriv (deriv (boundaryArticleKernel (4/5))) (t-v j)) < 0 := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  constructor
  · unfold stackingGapForce
    apply HasDerivAt.fun_sum
    intro j hj
    have hs := (boundaryArticleKernel_contDiffAt
      (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) (ht j)).derivWithin (m := ∞) (by simp)
    have hd := (hs.differentiableAt (by simp)).hasDerivAt
    convert! hd.comp t ((hasDerivAt_id t).sub_const (v j)) using 1 <;> simp
  · exact Finset.sum_neg (fun j _ =>
      boundaryArticleKernel_four_fifths_second_neg (ht j).1 (ht j).2) Finset.univ_nonempty

end SteklovLean.Realization.Finite


