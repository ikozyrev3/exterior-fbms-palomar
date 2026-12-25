module

public import SteklovLean.Realization.Finite.GenusZeroForces
public import SteklovLean.Realization.Finite.OpenIntervalMaximum
public import SteklovLean.Realization.Finite.StackingGapLifts

@[expose] public section

noncomputable section
open Set
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Potential is unchanged by ANY representative change preserving the
original native circle centres, even at assigned pole values. -/
theorem stackingGapPotential_eq_of_coe_eq {I : Type*} [Fintype I]
    (v w : I → ℝ) (h : ∀ j, (v j : Real.Angle) = (w j : Real.Angle)) (t : ℝ) :
    stackingGapPotential v t = stackingGapPotential w t := by
  unfold stackingGapPotential
  apply Finset.sum_congr rfl
  intro j hj
  apply boundaryArticleKernel_eq_of_coe_eq
  simp only [Real.Angle.coe_sub,h j]

/-- The actual original kernel force is likewise independent of real lifts. -/
theorem stackingGapForce_eq_of_coe_eq {I : Type*} [Fintype I]
    (v w : I → ℝ) (h : ∀ j, (v j : Real.Angle) = (w j : Real.Angle)) (t : ℝ) :
    stackingGapForce v t = stackingGapForce w t := by
  unfold stackingGapForce
  apply Finset.sum_congr rfl
  intro j hj
  apply boundaryArticleKernel_deriv_eq_of_coe_eq
  simp only [Real.Angle.coe_sub,h j]

/-- The unique actual critical maximum in an ordinary empty gap is a
conclusion about the ORIGINAL potential and force, not just adapted lifts. -/
theorem stackingOrdinaryGap_exists_unique_maximum {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) {a b : ℝ} (hv : ∀ j, v j ∈ Ico 0 (2*Real.pi))
    (hab : a < b) (hinj : Function.Injective v) (jl jr : I)
    (hl : v jl = a) (hr : v jr = b) (hgap : ∀ j, v j ≤ a ∨ b ≤ v j) :
    ∃ z ∈ Ioo a b, stackingGapForce v z = 0 ∧
      IsMaxOn (stackingGapPotential v) (Ioo a b) z ∧
      ∀ y ∈ Ioo a b, stackingGapForce v y = 0 → y = z := by
  have ha : 0 ≤ a := hl ▸ (hv jl).1
  have hb : b < 2*Real.pi := hr ▸ (hv jr).2
  obtain ⟨hleft,hright,hlother,hrother⟩ :=
    stackingGapLift_endpoints v hv hab hinj jl jr hl hr hgap
  obtain ⟨z,hz,hzero,hm,hunique⟩ := stackingGapPotential_exists_unique_maximum
    (stackingGapLift v a) a b hab jl jr hleft hright hlother hrother
    (fun t ht j => stackingGapLift_mem_Ioo v hv ha hb ht hgap j)
  have hp (t : ℝ) := stackingGapPotential_eq_of_coe_eq (stackingGapLift v a) v
    (fun j => stackingGapLift_coe v a j) t
  have hf (t : ℝ) := stackingGapForce_eq_of_coe_eq (stackingGapLift v a) v
    (fun j => stackingGapLift_coe v a j) t
  refine ⟨z,hz,?_,?_,?_⟩
  · rw [← hf z]
    exact hzero
  · intro y hy
    change stackingGapPotential v y ≤ stackingGapPotential v z
    rw [← hp y,← hp z]
    exact hm hy
  · intro y hy hforce
    exact hunique y hy (by rw [hf y]; exact hforce)

end SteklovLean.Realization.Finite


