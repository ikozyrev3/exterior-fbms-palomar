module

public import SteklovLean.Realization.Finite.StackingCircleRepresentatives
public import SteklovLean.Realization.Finite.StackingGapSelection

@[expose] public section

noncomputable section
open Set
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Relabelled canonical representatives give exactly the force sum over
ORIGINAL native centres in their original labels. -/
theorem stackingGapForce_canonical_reindex {N : ℕ}
    (v : Fin (N+1) → Real.Angle) (e : Fin (N+1) ≃ Fin (N+1)) (t : ℝ) :
    stackingGapForce (fun k => stackingCircleRepresentative (v (e k))) t =
      ∑ j : Fin (N+1), deriv (boundaryArticleKernel (4/5)) (t-Real.Angle.toReal (v j)) := by
  unfold stackingGapForce
  calc
    _ = ∑ k : Fin (N+1), deriv (boundaryArticleKernel (4/5))
        (t-Real.Angle.toReal (v (e k))) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply boundaryArticleKernel_deriv_eq_of_coe_eq
      simp only [Real.Angle.coe_sub,stackingCircleRepresentative_coe,Real.Angle.coe_toReal]
    _ = _ := by
      convert! e.sum_comp (fun j => deriv (boundaryArticleKernel (4/5))
        (t-Real.Angle.toReal (v j))) using 1

/-- Arbitrary distinct ORIGINAL native circle centres admit any permitted
number of distinct-gap zero-force phases, with original labels retained. -/
theorem stackingNativeGaps_select_distinct {N M : ℕ} (hcount : M ≤ N+1)
    (v : Fin (N+1) → Real.Angle) (hinj : Function.Injective v) :
    ∃ (e : Fin (N+1) ≃ Fin (N+1)) (g : Fin M ↪ Fin (N+1)) (z : Fin M → ℝ),
      StrictMono (fun k => stackingCircleRepresentative (v (e k))) ∧
      Function.Injective (fun j => (z j : Real.Angle)) ∧
      (∀ j k, (z j : Real.Angle) ≠ v k) ∧
      ∀ j, z j ∈ Ioo (stackingCircleRepresentative (v (e (g j))))
        (stackingCyclicGapRight (fun k => stackingCircleRepresentative (v (e k))) (g j)) ∧
        (∑ k : Fin (N+1), deriv (boundaryArticleKernel (4/5))
          (z j-Real.Angle.toReal (v k))) = 0 := by
  classical
  obtain ⟨e,he,hperiod,hcoe⟩ : ∃ e : Fin (N+1) ≃ Fin (N+1),
      StrictMono (fun k => stackingCircleRepresentative (v (e k))) ∧
      (∀ k, stackingCircleRepresentative (v (e k)) ∈ Ico 0 (2*Real.pi)) ∧
      (∀ k, (stackingCircleRepresentative (v (e k)) : Real.Angle) = v (e k)) := by
    have hh := stackingCircle_exists_ordered_equiv v hinj
    have hcard : Fintype.card (Fin (N+1)) = N+1 := Fintype.card_fin _
    rw [hcard] at hh
    exact hh
  obtain ⟨g,z,hzinj,hsep,hz⟩ := stackingCyclicGaps_select_distinct hcount
    (fun k => stackingCircleRepresentative (v (e k))) he hperiod
  refine ⟨e,g,z,he,hzinj,?_,?_⟩
  · intro j k
    have hh := hsep j (e.symm k)
    simpa only [stackingCircleRepresentative_coe,e.apply_symm_apply] using hh
  · intro j
    refine ⟨(hz j).1,?_⟩
    rw [← stackingGapForce_canonical_reindex v e (z j)]
    exact (hz j).2.1

end SteklovLean.Realization.Finite


