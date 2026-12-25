module

public import SteklovLean.Realization.Analytic.FilledPhysicalCircleDerivatives

@[expose] public section

/-! Genuine joint C2 regularity of a compatible closed-cylinder jet on the
closed real half-plane, proved by extension of the actual interior derivatives. -/
noncomputable section
open scoped NNReal ContDiff Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem hasFDerivWithinAt_filledUnitLowerCoordinate {a : ℝ} {α : ℝ≥0}
    (E : FilledC2HolderJet a α) (i : Fin 3) (p : ℝ×ℝ) :
    HasFDerivWithinAt (filledUnitCoordinateLift E 0 i.castSucc.castSucc.castSucc)
      (realCoordinateDifferential
        (filledUnitCoordinateLift E 0 (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 p)
        (filledUnitCoordinateLift E 0 (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2 p))
      (Ici a ×ˢ (univ : Set ℝ)) p := by
  let D : ℝ×ℝ → (ℝ×ℝ) →L[ℝ] ℝ := fun q => realCoordinateDifferential
    (filledUnitCoordinateLift E 0 (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 q)
    (filledUnitCoordinateLift E 0 (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2 q)
  have hc : Continuous D :=
    ((continuous_filledUnitCoordinateLift E 0 _).smul continuous_const).add
      ((continuous_filledUnitCoordinateLift E 0 _).smul continuous_const)
  have he := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (f := filledUnitCoordinateLift E 0 i.castSucc.castSucc.castSucc)
    (s := Ioi a ×ˢ (univ : Set ℝ))
    (fun q hq => (hasFDerivAt_filledUnitLowerCoordinate E i hq.1).differentiableAt.differentiableWithinAt)
    ((convex_Ioi a).prod convex_univ) (isOpen_Ioi.prod isOpen_univ)
    (fun q _ => (continuous_filledUnitCoordinateLift E 0 _).continuousAt.continuousWithinAt)
    (show Tendsto (fun q => fderiv ℝ (filledUnitCoordinateLift E 0 i.castSucc.castSucc.castSucc) q)
      (𝓝[Ioi a ×ˢ (univ : Set ℝ)] p) (𝓝 (D p)) from by
        apply (hc.continuousAt.tendsto.mono_left inf_le_left).congr'
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hasFDerivAt_filledUnitLowerCoordinate E i hq.1).fderiv.symm)
  simpa only [closure_prod_eq,closure_Ioi,closure_univ] using he

theorem contDiffOn_filledUnitLowerCoordinate_closed {a : ℝ} {α : ℝ≥0}
    (E : FilledC2HolderJet a α) (i : Fin 3) :
    ContDiffOn ℝ 1 (filledUnitCoordinateLift E 0 i.castSucc.castSucc.castSucc)
      (Ici a ×ˢ (univ : Set ℝ)) := by
  rw [show (1 : ℕ∞ω)=0+1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)]
  refine ⟨by simp,?_,?_⟩
  · exact fun q => realCoordinateDifferential
      (filledUnitCoordinateLift E 0 (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 q)
      (filledUnitCoordinateLift E 0 (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2 q)
  · constructor
    · rw [contDiffOn_zero]
      exact (((continuous_filledUnitCoordinateLift E 0 _).smul continuous_const).add
        ((continuous_filledUnitCoordinateLift E 0 _).smul continuous_const)).continuousOn
    · intro p _
      exact hasFDerivWithinAt_filledUnitLowerCoordinate E i p

theorem contDiffOn_filledUnitHeight_closed {a : ℝ} {α : ℝ≥0}
    (E : FilledC2HolderJet a α) :
    ContDiffOn ℝ 2 (filledUnitCoordinateLift E 0 0) (Ici a ×ˢ (univ : Set ℝ)) := by
  have hg := contDiffOn_filledUnitLowerCoordinate_closed E 1
  have hh := contDiffOn_filledUnitLowerCoordinate_closed E 2
  rw [show (2 : ℕ∞ω)=1+1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)]
  refine ⟨by simp,?_,?_⟩
  · exact fun q => realCoordinateDifferential (filledUnitCoordinateLift E 0 1 q) (filledUnitCoordinateLift E 0 2 q)
  · constructor
    · exact (hg.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
        (hh.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
    · intro p _
      exact hasFDerivWithinAt_filledUnitLowerCoordinate E 0 p

end Steklov.Realization.Analytic
