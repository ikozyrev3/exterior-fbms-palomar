module

public import SteklovLean.Realization.Finite.StackingFirstPolygon
public import SteklovLean.Realization.Finite.StackingPhaseRecursion
public import SteklovLean.Realization.Finite.StackingPhaseTopology

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite

/-- Actual source zero-ratio phase configuration, in zero-based interface
indices and with b=B+1. The first interface is the literal regular polygon;
all subsequent original native phases are constructed in distinct gaps.
This is limiting phase existence, not the positive-ratio IFT theorem. -/
theorem stacking_exists_source_zero_ratio_configuration (gamma B : ℕ) :
    let n := stackingPhaseCountExcess gamma B
    ∃ phase : (i : ℕ) → Fin (n i+1) → Real.Angle,
      phase 0 = stackingFirstPolygon (n 0+1) ∧ phase 0 0 = 0 ∧
      (∀ j, (∑ k : Fin (n 0+1), deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (phase 0 j)-Real.Angle.toReal (phase 0 k))) = 0) ∧
      (∀ i, Function.Injective (phase i)) ∧
      ∀ i, (∀ j k, phase (i+1) j ≠ phase i k) ∧
        (∀ j, (∑ k : Fin (n i+1), deriv (boundaryArticleKernel (4/5))
          (Real.Angle.toReal (phase (i+1) j)-Real.Angle.toReal (phase i k))) = 0) ∧
        stackingDistinctGapPlacement (phase i) (phase (i+1)) := by
  dsimp only
  obtain ⟨phase,hfirst,hinj,hstep⟩ := stacking_exists_limiting_phase_sequence_with_gaps
    (stackingPhaseCountExcess gamma B) (stackingPhaseCountExcess_nonincreasing gamma B)
    (stackingFirstPolygon (stackingPhaseCountExcess gamma B 0+1))
    (stackingFirstPolygon_injective _)
  refine ⟨phase,hfirst,?_,?_,hinj,hstep⟩
  · rw [hfirst]
    exact stackingFirstPolygon_zero _
  · intro j
    rw [hfirst]
    exact stackingFirstPolygon_force_zero _ j

end SteklovLean.Realization.Finite

