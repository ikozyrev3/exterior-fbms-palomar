module

public import SteklovLean.Realization.Finite.StackingPhaseSeparation

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Native same/adjacent metric separation is open at EVERY phase configuration. -/
theorem stackingPhaseMetricSeparated_eventually (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (x : StackingFinitePhases n m)
    (delta : ℝ) (hdelta : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v x delta) :
    ∀ᶠ y in 𝓝 x, stackingPhaseMetricSeparated n m v y (delta/2) := by
  have hs : ∀ᶠ y in 𝓝 x, ∀ (i : Fin (m+1)) (j k : Fin (n i.val+1)), j ≠ k →
      delta/2 < dist (stackingShiftedPhase n m v y i j) (stackingShiftedPhase n m v y i k) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hjk))
    · have hc := ((stackingShiftedPhase_continuous n m v i j).dist
          (stackingShiftedPhase_continuous n m v i k)).continuousAt (x := x)
      have hl := lt_trans (half_lt_self hdelta) (hsep.1 i j k hjk)
      exact (hc.eventually (lt_mem_nhds hl)).mono (fun _ h _ => h)
  have ha : ∀ᶠ y in 𝓝 x, ∀ (i : Fin m) (j : Fin (n (i.val+1)+1)) (k : Fin (n i.val+1)),
      delta/2 < dist (stackingShiftedPhase n m v y ⟨i.val+1,by omega⟩ j)
        (stackingShiftedPhase n m v y ⟨i.val,by omega⟩ k) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    have hc := ((stackingShiftedPhase_continuous n m v ⟨i.val+1,by omega⟩ j).dist
      (stackingShiftedPhase_continuous n m v ⟨i.val,by omega⟩ k)).continuousAt (x := x)
    exact hc.eventually (lt_mem_nhds (lt_trans (half_lt_self hdelta) (hsep.2 i j k)))
  exact hs.and ha

/-- Every continuous phase family through a separated configuration retains
one positive native separation throughout a parameter neighbourhood. -/
theorem stackingPhaseMetricSeparated_family {P : Type*} [TopologicalSpace P]
    (z : P) (n : ℕ → ℕ) (m : ℕ) (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (phi : P → StackingFinitePhases n m) (hc : ContinuousAt phi z)
    (delta : ℝ) (hdelta : 0 < delta)
    (hsep : stackingPhaseMetricSeparated n m v (phi z) delta) :
    ∀ᶠ p in 𝓝 z, stackingPhaseMetricSeparated n m v (phi p) (delta/2) :=
  hc.eventually (stackingPhaseMetricSeparated_eventually n m v (phi z) delta hdelta hsep)


end SteklovLean.Realization.Finite
