module

public import SteklovLean.Realization.Finite.StackingGapSeparation

@[expose] public section

noncomputable section
open Set
namespace SteklovLean.Realization.Finite

/-- Select ANY permitted number of DISTINCT original cyclic gaps and their
actual zero-force phases. Native separation is a proved conclusion. -/
theorem stackingCyclicGaps_select_distinct {N M : ℕ} (hcount : M ≤ N+1)
    (v : Fin (N+1) → ℝ) (hv : StrictMono v)
    (hperiod : ∀ j, v j ∈ Ico 0 (2*Real.pi)) :
    ∃ (e : Fin M ↪ Fin (N+1)) (z : Fin M → ℝ),
      Function.Injective (fun j => (z j : Real.Angle)) ∧
      (∀ j k, (z j : Real.Angle) ≠ (v k : Real.Angle)) ∧
      ∀ j, z j ∈ Ioo (v (e j)) (stackingCyclicGapRight v (e j)) ∧
        stackingGapForce v (z j) = 0 ∧
        IsMaxOn (stackingGapPotential v) (Ioo (v (e j)) (stackingCyclicGapRight v (e j))) (z j) := by
  obtain ⟨z,hz⟩ := stackingCyclicGaps_exists_phases v hv hperiod
  have hspan (j : Fin (N+1)) : v j < v 0+2*Real.pi := by
    have h0 : 0 ≤ v 0 := (hperiod 0).1
    have hj : v j < 2*Real.pi := (hperiod j).2
    linarith
  let e : Fin M ↪ Fin (N+1) := Fin.castLEEmb hcount
  refine ⟨e,fun j => z (e j),?_,?_,?_⟩
  · exact (stackingCyclicPhases_circle_injective v z hv hspan (fun k => (hz k).1)).comp e.injective
  · intro j k
    exact stackingCyclicPhases_ne_centres v z hv hspan (fun k => (hz k).1) (e j) k
  · intro j
    exact ⟨(hz (e j)).1,(hz (e j)).2.1,(hz (e j)).2.2.1⟩


end SteklovLean.Realization.Finite


