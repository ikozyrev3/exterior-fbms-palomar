module

public import SteklovLean.CatenoidFourierSynthesis
public import SteklovLean.Realization.Finite.StackingCyclicGaps

@[expose] public section

noncomputable section
open Set
namespace SteklovLean.Realization.Finite

/-- Points chosen strictly inside successive original cyclic gaps are
strictly increasing as real lifts, including the last wrap gap. -/
theorem stackingCyclicPhases_strictMono {N : ℕ} (v z : Fin (N+1) → ℝ)
    (hv : StrictMono v) (hz : ∀ k, z k ∈ Ioo (v k) (stackingCyclicGapRight v k)) :
    StrictMono z := by
  intro k l hkl
  have hklt : k.val+1 < N+1 := by
    have h1 : k.val < l.val := hkl
    have h2 := l.isLt
    omega
  have hnext : (⟨k.val+1,hklt⟩ : Fin (N+1)) ≤ l := by
    change k.val+1 ≤ l.val
    have h1 : k.val < l.val := hkl
    omega
  have hzk : z k < v ⟨k.val+1,hklt⟩ := by
    have h := (hz k).2
    simpa only [stackingCyclicGapRight,dite_eq_left hklt] using h
  exact hzk.trans_le (hv.monotone hnext) |>.trans (hz l).1

/-- All selected lifts lie in one OPEN period starting at the first centre;
this excludes false separation obtained merely from unequal real lifts. -/
theorem stackingCyclicPhases_mem_period {N : ℕ} (v z : Fin (N+1) → ℝ)
    (hv : StrictMono v) (hspan : ∀ j, v j < v 0+2*Real.pi)
    (hz : ∀ k, z k ∈ Ioo (v k) (stackingCyclicGapRight v k)) (k : Fin (N+1)) :
    z k ∈ Ioo (v 0) (v 0+2*Real.pi) := by
  constructor
  · exact (hv.monotone (Fin.zero_le k)).trans_lt (hz k).1
  · have h := (hz k).2
    unfold stackingCyclicGapRight at h
    split_ifs at h with hk
    · exact h.trans (hspan _)
    · exact h

/-- Distinct gaps yield distinct ORIGINAL native circle phases. -/
theorem stackingCyclicPhases_circle_injective {N : ℕ} (v z : Fin (N+1) → ℝ)
    (hv : StrictMono v) (hspan : ∀ j, v j < v 0+2*Real.pi)
    (hz : ∀ k, z k ∈ Ioo (v k) (stackingCyclicGapRight v k)) :
    Function.Injective (fun k => (z k : Real.Angle)) := by
  intro k l h
  have hk := stackingCyclicPhases_mem_period v z hv hspan hz k
  have hl := stackingCyclicPhases_mem_period v z hv hspan hz l
  have he : z k = z l := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (p := 2*Real.pi) (Ioo_subset_Ico_self hk) (Ioo_subset_Ico_self hl)).mp h
  exact (stackingCyclicPhases_strictMono v z hv hz).injective he

/-- Every selected phase is separated from EVERY centre of the preceding
interface on the native circle, including across the wrap cut. -/
theorem stackingCyclicPhases_ne_centres {N : ℕ} (v z : Fin (N+1) → ℝ)
    (hv : StrictMono v) (hspan : ∀ j, v j < v 0+2*Real.pi)
    (hz : ∀ k, z k ∈ Ioo (v k) (stackingCyclicGapRight v k)) (k j : Fin (N+1)) :
    (z k : Real.Angle) ≠ (v j : Real.Angle) := by
  intro h
  have hk := stackingCyclicPhases_mem_period v z hv hspan hz k
  have hj : v j ∈ Ico (v 0) (v 0+2*Real.pi) :=
    ⟨hv.monotone (Fin.zero_le j),hspan j⟩
  have he : z k = v j := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (p := 2*Real.pi) (Ioo_subset_Ico_self hk) hj).mp h
  by_cases hjk : j ≤ k
  · have hh := (hv.monotone hjk).trans_lt (hz k).1
    linarith
  · have hkj : k.val < j.val := by
      have hh : ¬j.val ≤ k.val := hjk
      omega
    have hkn : k.val+1 < N+1 := by have hh := j.isLt; omega
    have hn : (⟨k.val+1,hkn⟩ : Fin (N+1)) ≤ j := by
      change k.val+1 ≤ j.val
      omega
    have hzk : z k < v ⟨k.val+1,hkn⟩ := by
      have hh := (hz k).2
      simpa only [stackingCyclicGapRight,dite_eq_left hkn] using hh
    have hh := hzk.trans_le (hv.monotone hn)
    linarith

end SteklovLean.Realization.Finite


