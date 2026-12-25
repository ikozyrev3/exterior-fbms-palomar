module

public import SteklovLean.Realization.Finite.StackingOrdinaryGap
public import SteklovLean.Realization.Finite.StackingPhaseOrder
public import SteklovLean.Realization.Finite.StackingWrapGap

@[expose] public section

noncomputable section
open Set
namespace SteklovLean.Realization.Finite

/-- Right endpoint of each cyclic gap in the actual ordered phases. -/
def stackingCyclicGapRight {N : ℕ} (v : Fin (N+1) → ℝ) (k : Fin (N+1)) : ℝ :=
  if h : k.val+1 < N+1 then v ⟨k.val+1,h⟩ else v 0+2*Real.pi

/-- EVERY cyclic gap of the original increasing phases has a unique actual
critical maximum, including the wrap gap and the single-centre case. -/
theorem stackingCyclicGap_exists_unique_maximum {N : ℕ} (v : Fin (N+1) → ℝ)
    (hv : StrictMono v) (hperiod : ∀ j, v j ∈ Ico 0 (2*Real.pi))
    (k : Fin (N+1)) :
    ∃ z ∈ Ioo (v k) (stackingCyclicGapRight v k), stackingGapForce v z = 0 ∧
      IsMaxOn (stackingGapPotential v) (Ioo (v k) (stackingCyclicGapRight v k)) z ∧
      ∀ y ∈ Ioo (v k) (stackingCyclicGapRight v k), stackingGapForce v y = 0 → y = z := by
  classical
  unfold stackingCyclicGapRight
  split_ifs with hk
  · have hlt : k < (⟨k.val+1,hk⟩ : Fin (N+1)) := by
      change k.val < k.val+1
      omega
    exact stackingOrdinaryGap_exists_unique_maximum v hperiod (hv hlt) hv.injective
      k ⟨k.val+1,hk⟩ rfl rfl (stackingPhase_consecutive_gap v hv k.val hk)
  · have hbound (j : Fin (N+1)) : v 0 ≤ v j ∧ v j ≤ v k := by
      constructor
      · exact hv.monotone (Fin.zero_le j)
      · apply hv.monotone
        change j.val ≤ k.val
        have hj := j.isLt
        have hkk := k.isLt
        omega
    have hspan : v k-v 0 < 2*Real.pi := by
      have h0 : 0 ≤ v 0 := (hperiod 0).1
      have hk1 : v k < 2*Real.pi := (hperiod k).2
      linarith
    exact stackingWrapGap_exists_unique_maximum v (v 0) (v k) hbound hspan hv.injective k 0 rfl rfl

/-- Choose the actual unique critical phase in EACH of the constructed
cyclic gaps; these are conclusions, not fields of a phase model. -/
theorem stackingCyclicGaps_exists_phases {N : ℕ} (v : Fin (N+1) → ℝ)
    (hv : StrictMono v) (hperiod : ∀ j, v j ∈ Ico 0 (2*Real.pi)) :
    ∃ z : Fin (N+1) → ℝ, ∀ k,
      z k ∈ Ioo (v k) (stackingCyclicGapRight v k) ∧ stackingGapForce v (z k) = 0 ∧
      IsMaxOn (stackingGapPotential v) (Ioo (v k) (stackingCyclicGapRight v k)) (z k) ∧
      ∀ y ∈ Ioo (v k) (stackingCyclicGapRight v k), stackingGapForce v y = 0 → y = z k := by
  choose z hz using (fun k => stackingCyclicGap_exists_unique_maximum v hv hperiod k)
  exact ⟨z,hz⟩

end SteklovLean.Realization.Finite


