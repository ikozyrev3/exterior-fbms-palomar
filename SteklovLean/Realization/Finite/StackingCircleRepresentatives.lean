module

public import SteklovLean.Realization.Finite.StackingPhaseOrder

@[expose] public section

noncomputable section
open Set
namespace SteklovLean.Realization.Finite

/-- Canonical one-period representative of an ORIGINAL native circle phase. -/
def stackingCircleRepresentative (v : Real.Angle) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Real.Angle.toReal v)

theorem stackingCircleRepresentative_mem (v : Real.Angle) :
    stackingCircleRepresentative v ∈ Ico 0 (2*Real.pi) :=
  toIcoMod_mem_Ico' Real.two_pi_pos _

theorem stackingCircleRepresentative_coe (v : Real.Angle) :
    (stackingCircleRepresentative v : Real.Angle) = v := by
  unfold stackingCircleRepresentative
  rw [Real.Angle.coe_toIcoMod,Real.Angle.coe_toReal]

theorem stackingCircleRepresentative_injective : Function.Injective stackingCircleRepresentative := by
  intro v w h
  have hh := congrArg (fun x : ℝ => (x : Real.Angle)) h
  simpa only [stackingCircleRepresentative_coe] using hh

/-- Sorted indexing of arbitrary distinct ORIGINAL native circle phases,
with genuine representatives in one period and no change of centre labels. -/
theorem stackingCircle_exists_ordered_equiv {I : Type*} [Fintype I]
    (v : I → Real.Angle) (hinj : Function.Injective v) :
    ∃ e : Fin (Fintype.card I) ≃ I,
      StrictMono (fun k => stackingCircleRepresentative (v (e k))) ∧
      (∀ k, stackingCircleRepresentative (v (e k)) ∈ Ico 0 (2*Real.pi)) ∧
      (∀ k, (stackingCircleRepresentative (v (e k)) : Real.Angle) = v (e k)) := by
  obtain ⟨e,he⟩ := stackingPhase_exists_ordered_equiv (fun i => stackingCircleRepresentative (v i))
    (stackingCircleRepresentative_injective.comp hinj)
  exact ⟨e,he,fun k => stackingCircleRepresentative_mem _,fun k => stackingCircleRepresentative_coe _⟩

end SteklovLean.Realization.Finite


