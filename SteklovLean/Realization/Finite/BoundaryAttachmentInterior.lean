module

public import SteklovLean.Realization.Finite.InjectiveBoundaryAttachment

@[expose] public section

/-! The original open interior survives attachment with its existing topology.
These results require no compactness or target separation assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite.BoundaryAttachment
variable {B X Y : Type*}
  (f : B → X) (g : B → Y) (hf : Function.Injective f) (hg : Function.Injective g)


/-- Open sets avoiding the attaching image have no new saturation points. -/
theorem original_image_saturation (U : Set X) (hU : Disjoint U (range f)) :
    Quotient.mk (setoid f g hf hg) ⁻¹' (original f g hf hg '' U) = Sum.inl '' U := by
  ext s
  cases s with
  | inl x =>
    constructor
    · rintro ⟨a, ha, he⟩
      have h := original_injective f g hf hg he
      exact ⟨a, ha, congrArg Sum.inl h⟩
    · rintro ⟨a, ha, he⟩
      have h := Sum.inl_injective he
      exact ⟨a, ha, congrArg (original f g hf hg) h⟩
  | inr y =>
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨b, hb, _⟩ := (cross_iff f g hf hg x y).mp he
      exact False.elim ((Set.disjoint_left.mp hU) hx ⟨b, hb⟩)
    · rintro ⟨x, hx, he⟩
      cases he

section Topology
variable [TopologicalSpace X] [TopologicalSpace Y]

theorem original_image_isOpen (U : Set X) (hU : IsOpen U) (hdis : Disjoint U (range f)) :
    IsOpen (original f g hf hg '' U) := by
  have hq : IsQuotientMap (Quotient.mk (setoid f g hf hg)) := isQuotientMap_quotient_mk'
  apply hq.isOpen_preimage.mp
  rw [original_image_saturation f g hf hg U hdis]
  exact isOpenMap_inl U hU


/-- The original inclusion restricted away from the attaching image is an
open embedding, with the original subspace topology. -/
theorem originalInterior_isOpenEmbedding (hclosed : IsClosed (range f)) :
    IsOpenEmbedding (fun x : ↥((range f)ᶜ) => original f g hf hg x) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (original_continuous f g hf hg).comp continuous_subtype_val
  · intro x y h
    exact Subtype.ext (original_injective f g hf hg h)
  · intro U hU
    have he : (fun x : ↥((range f)ᶜ) => original f g hf hg x) '' U =
        original f g hf hg '' (Subtype.val '' U) := by
      rw [Set.image_image]
    rw [he]
    apply original_image_isOpen f g hf hg
    · exact hclosed.isOpen_compl.isOpenMap_subtype_val U hU
    · rw [Set.disjoint_left]
      rintro x ⟨a, ha, rfl⟩ hx
      exact a.2 hx


end Topology
end SteklovLean.Realization.Finite.BoundaryAttachment


