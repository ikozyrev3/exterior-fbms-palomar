module

public import SteklovLean.Realization.Finite.InjectiveBoundaryAttachment

@[expose] public section

/-! The interior of the attached piece has exactly its preexisting topology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite.BoundaryAttachment
variable {B X Y : Type*}
  (f : B → X) (g : B → Y) (hf : Function.Injective f) (hg : Function.Injective g)

theorem attached_cross_iff (y : Y) (x : X) :
    attached f g hf hg y = original f g hf hg x ↔ ∃ b, g b = y ∧ f b = x := by
  constructor
  · intro h
    obtain ⟨b, hx, hy⟩ := (cross_iff f g hf hg x y).mp h.symm
    exact ⟨b, hy, hx⟩
  · rintro ⟨b, hy, hx⟩
    exact ((cross_iff f g hf hg x y).mpr ⟨b, hx, hy⟩).symm

theorem attached_preimage_original_range :
    attached f g hf hg ⁻¹' range (original f g hf hg) = range g := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb, _⟩ := (attached_cross_iff f g hf hg y x).mp hx.symm
    exact ⟨b, hb⟩
  · rintro ⟨b, rfl⟩
    exact ⟨f b, glue f g hf hg b⟩

/-- Away from the attaching image the attached piece is exactly the
complement of the entire original piece. -/
theorem attached_interior_image :
    attached f g hf hg '' (range g)ᶜ = (range (original f g hf hg))ᶜ := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩ hp
    exact hx (by rw [← attached_preimage_original_range f g hf hg]; exact hp)
  · intro hp
    rcases (cover f g hf hg p).symm with ⟨x, rfl⟩ | h
    · refine ⟨x, ?_, rfl⟩
      intro hx
      apply hp
      rw [← attached_preimage_original_range f g hf hg] at hx
      exact hx
    · exact False.elim (hp h)

/-- Open sets avoiding the attaching image have no new saturation points. -/
theorem attached_image_saturation (U : Set Y) (hU : Disjoint U (range g)) :
    Quotient.mk (setoid f g hf hg) ⁻¹' (attached f g hf hg '' U) = Sum.inr '' U := by
  ext s
  cases s with
  | inr x =>
    constructor
    · rintro ⟨a, ha, he⟩
      have h := attached_injective f g hf hg he
      exact ⟨a, ha, congrArg Sum.inr h⟩
    · rintro ⟨a, ha, he⟩
      have h := Sum.inr_injective he
      exact ⟨a, ha, congrArg (attached f g hf hg) h⟩
  | inl y =>
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨b, hb, _⟩ := (attached_cross_iff f g hf hg x y).mp he
      exact False.elim ((Set.disjoint_left.mp hU) hx ⟨b, hb⟩)
    · rintro ⟨x, hx, he⟩
      cases he

section Topology
variable [TopologicalSpace X] [TopologicalSpace Y]

theorem attached_image_isOpen (U : Set Y) (hU : IsOpen U) (hdis : Disjoint U (range g)) :
    IsOpen (attached f g hf hg '' U) := by
  have hq : IsQuotientMap (Quotient.mk (setoid f g hf hg)) := isQuotientMap_quotient_mk'
  apply hq.isOpen_preimage.mp
  rw [attached_image_saturation f g hf hg U hdis]
  exact isOpenMap_inr U hU


/-- The attached inclusion restricted away from the attaching image is an
open embedding, with the attached subspace topology. -/
theorem attachedInterior_isOpenEmbedding (hclosed : IsClosed (range g)) :
    IsOpenEmbedding (fun x : ↥((range g)ᶜ) => attached f g hf hg x) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (attached_continuous f g hf hg).comp continuous_subtype_val
  · intro x y h
    exact Subtype.ext (attached_injective f g hf hg h)
  · intro U hU
    have he : (fun x : ↥((range g)ᶜ) => attached f g hf hg x) '' U =
        attached f g hf hg '' (Subtype.val '' U) := by
      rw [Set.image_image]
    rw [he]
    apply attached_image_isOpen f g hf hg
    · exact hclosed.isOpen_compl.isOpenMap_subtype_val U hU
    · rw [Set.disjoint_left]
      rintro x ⟨a, ha, rfl⟩ hx
      exact a.2 hx

/-- The range of this open embedding is precisely the complement of the
original piece, rather than an unspecified open subset. -/
theorem attachedInterior_range :
    range (fun x : ↥((range g)ᶜ) => attached f g hf hg x) =
      (range (original f g hf hg))ᶜ := by
  rw [← attached_interior_image f g hf hg]
  ext p
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- The preserved attached interior is homeomorphic to exactly the open
complement of the original piece. -/
def attachedInteriorHomeomorph (hclosed : IsClosed (range g)) :
    ↥((range g)ᶜ) ≃ₜ ↥((range (original f g hf hg))ᶜ) :=
  (attachedInterior_isOpenEmbedding f g hf hg hclosed).isEmbedding.toHomeomorph |>.trans
    (Homeomorph.setCongr (attachedInterior_range f g hf hg))

@[simp] theorem attachedInteriorHomeomorph_val (hclosed : IsClosed (range g))
    (x : ↥((range g)ᶜ)) :
    (attachedInteriorHomeomorph f g hf hg hclosed x : Space f g hf hg) =
      attached f g hf hg x := rfl

end Topology
end SteklovLean.Realization.Finite.BoundaryAttachment


