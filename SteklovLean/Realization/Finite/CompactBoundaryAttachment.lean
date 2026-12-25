module

public import SteklovLean.Realization.Finite.ClosedQuotientHausdorff
public import SteklovLean.Realization.Finite.InjectiveBoundaryAttachment

@[expose] public section

/-! Closed embeddings and separation for attachment along a compact boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite.BoundaryAttachment
variable {B X Y : Type*} [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  (f : B → X) (g : B → Y) (hf : Function.Injective f) (hg : Function.Injective g)
  (hfc : Continuous f) (hgc : Continuous g)

include hfc hgc

/-- Closed sets in the original piece remain closed after attachment. -/
theorem original_isClosedMap : IsClosedMap (original f g hf hg) := by
  intro A hA
  have hq : IsQuotientMap (Quotient.mk (setoid f g hf hg)) :=
    isQuotientMap_quotient_mk'
  apply hq.isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  constructor
  · have he : Sum.inl ⁻¹' (Quotient.mk (setoid f g hf hg) ⁻¹'
        (original f g hf hg '' A)) = A := by
      ext x
      constructor
      · rintro ⟨a, ha, he⟩
        exact (original_injective f g hf hg he) ▸ ha
      · intro hx; exact ⟨x, hx, rfl⟩
    change IsClosed (_ ⁻¹' (Quotient.mk (setoid f g hf hg) ⁻¹' _))
    rw [he]
    exact hA
  · have he : Sum.inr ⁻¹' (Quotient.mk (setoid f g hf hg) ⁻¹'
        (original f g hf hg '' A)) = g '' (f ⁻¹' A) := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨b, hb, hby⟩ := (cross_iff f g hf hg x y).mp hxy
        exact ⟨b, by simpa only [Set.mem_preimage, hb] using hx, hby⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨f b, hb, glue f g hf hg b⟩
    change IsClosed (_ ⁻¹' (Quotient.mk (setoid f g hf hg) ⁻¹' _))
    rw [he]
    exact ((hA.preimage hfc).isCompact.image hgc).isClosed

/-- Closed sets in the attached piece remain closed after attachment. -/
theorem attached_isClosedMap : IsClosedMap (attached f g hf hg) := by
  intro A hA
  have hq : IsQuotientMap (Quotient.mk (setoid f g hf hg)) :=
    isQuotientMap_quotient_mk'
  apply hq.isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  constructor
  · have he : Sum.inl ⁻¹' (Quotient.mk (setoid f g hf hg) ⁻¹'
        (attached f g hf hg '' A)) = f '' (g ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨b, hb, hby⟩ := (cross_iff f g hf hg x y).mp hyx.symm
        exact ⟨b, by simpa only [Set.mem_preimage, hby] using hy, hb⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨g b, hb, (glue f g hf hg b).symm⟩
    change IsClosed (_ ⁻¹' (Quotient.mk (setoid f g hf hg) ⁻¹' _))
    rw [he]
    exact ((hA.preimage hgc).isCompact.image hfc).isClosed
  · have he : Sum.inr ⁻¹' (Quotient.mk (setoid f g hf hg) ⁻¹'
        (attached f g hf hg '' A)) = A := by
      ext y
      constructor
      · rintro ⟨a, ha, he⟩
        exact (attached_injective f g hf hg he) ▸ ha
      · intro hy; exact ⟨y, hy, rfl⟩
    change IsClosed (_ ⁻¹' (Quotient.mk (setoid f g hf hg) ⁻¹' _))
    rw [he]
    exact hA

theorem original_isClosedEmbedding : IsClosedEmbedding (original f g hf hg) :=
  .of_continuous_injective_isClosedMap (original_continuous f g hf hg)
    (original_injective f g hf hg) (original_isClosedMap f g hf hg hfc hgc)

theorem attached_isClosedEmbedding : IsClosedEmbedding (attached f g hf hg) :=
  .of_continuous_injective_isClosedMap (attached_continuous f g hf hg)
    (attached_injective f g hf hg) (attached_isClosedMap f g hf hg hfc hgc)

/-- Closedness of the quotient projection follows from the two piece maps,
without assuming separation of the target. -/
theorem projection_isClosedMap : IsClosedMap (Quotient.mk (setoid f g hf hg)) := by
  intro C hC
  have he : Quotient.mk (setoid f g hf hg) '' C =
      original f g hf hg '' (Sum.inl ⁻¹' C) ∪
      attached f g hf hg '' (Sum.inr ⁻¹' C) := by
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      cases s with
      | inl x => exact Or.inl ⟨x, hs, rfl⟩
      | inr y => exact Or.inr ⟨y, hs, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨Sum.inl x, hx, rfl⟩
      · exact ⟨Sum.inr y, hy, rfl⟩
  rw [he]
  exact (original_isClosedMap f g hf hg hfc hgc _ (hC.preimage continuous_inl)).union
    (attached_isClosedMap f g hf hg hfc hgc _ (hC.preimage continuous_inr))

/-- The actual compact-piece attachment is Hausdorff. -/
theorem hausdorff [CompactSpace X] [CompactSpace Y] : T2Space (Space f g hf hg) :=
  compact_closedQuotient_t2Space _ isQuotientMap_quotient_mk'
    (projection_isClosedMap f g hf hg hfc hgc)

end SteklovLean.Realization.Finite.BoundaryAttachment


