module

public import SteklovLean.Realization.Finite.ArticleSourceAttachment

@[expose] public section

/-! Open pieces of an attachment away from its seams. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds

theorem open_quot_piece {X : Type} [TopologicalSpace X] (R : X → X → Prop)
    {U : Set X} (ho : IsOpen U) (hs : ∀ x y, R x y → x ∉ U ∧ y ∉ U) :
    IsOpenEmbedding (fun x : U => Quot.mk R x.val) := by
  classical
  let g : X → Option X := fun x => if x ∈ U then some x else none
  have hg : ∀ x y, R x y → g x = g y := by
    intro x y h
    simp [g,(hs x y h).1,(hs x y h).2]
  have unique (x : U) (y : X) (h : Quot.mk R x.val = Quot.mk R y) : x.val = y := by
    have e : g x.val = g y := congrArg (Quot.lift g hg) h
    by_cases hy : y ∈ U <;> simp [g,x.property,hy] at e
    exact e
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_quot_mk.comp continuous_subtype_val,fun x y h => Subtype.ext (unique x y h),?_⟩
  intro S hS
  apply (isQuotientMap_quot_mk (r := R)).isOpen_preimage.mp
  have eq : Quot.mk R ⁻¹' ((fun x : U => Quot.mk R x.val) '' S) = Subtype.val '' S := by
    ext y
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x,hx,unique x y e⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  rw [eq]
  exact ho.isOpenEmbedding_subtypeVal.isOpenMap _ hS

theorem open_quot_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : X → X → Prop) {f : Y → X} (hf : IsOpenEmbedding f)
    (hs : ∀ x y, R x y → x ∉ range f ∧ y ∉ range f) :
    IsOpenEmbedding (Quot.mk R ∘ f) :=
  (open_quot_piece R hf.isOpen_range hs).comp hf.isEmbedding.toHomeomorph.isOpenEmbedding

variable {D A : Type} [TopologicalSpace D] [TopologicalSpace A] (l r : A → D)


theorem sourceSeam.bridge_open :
    IsOpenEmbedding (fun p : {t : Icc (0:ℝ) 1 // t.val ∈ Ioo (0:ℝ) 1} × A =>
      Quot.mk (sourceSeam l r) (.inr (p.1.val,p.2))) := by
  have ho : IsOpen {t : Icc (0:ℝ) 1 | t.val ∈ Ioo (0:ℝ) 1} :=
    isOpen_Ioo.preimage continuous_subtype_val
  apply open_quot_map (sourceSeam l r)
    (IsOpenEmbedding.inr.comp (ho.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id))
  intro x y h
  cases h with
  | left a =>
    refine ⟨by simp [mem_range],?_⟩
    rintro ⟨⟨t,b⟩,e⟩
    have ht : t.val.val = 0 := congrArg (fun p => p.1.val) (Sum.inr.inj e)
    exact (ne_of_gt t.property.1) ht
  | right a =>
    refine ⟨by simp [mem_range],?_⟩
    rintro ⟨⟨t,b⟩,e⟩
    have ht : t.val.val = 1 := congrArg (fun p => p.1.val) (Sum.inr.inj e)
    exact (ne_of_lt t.property.2) ht

omit [TopologicalSpace D] [TopologicalSpace A] in
theorem sourceSeam.cover (z : Quot (sourceSeam l r)) :
    (∃ x : D, x ∉ range l ∪ range r ∧ Quot.mk (sourceSeam l r) (.inl x) = z) ∨
    (∃ t : Icc (0:ℝ) 1, t.val ∈ Ioo (0:ℝ) 1 ∧
      ∃ a, Quot.mk (sourceSeam l r) (.inr (t,a)) = z) ∨
    (∃ a, Quot.mk (sourceSeam l r) (.inl (l a)) = z) ∨
    (∃ a, Quot.mk (sourceSeam l r) (.inl (r a)) = z) := by
  obtain ⟨x,rfl⟩ := Quot.exists_rep z
  rcases x with x | ⟨t,a⟩
  · by_cases h : x ∈ range l ∪ range r
    · rcases h with ⟨a,rfl⟩ | ⟨a,rfl⟩
      · exact .inr (.inr (.inl ⟨a,rfl⟩))
      exact .inr (.inr (.inr ⟨a,rfl⟩))
    exact .inl ⟨x,h,rfl⟩
  rcases t.property.1.eq_or_lt with e | h
  · rw [show t = ⟨0,by simp⟩ from Subtype.ext e.symm]
    exact .inr (.inr (.inl ⟨a,Quot.sound (.left a)⟩))
  rcases t.property.2.eq_or_lt with e | h'
  · rw [show t = ⟨1,by simp⟩ from Subtype.ext e]
    exact .inr (.inr (.inr ⟨a,Quot.sound (.right a)⟩))
  exact .inr (.inl ⟨t,⟨h,h'⟩,a,rfl⟩)

end SteklovLean.Realization.Finite.BridgeScale
