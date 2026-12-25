module

public import SteklovLean.Realization.Finite.ArticleBridgeAssembly
public import SteklovLean.Realization.Finite.ArticleCollarQuotient
public import SteklovLean.Realization.Finite.ArticlePolygonSheetEmbedding

@[expose] public section

/-! Recovering the gluing of parameter domains, with no ambient identifications
in the definition of the equivalence relation. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

inductive sourceSeam {D A : Type} (l r : A → D) :
    D ⊕ (Icc (0:ℝ) 1 × A) → D ⊕ (Icc (0:ℝ) 1 × A) → Prop
  | left (a : A) : sourceSeam l r (.inl (l a)) (.inr (⟨0,by simp⟩,a))
  | right (a : A) : sourceSeam l r (.inl (r a)) (.inr (⟨1,by simp⟩,a))

theorem source_attachment {D A : Type} [TopologicalSpace D] [TopologicalSpace A]
    {S P : Set ExteriorAmbient} {f : D → ExteriorAmbient}
    {F : Icc (0:ℝ) 1 × A → ExteriorAmbient} (l r : A → D)
    (hf : IsClosedEmbedding f) (hs : range f = S)
    (hF : IsClosedEmbedding F) (hP : range F = P)
    (hl : ∀ a, f (l a) = startEdge F a) (hr : ∀ a, f (r a) = endEdge F a)
    (hi : range F ∩ S = range (endEdge F) ∪ range (startEdge F)) :
    ∃ e : Quot (sourceSeam l r) ≃ₜ ↥(S ∪ P),
      (∀ x, (e (Quot.mk _ (.inl x))).val = f x) ∧
      (∀ p, (e (Quot.mk _ (.inr p))).val = F p) := by
  let R := sourceSeam l r
  let g := Sum.elim f F
  have hg (x) : g x ∈ S ∪ P := by
    cases x with
    | inl x => exact Or.inl (hs ▸ mem_range_self (f := f) x)
    | inr p => exact Or.inr (hP ▸ mem_range_self (f := F) p)
  let k := (S ∪ P).codRestrict g hg
  have glue : ∀ x y, R x y → k x = k y := by
    intro x y h
    cases h with
    | left a => exact Subtype.ext (hl a)
    | right a => exact Subtype.ext (hr a)
  let G := Quot.lift k glue
  have cross (x : D) (p) (h : f x = F p) :
      Quot.mk R (.inl x) = Quot.mk R (.inr p) := by
    have hx : f x ∈ range F ∩ S := ⟨⟨p,h.symm⟩,hs ▸ mem_range_self x⟩
    rw [hi] at hx
    rcases hx with ⟨a,e⟩ | ⟨a,e⟩
    · have ep : p = (⟨1,by simp⟩,a) := hF.injective (h.symm.trans e.symm)
      rw [ep,hf.injective (e.symm.trans (hr a).symm)]
      exact Quot.sound (.right a)
    · have ep : p = (⟨0,by simp⟩,a) := hF.injective (h.symm.trans e.symm)
      rw [ep,hf.injective (e.symm.trans (hl a).symm)]
      exact Quot.sound (.left a)
  have bij : Function.Bijective G := by
    constructor
    · intro u v
      obtain ⟨x,rfl⟩ := Quot.exists_rep u
      obtain ⟨y,rfl⟩ := Quot.exists_rep v
      intro h
      have e : g x = g y := congrArg Subtype.val h
      rcases x with x | x <;> rcases y with y | y
      · rw [show x = y from hf.injective e]
      · exact cross x y e
      · exact (cross y x e.symm).symm
      · rw [show x = y from hF.injective e]
    · rintro ⟨y,hy⟩
      rcases hy with h | h
      · rw [← hs] at h
        obtain ⟨x,rfl⟩ := h
        exact ⟨Quot.mk _ (.inl x),rfl⟩
      · rw [← hP] at h
        obtain ⟨p,rfl⟩ := h
        exact ⟨Quot.mk _ (.inr p),rfl⟩
  have cg : Continuous g := hf.continuous.sumElim hF.continuous
  have cG : Continuous G := continuous_quot_lift glue (cg.codRestrict hg)
  have cl : IsClosedMap g := hf.isClosedMap.sumElim hF.isClosedMap
  have clG : IsClosedMap G :=
    IsClosedMap.of_comp_surjective (isQuotientMap_quot_mk (r := R)).surjective
      continuous_quot_mk (cl.codRestrict hg)
  exact ⟨(Equiv.ofBijective G bij).toHomeomorphOfContinuousClosed cG clG,
    fun _ => rfl,fun _ => rfl⟩

variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def collarAtlas.sourceEdge (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (i : Fin 2) (p : Σ _ : V, ↥coreAngles) :
    Σ k, ↥(verticalSheets A τ d k) :=
  ⟨i,h.source i p.1 (collarRay (Real.sqrt τ) p.2),by
    have hr := Real.sqrt_pos.mpr ht
    have hy : collarRay (Real.sqrt τ) p.2 ∈ collarArc (Real.sqrt τ) := by
      rw [← collarRay_range hr]
      exact mem_range_self _
    exact (h.source_retained ht hs i p.1 (collarRay_mem hr p.2)).mpr hy.2⟩

abbrev collarAtlas.sourceAssembly (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) :=
  Quot (sourceSeam (h.sourceEdge ht hs 0) (h.sourceEdge ht hs 1))

def collarAtlas.sourceRim (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) : Set (h.sourceAssembly ht hs) :=
  Quot.mk _ '' ({x | Sum.elim
    (fun p : Σ i, ↥(verticalSheets A τ d i) => (p.2.val.1 : ℝ) = Real.artanh c)
    (fun p : Icc (0:ℝ) 1 × (Σ _ : V, ↥coreAngles) => |p.2.2.val| = Real.pi/2) x})

theorem collarAtlas.source_homeomorph (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) {F : V → RectMap}
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F))
    (ha : ∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j)
    (att : realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
      (fun p : Σ _ : V, ↥coreAngles => startEdge (F p.1) p.2)
      (fun p : Σ _ : V, ↥coreAngles => endEdge (F p.1) p.2)
      (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F))
    (hx : ∀ j, rectangleExterior (F j))
    (hy : ∀ i, ∀ q ∈ verticalSheets A τ d i,
      ‖outerSheet c (doublingSheets τ d A i) q‖ = 1 ↔ (q.1 : ℝ) = Real.artanh c) :
    let M := retainedSheets A τ d ∪ ⋃ j, range (F j)
    ∃ e : h.sourceAssembly ht hs ≃ₜ ↥M,
      (∀ x, (e (Quot.mk _ (.inl x))).val = verticalFamily A τ d x) ∧
      (∀ p, (e (Quot.mk _ (.inr p))).val = bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F p) ∧
      (fun x => (e x).val) ⁻¹' {Z | ‖Z‖ = 1} = h.sourceRim ht hs := by
  intro M
  have hi := attachment_inter
    (fun p => (congrFun (ha p.1).1 p.2).symm ▸ h.arc_retained ht hs p.1 0 p.2)
    (fun p => (congrFun (ha p.1).2 p.2).symm ▸ h.arc_retained ht hs p.1 1 p.2) att
  obtain ⟨e,el,er⟩ := source_attachment (h.sourceEdge ht hs 0) (h.sourceEdge ht hs 1)
    hv (verticalFamily_range A τ d) he (bridgeFamily_range F)
    (fun p => (congrFun (ha p.1).1 p.2).symm) (fun p => (congrFun (ha p.1).2 p.2).symm) hi
  refine ⟨e,el,er,?_⟩
  have H (x) : ‖(e (Quot.mk _ x)).val‖ = 1 ↔ Sum.elim
      (fun p : Σ i, ↥(verticalSheets A τ d i) => (p.2.val.1 : ℝ) = Real.artanh c)
      (fun p : Icc (0:ℝ) 1 × (Σ _ : V, ↥coreAngles) => |p.2.2.val| = Real.pi/2) x := by
    cases x with
    | inl p =>
      rw [el]
      exact hy _ _ p.2.property
    | inr p =>
      rw [er]
      exact (hx p.2.1 (p.1,p.2.2)).2
  ext z
  constructor
  · obtain ⟨x,rfl⟩ := Quot.exists_rep z
    exact fun hz => ⟨x,(H x).mp hz,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact (H x).mpr hx

end SteklovLean.Realization.Finite.BridgeScale
