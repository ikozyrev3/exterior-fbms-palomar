module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.ArticleSeparateClosures

@[expose] public section

/-! Cut sheets inside a filled surface: contractible, with disjoint closures. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {T : ℝ} {J E : Type}

/-- In every filling of the ends of `M` by points the closures of the sheets are
contractible, locally path connected and disjoint, add only filling points, and
cover the filled surface together with the pieces `P`. -/
def filledSheetFamily (M : Set ExteriorAmbient) (sheet : J → Set ExteriorAmbient)
    (P : E → Set ExteriorAmbient) : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [CompactSpace N] [T2Space N] (k : ↥M → N),
    IsEmbedding k → punctureCharts k → DenseRange k →
    let L := fun i => closure (k '' {x | x.val ∈ sheet i})
    (∀ i, sheetPatch ↥(L i)) ∧ (Pairwise fun i j => Disjoint (L i) (L j)) ∧
      ((⋃ i, L i) ∪ ⋃ e, k '' {x | x.val ∈ P e} = univ) ∧
      ∀ i x, k x ∈ L i ↔ x.val ∈ sheet i

/-- Finitely many disjoint cut cylinders joined by compact pieces. -/
theorem cutFamily_filled [Finite J] [Finite E] (v : J → HalfCylinder T → ExteriorAmbient)
    (D : J → Set (HalfCylinder T)) (P : E → Set ExteriorAmbient)
    (hD : ∀ i, IsClosed (D i)) (hb : ∀ i, IsCompact (closure ((D i)ᶜ)))
    (hv : IsClosedEmbedding (fun p : Σ i, ↥(D i) => v p.1 p.2.val))
    (hP : ∀ e, IsCompact (P e))
    (patch : ∀ i, letI := cylinderFilledTopology T; sheetPatch ↥(filledCut (D i)))
    {M : Set ExteriorAmbient} (eq : M = (⋃ i, v i '' D i) ∪ ⋃ e, P e) :
    filledSheetFamily M (fun i => v i '' D i) P := by
  intro N _ _ _ k hk hp dense L
  let S := fun i => {x : ↥M | x.val ∈ v i '' D i}
  have sub (i) : v i '' D i ⊆ M := by
    rw [eq]
    exact (subset_iUnion (fun i => v i '' D i) i).trans subset_union_left
  have sc (i) : IsClosedEmbedding fun x : ↥(D i) => v i x.val :=
    hv.comp (IsClosedEmbedding.sigmaMk (σ := fun k => ↥(D k)) (i := i))
  have cl (i) : IsClosed (S i) := by
    have : IsClosed (v i '' D i) := by
      have := (sc i).isClosed_range
      rwa [show range (fun x : ↥(D i) => v i x.val) = v i '' D i by
        rw [show (fun x : ↥(D i) => v i x.val) = v i ∘ Subtype.val from rfl,range_comp,
          Subtype.range_coe]] at this
    exact this.preimage continuous_subtype_val
  let j (i) (x : ↥(D i)) : ↥M := ⟨v i x.val,sub i ⟨_,x.property,rfl⟩⟩
  have hj (i) : IsClosedEmbedding (j i) :=
    IsClosedEmbedding.of_comp IsEmbedding.subtypeVal (sc i)
  have rj (i) : range (k ∘ j i) = k '' S i := by
    rw [range_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,y.property,rfl⟩
    · rintro ⟨y,hy,e⟩
      exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  refine ⟨fun i => ?_,fun i l hne => ?_,?_,fun i x => ?_⟩
  · let := cylinderFilledTopology T
    obtain ⟨u,_⟩ := filledCut_closure (hD i) (hb i) (hj i) hk hp.1
    rw [rj] at u
    exact sheetPatch.homeomorph (h := patch i) u
  · -- all other sheets on one side, the compact pieces as separating set
    let R := ⋃ m : {m // m ≠ i}, S m
    let K := ⋃ e, {x : ↥M | x.val ∈ P e}
    have hK : IsCompact K := by
      refine isCompact_iUnion fun e => ?_
      apply IsEmbedding.subtypeVal.isCompact_iff.mpr
      rw [show Subtype.val '' {x : ↥M | x.val ∈ P e} = P e by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact hx
        · intro hy
          exact ⟨⟨y,by rw [eq]; exact Or.inr (mem_iUnion.mpr ⟨e,hy⟩)⟩,hy,rfl⟩]
      exact hP e
    have dis : Disjoint (S i) R := by
      rw [disjoint_left]
      rintro x ⟨y,hy,e1⟩ hx
      obtain ⟨⟨m,hm⟩,z,hz,e2⟩ := mem_iUnion.mp hx
      have : (⟨i,⟨y,hy⟩⟩ : Σ i, ↥(D i)) = ⟨m,⟨z,hz⟩⟩ := hv.injective (e1.trans e2.symm)
      exact hm (congrArg Sigma.fst this).symm
    have h := separate_sheet_closures hk hp (S i) R K (cl i)
      (isClosed_iUnion_of_finite fun m : {m // m ≠ i} => cl m.val) dis hK (by
        intro x
        have hx : x.val ∈ (⋃ i, v i '' D i) ∪ ⋃ e, P e := eq.subset x.property
        rcases hx with hx|hx
        · obtain ⟨m,hm⟩ := mem_iUnion.mp hx
          by_cases h : m = i
          · exact Or.inl (Or.inl (h ▸ hm))
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m,h⟩,hm⟩))
        · obtain ⟨e,he⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion.mpr ⟨e,he⟩))
    exact h.mono_right (closure_mono (image_mono
      (subset_iUnion (fun m : {m // m ≠ i} => S m) ⟨l,hne.symm⟩)))
  · apply eq_univ_of_univ_subset
    rw [← dense.closure_range]
    refine closure_minimal ?_ ?_
    · rintro _ ⟨x,rfl⟩
      rcases eq.subset x.property with hx|hx
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact Or.inl (mem_iUnion.mpr ⟨i,subset_closure ⟨x,hi,rfl⟩⟩)
      · obtain ⟨e,he⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨e,x,he,rfl⟩)
    · refine (isClosed_iUnion_of_finite fun i => isClosed_closure).union
        (isClosed_iUnion_of_finite fun e => ?_)
      refine (IsCompact.image ?_ hk.continuous).isClosed
      apply IsEmbedding.subtypeVal.isCompact_iff.mpr
      rw [show Subtype.val '' {x : ↥M | x.val ∈ P e} = P e by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact hx
        · intro hy
          exact ⟨⟨y,by rw [eq]; exact Or.inr (mem_iUnion.mpr ⟨e,hy⟩)⟩,hy,rfl⟩]
      exact hP e
  · have : k ⁻¹' closure (k '' S i) = S i := by
      rw [← hk.closure_eq_preimage_closure_image,(cl i).closure_eq]
    exact (Set.ext_iff.mp this x)

end SteklovLean.Realization.Finite.BridgeScale
