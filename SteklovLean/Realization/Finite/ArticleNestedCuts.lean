module

public import SteklovLean.Realization.Finite.ArticleFilledSheetCuts
public import SteklovLean.Realization.Finite.ArticleHoleConnectivity

@[expose] public section

/-! Removing the full regions inside a sheet already cut along half bridges. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {Y K : Type} [TopologicalSpace Y] [RegularSpace Y]
  [Finite K] {S T : Set Y} {D : K → Set Y}

def cutSheet (S : Set Y) (R : K → Set Y) :=
  LocallyPathConnectedSpace S ∧
  ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace (ℝ × ℝ) Z] [Nonempty Z]
    (v : ↥S → Z), IsEmbedding v → ∀ W : K → Set Z,
      (∀ k, ∀ x : ↥S, x.val ∈ R k → v x ∈ W k) → detectedByRims (range v) W

theorem nested_closed_cuts (patch : sheetPatch T) (st : S ⊆ T) (cl : IsClosed S)
    (hd : ∀ k, IsClosed (D k)) (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (cov : ∀ x ∈ T, x ∈ S ∨ ∃ k, x ∈ D k)
    (hr : ∀ k, LocallyPathConnectedSpace ↥(S ∩ D k)) :
    cutSheet S (fun k => S ∩ D k) := by
  have ct := patch.1
  have lt := patch.2
  let j : ↥T → Y := Subtype.val
  let P := j ⁻¹' S
  let B := fun k => j ⁻¹' D k
  have cp : IsClosed P := cl.preimage continuous_subtype_val
  have cb (k) : IsClosed (B k) := (hd k).preimage continuous_subtype_val
  have cover (x : ↥T) : x ∈ P ∨ ∃ k, x ∈ B k := cov _ x.property
  have emb : IsEmbedding j := IsEmbedding.subtypeVal
  have sub : S ⊆ range j := fun x hx => ⟨⟨x,st hx⟩,rfl⟩
  have rim (k) : LocallyPathConnectedSpace ↥(P ∩ B k) := by
    have hl := hr k
    exact (emb.homeomorphOfSubsetRange (inter_subset_left.trans sub :
      S ∩ D k ⊆ range j)).symm.locallyPathConnectedSpace
  let e := emb.homeomorphOfSubsetRange sub
  have lp := locallyPathConnected_cuts cp cb cover rim
  refine ⟨e.locallyPathConnectedSpace,?_⟩
  intro Z _ _ _ v hv W hw
  have d : Pairwise fun i k => Disjoint (B i) (B k) :=
    fun _ _ h => (dis h).preimage j
  have hh := closed_cuts_detection cp cb d cover rim (hv.comp e.isEmbedding)
    (R := W) (fun k x hx => hw k (e x) ⟨(e x).property,hx⟩)
  rw [e.surjective.range_comp] at hh
  intro G _ A add hom h
  exact hh.2 A add hom h

theorem embedded_cuts {M : Type} [TopologicalSpace M] {f : M → Y} (hf : IsOpenEmbedding f)
    (A B : Set M) (U : K → Set M) (patch : sheetPatch ↥((f '' Bᶜ)ᶜ))
    (cl : IsClosed A) (ab : A ⊆ B) (comp : ∀ k, IsCompact (closure (U k)))
    [T2Space Y] (dis : Pairwise fun i j => Disjoint (closure (U i)) (closure (U j)))
    (cov : ∀ x ∈ B, x ∈ A ∨ ∃ k, x ∈ U k)
    (rim : ∀ k, A ∩ closure (U k) = frontier (U k))
    (hr : ∀ k, LocallyPathConnectedSpace ↥(frontier (U k))) :
    cutSheet (f '' Aᶜ)ᶜ (fun k => f '' frontier (U k)) := by
  let D := fun k => f '' closure (U k)
  have e (k) : (f '' Aᶜ)ᶜ ∩ D k = f '' frontier (U k) := by
    rw [← rim]
    ext y
    constructor
    · rintro ⟨h,⟨x,hx,rfl⟩⟩
      exact ⟨x,⟨by by_contra hn; exact h ⟨x,hn,rfl⟩,hx⟩,rfl⟩
    rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    refine ⟨?_,x,hx',rfl⟩
    rintro ⟨z,hz,eq⟩
    exact hz (hf.injective eq ▸ hx)
  rw [← funext e]
  refine nested_closed_cuts patch (compl_subset_compl.mpr (image_mono (compl_subset_compl.mpr ab)))
    (hf.isOpenMap _ cl.isOpen_compl).isClosed_compl
    (fun k => ((comp k).image hf.continuous).isClosed) ?_ ?_ ?_
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (dis hij) hx (hf.injective eq ▸ hy)
  · intro y hy
    by_cases h : y ∈ f '' Aᶜ
    · obtain ⟨x,hx,rfl⟩ := h
      have hb : x ∈ B := by by_contra hn; exact hy ⟨x,hn,rfl⟩
      obtain ⟨k,hk⟩ := (cov x hb).resolve_left hx
      exact .inr ⟨k,x,subset_closure hk,rfl⟩
    exact .inl h
  intro k
  rw [e]
  have l := hr k
  exact (hf.isEmbedding.homeomorphImage _).locallyPathConnectedSpace

end SteklovLean.Realization.Finite.BridgeScale
