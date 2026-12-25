module

public import SteklovLean.Realization.Finite.ArticleMixedConnected
public import SteklovLean.Realization.Finite.ArticleSourceAttachment

@[expose] public section

noncomputable section
open Set Filter Topology
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}
variable {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
variable (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
variable (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)

def fullGraphs.sourceEdge (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < τ) (i : Fin 2) (j : U) (φ : Real.Angle) : Σ k, ↥(verticalSheets A τ d k) :=
  ⟨i,(h hc hc1 i j).choose (fullRay (4*Real.sqrt τ) φ),by
    apply (h hc hc1 i j).choose_spec.choose_spec.2.2.2.2.2
    rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
    exact mem_range_self _⟩

theorem fullGraphs.sourceEdge_eq (i : Fin 2) (j : U) (φ : Real.Angle) :
    verticalFamily A τ d (h.sourceEdge hc hc1 ht i j φ) = h.circle hc hc1 i j φ := by
  apply Eq.symm
  apply (h hc hc1 i j).choose_spec.choose_spec.2.2.2.1
  apply fullCircle_subset (Real.sqrt_pos.mpr ht)
  rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
  exact mem_range_self _

def mixedEdge (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)
    (i : Fin 2) : (Σ j : U ⊕ V, bridgeAngles j) → Σ k, ↥(verticalSheets A τ d k)
  | ⟨.inl j,φ⟩ => h.sourceEdge hc hc1 ht i j φ
  | ⟨.inr j,φ⟩ => a.sourceEdge ht hs i ⟨j,φ⟩

abbrev mixedSource (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ) :=
  Quot (sourceSeam (mixedEdge h a hc hc1 ht hs 0) (mixedEdge h a hc hc1 ht hs 1))

theorem mixedAttachment.source (hm : mixedAttachment A τ d G F)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) :
    ∃ e : mixedSource h a hc hc1 ht hs ≃ₜ ↥(mixedSurface A τ d G F),
      (∀ x, (e (Quot.mk _ (.inl x))).val = verticalFamily A τ d x) ∧
      (∀ p, (e (Quot.mk _ (.inr p))).val = bridgeFamilyMap (mixedBridge G F) p) := by
  let M := bridgeFamilyMap (mixedBridge G F)
  have hl (p) : verticalFamily A τ d (mixedEdge h a hc hc1 ht hs 0 p) = startEdge M p := by
    rcases p with ⟨j|j,φ⟩
    · exact (h.sourceEdge_eq hc hc1 ht 0 j φ).trans (congrFun (hg j).2.1 φ).symm
    exact (congrFun (hf j).1 φ).symm
  have hr (p) : verticalFamily A τ d (mixedEdge h a hc hc1 ht hs 1 p) = endEdge M p := by
    rcases p with ⟨j|j,φ⟩
    · exact (h.sourceEdge_eq hc hc1 ht 1 j φ).trans (congrFun (hg j).2.2.1 φ).symm
    exact (congrFun (hf j).2 φ).symm
  apply source_attachment _ _ hv (verticalFamily_range A τ d) hm.1
    (bridgeFamily_range (mixedBridge G F)) hl hr
  apply attachment_inter _ _ hm.2
  · intro p
    rw [← verticalFamily_range]
    exact ⟨_,hl p⟩
  intro p
  rw [← verticalFamily_range]
  exact ⟨_,hr p⟩

end SteklovLean.Realization.Finite.BridgeScale
