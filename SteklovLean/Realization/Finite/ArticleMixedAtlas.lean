module

public import SteklovLean.Realization.Finite.ArticleMixedCharts
public import SteklovLean.Realization.Finite.ArticleMixedStrips
public import SteklovLean.Realization.Finite.ArticleSeamCharts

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

theorem mixedEdge_sheet (i : Fin 2) (p) : (mixedEdge h a hc hc1 ht hs i p).1 = i := by
  rcases p with ⟨j|j,φ⟩ <;> rfl

theorem mixedSource_seam_chart {s : ℝ} (ho : openOutside A τ d s) (hu : fullOutside A τ d)
    {M : Set ExteriorAmbient} (e : mixedSource h a hc hc1 ht hs ≃ₜ ↥M)
    (el : ∀ x, (e (Quot.mk _ (.inl x))).val = verticalFamily A τ d x)
    (er : ∀ p, (e (Quot.mk _ (.inr p))).val = bridgeFamilyMap (mixedBridge G F) p)
    (hy : sheetExterior A τ d) (hx : mixedExterior A τ d G F) (i : Fin 2) :
    ∃ g : seamInterval × (Σ j : U ⊕ V, bridgeAngles j) → ↥M, IsOpenEmbedding g ∧
      (∀ p, (g (seamNegative seamOrigin,p)).val =
        verticalFamily A τ d (mixedEdge h a hc hc1 ht hs i p)) ∧
      (∀ t p, ‖(g (t,p)).val‖ = 1 ↔ bridgeRim p) := by
  obtain ⟨f,hf,ef,ifi,bf⟩ := mixed_sheet_strips h a hc hc1 ht hs ho hu i
  let l := mixedEdge h a hc hc1 ht hs 0
  let m := mixedEdge h a hc hc1 ht hs 1
  have make (u : seamInterval × (Σ j : U ⊕ V, bridgeAngles j) → mixedSource h a hc hc1 ht hs)
      (k : seamHalf → Icc (0:ℝ) 1)
      (hn : ∀ t p, u (seamNegative t,p) = Quot.mk _ (.inl (f (t,p))))
      (hp : ∀ t p, u (seamPositive t,p) = Quot.mk _ (.inr (k t,p))) :
      (∀ p, (e (u (seamNegative seamOrigin,p))).val =
        verticalFamily A τ d (mixedEdge h a hc hc1 ht hs i p)) ∧
      (∀ t p, ‖(e (u (t,p))).val‖ = 1 ↔ bridgeRim p) := by
    constructor
    · intro p
      rw [hn,ef,el]
    suffices H : ∀ z, ‖(e (u z)).val‖ = 1 ↔ bridgeRim z.2 from fun t p => H (t,p)
    intro z
    obtain ⟨⟨t,p⟩|⟨t,p⟩,rfl⟩ := (seam_halves (Σ j : U ⊕ V, bridgeAngles j)).surjective z
    · change ‖(e (u (seamNegative t,p))).val‖ = 1 ↔ bridgeRim p
      rw [hn,el]
      exact (hy _ _ (f (t,p)).2.property).2.trans (bf t p)
    change ‖(e (u (seamPositive t,p))).val‖ = 1 ↔ bridgeRim p
    rw [hp,er]
    rcases p with ⟨j|j,φ⟩
    · exact iff_false_intro (ne_of_gt (hx.1 j (k t,φ)))
    exact (hx.2.1 j (k t,φ)).2
  fin_cases i
  · have avoid (p) : m p ∉ range f := by
      rintro ⟨x,ex⟩
      exact zero_ne_one ((ifi x).symm.trans ((congrArg Sigma.fst ex).trans
        (mixedEdge_sheet h a hc hc1 ht hs 1 p)))
    obtain ⟨u,he,hn,hp⟩ := sourceSeam.left_chart l m hf ef avoid
    exact ⟨_,e.isOpenEmbedding.comp he,make u seamStart hn hp⟩
  have avoid (p) : l p ∉ range f := by
    rintro ⟨x,ex⟩
    exact one_ne_zero ((ifi x).symm.trans ((congrArg Sigma.fst ex).trans
      (mixedEdge_sheet h a hc hc1 ht hs 0 p)))
  obtain ⟨u,he,hn,hp⟩ := sourceSeam.right_chart l m hf ef avoid
  exact ⟨_,e.isOpenEmbedding.comp he,make u seamEnd hn hp⟩

theorem mixedAttachment.rimAtlas {s w : ℝ}
    (he : exactHalfFrontier A τ d s) (ho : openOutside A τ d w) (hu : fullOutside A τ d)
    (hm : mixedAttachment A τ d G F)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hy : sheetExterior A τ d) (hx : mixedExterior A τ d G F)
    (ht : 0 < τ) (hs : separateShells A τ) :
    hasRimAtlas (fun z : ↥(mixedSurface A τ d G F) => ‖z.val‖ = 1) := by
  obtain ⟨e,el,er⟩ := mixedAttachment.source h a hc hc1 ht hs hm hv hg hf
  apply hasRimAtlas_of_cover
  intro x
  by_cases hn : x.val ∈ mixedSeams h a hc hc1
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    obtain ⟨g,hg',eg,bg⟩ := mixedSource_seam_chart h a hc hc1 ht hs ho hu e el er hy hx i
    have emb (j : U ⊕ V) := hg'.comp ((IsOpenEmbedding.id (X := seamInterval)).prodMap
      (IsOpenEmbedding.sigmaMk (σ := fun k : U ⊕ V => bridgeAngles k) (i := j)))
    have atEdge (p) (eq : verticalFamily A τ d (mixedEdge h a hc hc1 ht hs i p) = x.val) :
        rimChartAt (fun z : ↥(mixedSurface A τ d G F) => ‖z.val‖ = 1) x := by
      have ex : x = g (seamNegative seamOrigin,p) := Subtype.ext (eq.symm.trans (eg p).symm)
      rw [ex]
      rcases p with ⟨j|j,φ⟩
      · apply (fullStrip_rimChartAt (isOpen_Ioo.isOpenEmbedding_subtypeVal
          (s := Ioo (-1:ℝ) 1)) (fun t => by linarith [t.property.1])
          (seamNegative seamOrigin,φ)).push (emb (.inl j))
        exact fun z => (bg z.1 ⟨.inl j,z.2⟩).symm
      apply (strip_rimChartAt (isOpen_Ioo.isOpenEmbedding_subtypeVal
        (s := Ioo (-1:ℝ) 1)) (seamNegative seamOrigin,φ)).push (emb (.inr j))
      exact fun z => (bg z.1 ⟨.inr j,z.2⟩).symm
    rcases hi with hi|hi
    · obtain ⟨j,φ,eq⟩ := mem_iUnion.mp hi
      exact atEdge ⟨.inl j,φ⟩ ((h.sourceEdge_eq hc hc1 ht i j φ).trans eq)
    obtain ⟨j,φ,eq⟩ := mem_iUnion.mp hi
    exact atEdge ⟨.inr j,φ⟩ eq
  exact mixedAttachment.off_seams h a hc hc1 he hm hv hg hf hy hx x hn ht hs

end SteklovLean.Realization.Finite.BridgeScale
