module

public import SteklovLean.Realization.Finite.ArticleHalfSpaceAtlas
public import SteklovLean.Realization.Finite.ArticleMixedExterior
public import SteklovLean.Realization.Finite.ArticleMixedInterior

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

open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts

theorem fullStrip_rimChartAt {X : Type} [TopologicalSpace X] {t : X → ℝ}
    (ho : IsOpenEmbedding t) (hb : ∀ x, -2 < t x) (p : X × Real.Angle) :
    rimChartAt (fun _ : X × Real.Angle => False) p := by
  let f : X → Ici (-2:ℝ) := fun x => ⟨t x,(hb x).le⟩
  have hf : IsOpenEmbedding f := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp ho.isEmbedding,?_⟩
    have e : range f = Subtype.val ⁻¹' range t := by
      ext x
      exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩,by rintro ⟨y,e⟩; exact ⟨y,Subtype.ext e⟩⟩
    rw [e]
    exact ho.isOpen_range.preimage continuous_subtype_val
  let g : X × Real.Angle → HalfCylinder (-2) := Prod.map f id
  have hg : IsOpenEmbedding g := hf.prodMap IsOpenEmbedding.id
  let _ : Nonempty (X × Real.Angle) := ⟨p⟩
  let u := hg.toOpenPartialHomeomorph g
  obtain ⟨a,ha⟩ := exists_boundaryChart (-2) (g p)
  refine ⟨u.trans (boundaryChart (-2) a),⟨?_,ha⟩,?_⟩
  · change p ∈ u.source
    rw [show u.source = univ from hg.toOpenPartialHomeomorph_source g]
    trivial
  intro q _
  rw [OpenPartialHomeomorph.trans_apply,boundaryChart_first_eq_zero_iff]
  exact iff_false_intro (ne_of_gt (hb q.1))

theorem mixedSource_bridge_chart {M : Set ExteriorAmbient}
    (e : mixedSource h a hc hc1 ht hs ≃ₜ ↥M)
    (er : ∀ p, (e (Quot.mk _ (.inr p))).val = bridgeFamilyMap (mixedBridge G F) p)
    (hx : mixedExterior A τ d G F) (t : bridgeTime) (p : Σ j : U ⊕ V, bridgeAngles j) :
    rimChartAt (fun x : ↥M => ‖x.val‖ = 1) (e (Quot.mk _ (.inr (t.val,p)))) := by
  have H (j : U ⊕ V) := e.isOpenEmbedding.comp
    ((sourceSeam.bridge_open (mixedEdge h a hc hc1 ht hs 0) (mixedEdge h a hc hc1 ht hs 1)).comp
      ((IsOpenEmbedding.id (X := bridgeTime)).prodMap
        (IsOpenEmbedding.sigmaMk (σ := fun k : U ⊕ V => bridgeAngles k) (i := j))))
  rcases p with ⟨j|j,φ⟩
  · apply (fullStrip_rimChartAt bridgeTime_open (fun z => by linarith [z.property.1])
      (t,φ)).push (H (.inl j))
    rintro ⟨v,θ⟩
    change False ↔ ‖(e (Quot.mk _ (.inr (v.val,⟨.inl j,θ⟩)))).val‖ = 1
    rw [er]
    exact (iff_false_intro (ne_of_gt (hx.1 j (v.val,θ)))).symm
  apply (strip_rimChartAt bridgeTime_open (t,φ)).push (H (.inr j))
  rintro ⟨v,θ⟩
  change |θ.val| = Real.pi/2 ↔ ‖(e (Quot.mk _ (.inr (v.val,⟨.inr j,θ⟩)))).val‖ = 1
  rw [er]
  exact (hx.2.1 j (v.val,θ)).2.symm

def mixedSeams (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
    (hc : 0 < c) (hc1 : c < 1) : Set ExteriorAmbient :=
  ⋃ i, (⋃ j, range (h.circle hc hc1 i j)) ∪ ⋃ j, range (a.arc i j)

theorem mixedAttachment.off_seams {s : ℝ} (he : exactHalfFrontier A τ d s)
    (hm : mixedAttachment A τ d G F)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hy : sheetExterior A τ d) (hx : mixedExterior A τ d G F)
    (x : mixedSurface A τ d G F) (hn : x.val ∉ mixedSeams h a hc hc1)
    (ht : 0 < τ) (hs : separateShells A τ) :
    rimChartAt (fun z : ↥(mixedSurface A τ d G F) => ‖z.val‖ = 1) x := by
  obtain ⟨e,el,er⟩ := mixedAttachment.source h a hc hc1 ht hs hm hv hg hf
  have seam (i : Fin 2) (p) :
      (e (Quot.mk _ (.inl (mixedEdge h a hc hc1 ht hs i p)))).val ∈ mixedSeams h a hc hc1 := by
    rw [el]
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rcases p with ⟨j|j,φ⟩
    · exact Or.inl (mem_iUnion.mpr ⟨j,φ,(h.sourceEdge_eq hc hc1 ht i j φ).symm⟩)
    exact Or.inr (mem_iUnion.mpr ⟨j,φ,rfl⟩)
  obtain ⟨z,rfl⟩ := e.surjective x
  rcases sourceSeam.cover (mixedEdge h a hc hc1 ht hs 0) (mixedEdge h a hc hc1 ht hs 1) z with
    ⟨q,hq,rfl⟩|⟨t,ht',p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · have hu := mixedEdge_interior h a hc hc1 ht hs he q hq
    let u : ↥(interior (verticalSheets A τ d q.1)) := ⟨q.2.val,hu⟩
    have hi := e.isOpenEmbedding.comp (mixedSource_inner_open h a hc hc1 ht hs q.1)
    apply (cylinder_rimChartAt isOpen_interior u).push hi
    intro w
    change _ ↔ ‖(e (Quot.mk _ (.inl (innerSheet A τ d q.1 w)))).val‖ = 1
    rw [el]
    exact (hy q.1 w.val (interior_subset w.property)).2.symm
  · exact mixedSource_bridge_chart h a hc hc1 ht hs e er hx ⟨t,ht'⟩ p
  · exact (hn (seam 0 p)).elim
  exact (hn (seam 1 p)).elim

end SteklovLean.Realization.Finite.BridgeScale
