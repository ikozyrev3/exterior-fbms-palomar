module

public import SteklovLean.Realization.Finite.ArticleHalfSpaceAtlas
public import SteklovLean.Realization.Finite.ArticleOutsideFamily
public import SteklovLean.Realization.Finite.ArticleSheetInterior
public import SteklovLean.Realization.Finite.HuberConnectedCompactExhaustion

@[expose] public section

/-! The assembled polygon as a topological surface with boundary on the unit sphere. -/
noncomputable section
open Set Filter Topology
open scoped Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds

theorem collarAtlas.rimAtlas {c τ d r s : ℝ} {V : Type} [Fintype V]
    {A : FiniteDoublingData c (Fin 0) V} (h : collarAtlas A τ d r)
    {ht : 0 < τ} {hs : separateShells A τ} {M : Set ExteriorAmbient} {F : V → RectMap}
    (e : h.sourceAssembly ht hs ≃ₜ ↥M)
    (el : ∀ x, (e (Quot.mk _ (.inl x))).val = verticalFamily A τ d x)
    (er : ∀ p, (e (Quot.mk _ (.inr p))).val =
      bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F p)
    (hb : openBridgeCharts F M) (ha : h.imageSeams M) (he : exactHalfFrontier A τ d s)
    (hy : ∀ i, ∀ q ∈ verticalSheets A τ d i,
      ‖outerSheet c (doublingSheets τ d A i) q‖ = 1 ↔ (q.1 : ℝ) = Real.artanh c) :
    hasRimAtlas (fun x : ↥M => ‖x.val‖ = 1) := by
  let P := fun x : ↥M => ‖x.val‖ = 1
  have seam (i : Fin 2) (p : Σ _ : V, ↥coreAngles) :
      rimChartAt P (e (Quot.mk _ (.inl (h.sourceEdge ht hs i p)))) := by
    obtain ⟨g,hg,h0,hr⟩ := ha i p.1
    have eq : e (Quot.mk _ (.inl (h.sourceEdge ht hs i p))) =
        g (seamNegative seamOrigin,p.2) := by
      apply Subtype.ext
      rw [el,h0]
      rfl
    rw [eq]
    exact (strip_rimChartAt (isOpen_Ioo.isOpenEmbedding_subtypeVal
      (s := Ioo (-1:ℝ) 1)) _).push hg (fun z => (hr z).symm)
  apply hasRimAtlas_of_cover
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  rcases sourceSeam.cover (h.sourceEdge ht hs 0) (h.sourceEdge ht hs 1) z with
    ⟨q,hq,rfl⟩|⟨t,ht',p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · have hu := (h.off_edges ht hs he q).mp hq
    let u : ↥(interior (verticalSheets A τ d q.1)) := ⟨q.2.val,hu⟩
    have hi := e.isOpenEmbedding.comp (h.inner_open ht hs q.1)
    apply (cylinder_rimChartAt isOpen_interior u).push hi
    intro w
    change _ ↔ ‖(e (Quot.mk _ (.inl (innerSheet A τ d q.1 w)))).val‖ = 1
    rw [el]
    exact (hy q.1 w.val (interior_subset w.property)).symm
  · obtain ⟨g,hg,h0,hr⟩ := hb p.1
    have eq : e (Quot.mk _ (.inr (t,p))) = g (⟨t,ht'⟩,p.2) := by
      apply Subtype.ext
      rw [er,h0]
      rfl
    rw [eq]
    exact (strip_rimChartAt bridgeTime_open _).push hg (fun z => (hr z).symm)
  · exact seam 0 p
  exact seam 1 p

def surfaceWithRim (M : Set ExteriorAmbient) (b : ℕ) :=
  ∃ _ : ChartedSpace (EuclideanHalfSpace 2) ↥M, IsManifold (𝓡∂ 2) 0 ↥M ∧
    (∀ x : ↥M, (𝓡∂ 2).IsBoundaryPoint x ↔ ‖x.val‖ = 1) ∧
    Nonempty ((Fin b × Circle) ≃ₜ ↥((𝓡∂ 2).boundary (M := ↥M))) ∧
    Nat.card (ConnectedComponents ↥((𝓡∂ 2).boundary (M := ↥M))) = b

theorem surfaceWithRim_of_atlas {M : Set ExteriorAmbient} {b : ℕ}
    (h : hasRimAtlas (fun x : ↥M => ‖x.val‖ = 1))
    (hc : Nonempty ((Fin b × Circle) ≃ₜ ↥(M ∩ {X | ‖X‖ = 1})))
    (hn : Nat.card (ConnectedComponents (↥(M ∩ {X | ‖X‖ = 1}))) = b) :
    surfaceWithRim M b := by
  obtain ⟨a,hm,hb,_⟩ := h
  let B := (𝓡∂ 2).boundary (M := ↥M)
  have eq : Subtype.val '' B = M ∩ {X | ‖X‖ = 1} := by
    ext X
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,(hb x).mp hx⟩
    rintro ⟨hx,he⟩
    exact ⟨⟨X,hx⟩,(hb _).mpr he,rfl⟩
  let g := (IsEmbedding.subtypeVal.homeomorphImage B).trans (Homeomorph.setCongr eq)
  refine ⟨a,hm,hb,⟨hc.some.trans g.symm⟩,?_⟩
  exact (Nat.card_congr (HuberConnectedCompactExhaustion.connectedComponentsEquivOfHomeomorph g)).trans hn


end SteklovLean.Realization.Finite.BridgeScale
