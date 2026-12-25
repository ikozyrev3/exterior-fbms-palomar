module

public import SteklovLean.Realization.Finite.ArticleGenusZeroAssembly
public import SteklovLean.Realization.Finite.ArticleGenusZeroInputs
public import SteklovLean.Realization.Finite.ArticleRectangleSphere
public import SteklovLean.Realization.Finite.ArticleUnforcedPolygon
public import SteklovLean.Realization.Finite.StackingAmbientBoundary

@[expose] public section

/-! Sphere arcs of the physical polygon bridges before adding the retained rim pieces. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds

theorem rectangle_family_sphere {V : Type} [Fintype V] (F : V → RectMap)
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F))
    (hx : ∀ j, rectangleExterior (F j)) :
    Nat.card (ConnectedComponents (↥((⋃ j, range (F j)) ∩ {X | ‖X‖ = 1}))) =
      Nat.card V * 2 := by
  let P := fun i : V × Bool => rectangleSide (F i.1) i.2
  have eq : (⋃ j, range (F j)) ∩ {X | ‖X‖ = 1} = ⋃ i, range (P i) := by
    rw [iUnion_inter]
    ext x
    simp only [fun j => (hx j).slice,mem_iUnion,P,Prod.exists]
  have hc (i : V × Bool) : Continuous (P i) := by
    let g : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 × (Σ _ : V, ↥coreAngles) :=
      fun t => (t,⟨i.1,sideAngle i.2⟩)
    have hg : Continuous g := continuous_id.prodMk continuous_const
    exact he.continuous.comp hg
  let _ : PathConnectedSpace (Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by simp⟩)
  have hd : Pairwise fun i j => Disjoint (range (P i)) (range (P j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    have e : (t,(⟨j.1,sideAngle j.2⟩ : Σ _ : V, ↥coreAngles)) =
        (s,(⟨i.1,sideAngle i.2⟩ : Σ _ : V, ↥coreAngles)) := he.injective ht
    apply hij
    refine Prod.ext (congrArg (fun p => p.2.1) e.symm) ?_
    have h : (sideAngle i.2).val = (sideAngle j.2).val := congrArg (fun p => p.2.2.val) e.symm
    cases hi : i.2 <;> cases hj : j.2 <;> simp [sideAngle,hi,hj,edgeAngle] at h ⊢ <;>
      linarith [Real.pi_pos]
  rw [eq,DistinctRibbon.disjoint_component_count _ (fun i => isCompact_range (hc i))
    (fun i => isConnected_range (hc i)) hd,Nat.card_prod]
  simp

/-- The bridges are given with the cutoff data for which the half bridge estimates hold. -/
theorem genusZero_polygon_valid (b : ℕ) [NeZero b] {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∃ h : collarAtlas A τ d r,
      ∃ B : ZMod b → ℝ → ℝ → ℝ, ∃ v : ZMod b → ℂ → ℝ, polygonFields d B v ∧ polygonMarks d B ∧
        let D : HalfInputs (ZMod b) := ⟨0,fun _ => τ,fun _ => 0,α,B,v⟩
        let F := D.patch h
        (∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) → tsupport χ ⊆ Ioo (-1) 1 →
          (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
          let P : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
          P.valid h K ∧ F = P.patch h) ∧
        (∀ j, rectangleExterior (F j)) ∧
        Nat.card (ConnectedComponents (↥((⋃ j, range (F j)) ∩ {X | ‖X‖ = 1}))) = b*2 ∧
        let M := retainedSheets A τ d ∪ ⋃ j, range (F j)
        IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) ∧
        (∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j) ∧
        IsClosed M ∧ IsPathConnected M ∧ Nat.card (SourceEnd ↥M) = 2 ∧
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) := by
  obtain ⟨χ,hc,he,hs,hn,hm⟩ := exists_force_cutoff
  obtain ⟨r,hr,H⟩ := genusZero_assembly b
  obtain ⟨K,hK,G⟩ := genusZero_inputs b hα hα1
  refine ⟨r,K,hr,hK,?_⟩
  filter_upwards [H K hK,G,waist_eventually (genusZeroGamma_pos b)
    (eventually_core_data K hK)] with d g e core A τ
  obtain ⟨h,E⟩ := g
  obtain ⟨B,v,hp,hmk,hv⟩ := e
  refine ⟨h,B,v,hp,hmk,?_⟩
  intro D F
  let P : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
  have valid : P.valid h K := hv K le_rfl r h χ hc he hs hn hm
  have eq (χ : ℝ → ℝ) : F = HalfInputs.patch ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩ h := by
    funext j
    simp only [F,D,HalfInputs.patch,collarAtlas.rectangle,unforced_rectangle 0 χ,A,τ]
  refine ⟨fun χ hc he hs hn hm => ⟨hv K le_rfl r h χ hc he hs hn hm,eq χ⟩,?_⟩
  rw [eq χ]
  obtain ⟨emb,edges,top⟩ := E P valid
  have ext (j) : rectangleExterior (P.patch h j) := by
    obtain ⟨ha,_,haw,hb,hB,hM,hz,_⟩ := valid.2.2.2.2.2 j
    obtain ⟨_,hk,hb',hr',hsmall⟩ := core _ le_rfl χ hc he hs hn hm τ 0 α (B j)
      ha haw hb hB hM hz
    have hex := extendedRectangle_exterior hc he hs hn hm ha hk hb' hr' hsmall
      (B j) (gapPlane (v j)) (h.outerData j)
    intro p
    simp only [P,HalfInputs.patch,collarAtlas.rectangle,Function.comp_apply,
      articleAnnulusHalfCenterFrame_norm]
    exact hex p
  refine ⟨ext,?_,emb,edges,top⟩
  simpa [Nat.card_eq_fintype_card,ZMod.card] using rectangle_family_sphere (P.patch h) emb ext


end SteklovLean.Realization.Finite.BridgeScale
