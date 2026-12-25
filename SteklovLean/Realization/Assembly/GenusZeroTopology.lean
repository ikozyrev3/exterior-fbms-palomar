module

public import SteklovLean.Realization.Finite.ArticleDoublingOriented
public import SteklovLean.Realization.Finite.ArticlePolygonCapRank
public import SteklovLean.Realization.Finite.ArticlePolygonManifold
public import SteklovLean.Realization.Finite.ArticlePolygonRimCircles
public import SteklovLean.Realization.Finite.ArticlePolygonRimSeparation
public import SteklovLean.Realization.Finite.ArticlePolygonSphere
public import SteklovLean.Realization.Finite.ArticlePolygonSphereCount

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The topology of the doublings of genus zero, for every Hölder exponent and every profile

`genusZero_rank_zero` of the full development states the topology of the constructed surface for data with exponent `1/2` which are not connected
with the data of `genusZero_initial_error`. Here the same topology is stated together with all properties of the data which the common
family needs. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts
open ForceBallField CompactComplementEnds

theorem genusZero_full_data (b : ℕ) [NeZero b] {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∃ h : collarAtlas A τ d r,
      ∃ B : ZMod b → ℝ → ℝ → ℝ, ∃ v : ZMod b → ℂ → ℝ, polygonFields d B v ∧ polygonMarks d B ∧
        ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) → tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
        let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
        let F := D.patch h
        let M := retainedSheets A τ d ∪ ⋃ j, range (F j)
        D.valid h K ∧ IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) ∧
        (∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j) ∧
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) ∧
        M ⊆ {X | 1 ≤ ‖X‖} ∧ IsClosed M ∧ IsPathConnected M ∧ Nat.card (SourceEnd ↥M) = 2 ∧
        Nat.card (ConnectedComponents (↥(M ∩ {X | ‖X‖ = 1}))) = b ∧
        Nonempty ((Fin b × Circle) ≃ₜ ↥(M ∩ {X | ‖X‖ = 1})) ∧
        surfaceWithRim M b ∧ sheetCaps M (Fin 2) b ∧ markedCapRank {x : ↥M | ‖x.val‖ = 1} 0 ∧
        sheetOriented A τ d M := by
  obtain ⟨r,K,hr,hK,H⟩ := genusZero_polygon_valid b hα hα1
  obtain ⟨s,_,L⟩ := genusZero_openOutside b
  obtain ⟨_,_,E⟩ := genusZero_exactHalfFrontier b
  refine ⟨r,K,hr,hK,?_⟩
  filter_upwards [H,genusZero_oriented b hK,L,genusZero_vertical_embedding b,genusZero_sheet_exterior b,
    genusZero_rimPaths b hr,genusZero_rim_disjoint b,genusZero_sheet_slice b,genusZero_rimIncidence b,
    E,genusZero_closed_cover b,genusZero_proper_cuts b,baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono
      nhdsWithin_le_nhds] with d h ori l hv hy ho hdis hs hi hex cov hp' sep hd hd1 A τ
  obtain ⟨h,B,v,hp,hmk,hP,hx,_,he,ha,hc,hpc,hend,att⟩ := h
  obtain ⟨R,hR,hr',pr⟩ := ho h 0
  obtain ⟨S,hS,hs',ps⟩ := ho h 1
  refine ⟨h,B,v,hp,hmk,?_⟩
  intro χ χc χe χs χn χm D F M
  obtain ⟨hval,hpatch⟩ := hP χ χc χe χs χn χm
  rw [hpatch] at hx he ha hc hpc hend att
  have hg := polygonLoop_geometry hR hS he ha
  have ha' := loopSides_contact hR hS he ha (genusZeroWaist_pos b d) hi.1 att
  have dis := polygonLoop_disjoint hR hS hr' hs' hd hd1 he ha'
  refine ⟨hval,he,ha,att,?_,hc,hpc,hend,?_⟩
  · rintro X (hX|hX)
    · exact hs.1 hX
    obtain ⟨j,p,rfl⟩ := mem_iUnion.mp hX
    exact (hx j p).1
  have eq : M ∩ {X | ‖X‖ = 1} = ⋃ j, polygonLoop F R S j := polygonLoop_slice hR hS hx hs.2
  have count : Nat.card (ConnectedComponents (↥(M ∩ {X | ‖X‖ = 1}))) = b := by
    rw [eq]
    rw [DistinctRibbon.disjoint_component_count _ (fun j => (hg j).1)
      (fun j => (hg j).2.isConnected) dis,Nat.card_eq_fintype_card,ZMod.card]
  dsimp only at hdis
  rw [hR.1,hS.1] at hdis
  have loops := polygonLoop_circle hR hS pr ps hdis he ha (genusZeroWaist_pos b d) hi.1 att
  have circles : Nonempty ((Fin b × Circle) ≃ₜ ↥(M ∩ {X | ‖X‖ = 1})) := by
    rw [eq]
    exact polygon_circle_family _ dis loops
  have ht := genusZeroWaist_pos b d
  obtain ⟨e,el,er,es⟩ := h.source_homeomorph ht hi.1 hv he ha att hx
    (fun i q hq => (hy i q hq).2)
  have hb := sourceSeam.bridge_charts e er hx
  have him := h.imageSeams_of_source e el es (h.seamCharts_of_openOutside ht hi.1 l)
  have atlas := h.rimAtlas e el er hb him hex (fun i q hq => (hy i q hq).2)
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hD (i) : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hu.1 hu.2 A _ _ (hp'.2 i _ (baseAway_closed hu.1 hu.2 A _)
      (sep _ le_rfl A (fun j => Fin.elim0 j))).1
  have cp := band_compact F he
  have punct := verticalUnion_punctures hu.1 hu.2 ht hD hv (fun j => range (F j)) cp
  have caps := punct.caps hpc.isConnected atlas circles
  have bands : filledBands A τ d F := by
    refine filledBands_of_attachment (A := A) (τ := τ) (d := d) h ht hi.1 hv (F := F) ha att he ?_
    intro Y _ _ _ k hk hq hden L'
    obtain ⟨ct,ds,cover,_⟩ := cov (⋃ j, range (F j)) (isCompact_iUnion cp) Y k hk hq hden
    exact ⟨ct,ds,cover⟩
  refine ⟨count,circles,surfaceWithRim_of_atlas atlas circles count,caps,
    polygon_marked_rank hR hS ha he dis loops bands eq caps,?_⟩
  exact ori h _ hval (fun j => hp.2 j) he ha att


end SteklovLean.Realization.Assembly
