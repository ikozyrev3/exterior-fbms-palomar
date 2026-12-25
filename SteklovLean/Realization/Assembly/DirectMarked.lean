module

public import SteklovLean.Realization.Assembly.ArticleSurface
public import SteklovLean.Realization.Assembly.MarkedSurface
public import SteklovLean.Realization.Assembly.ModelEnds
public import SteklovLean.Realization.Finite.ArticleMarkedGenus
public import SteklovLean.Realization.Finite.ArticlePolygonManifold
public import SteklovLean.Realization.Finite.ConnectedFiniteFillingCaps
public import SteklovLean.Realization.Finite.FTCPunctureMetricFilling
public import SteklovLean.Realization.Finite.FilledBoundaryFiniteRegularity
public import SteklovLean.Realization.Finite.FinitePunctureMetricFamily
public import SteklovLean.Realization.Finite.FiniteRegularEndEnumeration
public import SteklovLean.Realization.Finite.OriginalCapComplement
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The compactification from the explicit ends

The ends of the constructed surfaces are explicit graphs. The disks around the punctures are glued to these graphs, which gives the compactification of
the model statement (`markedSurface`) without the theorem that finite total curvature implies a finite conformal type
(`NativePuncture.of_finite_total_curvature`). The boundary circles and the genus are read from the topology of the set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
open Set Topology Filter Metric Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
  SteklovLean.CompactComplementEnds SteklovLean.SourceEndNeighborhoods
open SteklovLean.HigherCodimensionImmersionCoordinates SteklovLean.HigherCodimensionImmersionPullbackMetric
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureStandingGeometry
open FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
open FinitePunctureCutoffFamily FinitePunctureGlobalConformalMultiplier

local notation "E3" => ExteriorAmbient

/-- An end which contains the source of the chart `j` converges to the puncture `j`: the filling is compact, and the end leaves every compact
set of `M` and every other disk. -/
theorem tendsto_puncture {M J : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (hR : ∀ j, 0 < R j) (ht : ∀ j, (p j).target = ball (0 : ℂ) (R j) \ {0})
    (hd : ∀ {i j : J}, i ≠ j → Disjoint (p i).source (p j).source)
    (cpt : @CompactSpace (Filling (M := M) (J := J)) (fillingTopology p R)) (a : SourceEnd M) (j : J)
    (hs : (p j).source ∈ nativeSourceEndFilter a) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Tendsto (ofOriginal : M → Filling (M := M) (J := J)) (nativeSourceEndFilter a) (𝓝 (puncture j)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  haveI : CompactSpace (Filling (M := M) (J := J)) := cpt
  refine le_nhds_of_unique_clusterPt fun q hq => ?_
  have hq' : ∀ U ∈ 𝓝 q, ∀ s ∈ nativeSourceEndFilter a, ∃ x ∈ s, ofOriginal x ∈ U := by
    intro U hU s hs
    obtain ⟨y,hy,x,hx,rfl⟩ := clusterPt_iff_nonempty.mp hq hU (image_mem_map hs)
    exact ⟨x,hx,hy⟩
  rcases q with x | k
  · obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
    have o := (isOpenEmbedding_ofOriginal p R hR ht).isOpenMap.image_mem_nhds hx
    obtain ⟨y,hy,z,hz,e⟩ := hq' _ o Kᶜ ⟨⟨K,hK⟩,neighborhood_subset_compl a ⟨K,hK⟩⟩
    rw [ofOriginal_injective e] at hz
    exact absurd hz hy
  · by_contra n
    have ne : k ≠ j := fun h => n (by rw [h]; rfl)
    have m : (p k).source ∈ comap (ofOriginal : M → Filling (M := M) (J := J)) (𝓝 (puncture k)) := by
      rw [comap_ofOriginal_puncture p R hR ht hd k]
      exact mem_inf_of_right (mem_principal_self _)
    obtain ⟨U,hU,sub⟩ := m
    obtain ⟨y,hy,hz⟩ := hq' U hU _ hs
    exact disjoint_left.mp (hd ne) (sub hz) hy

variable {S : Set E3} {ℓ : ℕ} {F : Fin ℓ → ℂ → ℝ} {μ ζ : Fin ℓ → ℝ} {C R₀ R : ℝ} (P : (X : ↥S) → SmoothPatch S X)

/-- Different graphs give different ends of the surface. -/
theorem splitTails.ends_injective (h : splitTails S F R) (g : graphTails S F μ ζ C R₀) (hR : R₀ ≤ R) :
    Injective fun i => (h.presentation g hR P i).sourceEnd continuous_subtype_val := by
  intro i j eq
  by_contra n
  have m₁ := (h.presentation g hR P i).source_mem_nativeSourceEndFilter continuous_subtype_val
  have m₂ := (h.presentation g hR P j).source_mem_nativeSourceEndFilter continuous_subtype_val
  dsimp only at eq
  rw [eq] at m₁
  haveI := nativeSourceEndFilter_neBot ((h.presentation g hR P j).sourceEnd continuous_subtype_val)
  obtain ⟨X,a,b⟩ := Filter.nonempty_of_mem (inter_mem m₁ m₂)
  exact h.ne i j _ n a.1 (a.2.symm.trans b.2)

/-- The part of the surface over a disk is compact. -/
theorem graphTails.core_compact (h : graphTails S F μ ζ C R₀) (cl : IsClosed S) (R : ℝ) : IsCompact (S ∩ {X | ‖hor X‖ ≤ R}) := by
  obtain ⟨K,hK,cov⟩ := h.cover
  have ann : IsCompact {Z : ℂ | R₀ ≤ ‖Z‖ ∧ ‖Z‖ ≤ R} := by
    have : {Z : ℂ | R₀ ≤ ‖Z‖ ∧ ‖Z‖ ≤ R} = closedBall 0 R ∩ {Z | R₀ ≤ ‖Z‖} := by
      ext Z; simp [and_comm]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have pc (i : Fin ℓ) : IsCompact ((fun Z => lift Z (F i Z)) '' {Z : ℂ | R₀ ≤ ‖Z‖ ∧ ‖Z‖ ≤ R}) := by
    refine ann.image_of_continuousOn fun Z hZ => ContinuousAt.continuousWithinAt ?_
    have c : ContinuousAt (F i) Z := (h.height i Z hZ.1).2.1.continuousAt
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun k => ?_)
    fin_cases k
    · exact Complex.continuous_re.continuousAt
    · exact Complex.continuous_im.continuousAt
    · exact c
  refine (hK.union (isCompact_iUnion pc)).of_isClosed_subset
    (cl.inter (isClosed_le hor_continuous.norm continuous_const)) ?_
  rintro X ⟨hX,hR⟩
  refine (cov hX).imp id fun k => ?_
  obtain ⟨i,hi⟩ := mem_iUnion.mp k
  refine mem_iUnion.mpr ⟨i,hor X,⟨hi.1.le,hR⟩,?_⟩
  change lift (hor X) (F i (hor X)) = X
  rw [← hi.2,lift_hor]

/-- The tails over a larger radius cover the surface outside a compact set. -/
theorem splitTails.tail_cover (h : splitTails S F R) (g : graphTails S F μ ζ C R₀) (hR : R₀ ≤ R) (cl : IsClosed S) :
    ∃ K : Set ↥S, IsCompact K ∧ K ∪ ⋃ i, (h.presentation g hR P i).tail (R+1) = univ := by
  refine ⟨Subtype.val ⁻¹' (S ∩ {X | ‖hor X‖ ≤ R+1}),(cl.isClosedEmbedding_subtypeVal).isCompact_preimage (g.core_compact cl _),
    eq_univ_of_forall fun X => ?_⟩
  rcases le_or_gt ‖hor X.val‖ (R+1) with k | k
  · exact Or.inl ⟨X.2,k⟩
  · obtain ⟨i,hi⟩ := h.cover X.val X.2 ((lt_add_one R).trans k)
    refine Or.inr (mem_iUnion.mpr ⟨i,⟨hor X.val,hi.1⟩,k,Subtype.ext ?_⟩)
    change lift (hor X.val) (F i (hor X.val)) = X.val
    rw [← hi.2,lift_hor]

/-- The boundary circles of the surface, without the charts of the rim. -/
theorem rim_circles {b : ℕ} (rim : surfaceWithRim S b) : Nonempty ((Fin b × Circle) ≃ₜ ↥{x : ↥S | ‖x.val‖ = 1}) := by
  obtain ⟨cs,-,bd,⟨H⟩,-⟩ := rim
  exact ⟨H.trans (Homeomorph.setCongr (Set.ext bd))⟩

/-- **The compactification of the model statement, from the explicit ends.** -/
theorem direct_marked {b γ : ℕ} (cl : IsClosed S) (A : letI := surfaceCharts P; haveI := surface_isManifold P
      ArticleExteriorMinimalSurface (articleImmersion P))
    (g : graphTails S F μ ζ C R₀) (inj : Injective μ) (rim : surfaceWithRim S b) (gen : markedCapRank {x : ↥S | ‖x.val‖ = 1} (2*γ)) :
    markedSurface P ℓ b γ := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  obtain ⟨R,hR,h⟩ := g.separate cl inj
  obtain ⟨K,hK,cov⟩ := h.tail_cover P g hR cl
  let G := h.presentation g hR P
  have ia := h.ends_injective P g hR
  obtain ⟨p,μ,r,L,geom,hp,hμ,conf,tail⟩ :=
    A.finite_regular_tail_metric_family_exists (articleImmersion P) G ia (fun _ => R+1) (fun _ => lt_add_one R) K hK cov
  have hp' := fun j => (hp j).1
  have hpi := fun j => (hp j).2
  have hμ' := fun j => (hμ j).1
  let r₁ : Fin ℓ → ℝ := fun j => r j/4
  let r₂ : Fin ℓ → ℝ := fun j => r j/2
  have hd : ∀ j, Nonempty (EndPatchData (μ j) (r j) (r₁ j) (r₂ j)) := by
    intro j
    have hr := geom.radius_pos j
    exact exists_endPatchData (μ j) (by dsimp [r₁]; positivity)
      (by dsimp [r₁,r₂]; linarith) (by dsimp [r₂]; linarith) (hμ' j) (hμ j).2
  let data := fun j => Classical.choice (hd j)
  let m := smoothPullbackContMDiffRiemannianMetric (articleImmersion P) A.geometry.smooth
  let N := Filling (M := ↥S) (J := Fin ℓ)
  letI top : TopologicalSpace N := fillingTopology p r
  haveI haus : T2Space N := geom.t2Space_filling
  letI cs : ChartedSpace (EuclideanHalfSpace 2) N := halfSpaceFillingChartedSpace p r geom.radius_pos geom.target_eq geom.source_disjoint
  haveI man : IsManifold (𝓡∂ 2) ∞ N :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts p r geom.radius_pos geom.target_eq geom.source_disjoint hp' hpi
  haveI cpt : CompactSpace N := geom.compactSpace_filling
  haveI : ConnectedSpace ↥S := A.connected
  haveI con : ConnectedSpace N := filling_connectedSpace p r geom.radius_pos
  haveI : LocallyCompactSpace ↥S := cl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have emb : IsOpenEmbedding (ofOriginal : ↥S → N) := isOpenEmbedding_ofOriginal p r geom.radius_pos geom.target_eq
  have loc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (ofOriginal : ↥S → N) :=
    FinitePunctureSmoothEmbedding.ofOriginal_isLocalDiffeomorph p r geom.radius_pos geom.target_eq geom.source_disjoint hp' hpi
  have ran : range (ofOriginal : ↥S → N) = (range (puncture : Fin ℓ → N))ᶜ := filling_original_range_eq_compl_punctures
  have int (i : Fin ℓ) : (𝓡∂ 2).IsInteriorPoint (puncture i : N) :=
    FilledFiniteRegularity.filling_puncture_isInteriorPoint (le_rfl : (∞ : WithTop ℕ∞) ≤ ∞) (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      p r geom.radius_pos geom.target_eq geom.source_disjoint hp' hpi i
  have bd : (𝓡∂ 2).boundary N = ofOriginal '' (𝓡∂ 2).boundary ↥S :=
    FilledBoundaryFiniteRegularity.boundary_filling_eq_image (le_rfl : (∞ : WithTop ℕ∞) ≤ ∞) (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      p r geom.radius_pos geom.target_eq geom.source_disjoint hp' hpi
  have bs : (𝓡∂ 2).boundary ↥S = {x : ↥S | ‖x.val‖ = 1} := by
    ext X
    exact surface_boundary P X
  have off (i : Fin ℓ) : (puncture i : N) ∉ (𝓡∂ 2).boundary N := by
    rw [bd]
    rintro ⟨x,-,e⟩
    have : ofOriginal x ∈ (range (puncture : Fin ℓ → N))ᶜ := ran ▸ mem_range_self x
    exact this ⟨i,e.symm⟩
  -- the ends
  let e₀ : Fin ℓ ≃ SourceEnd ↥S :=
    sourceEndsEquiv_of_finite_regular_tail_cover G continuous_subtype_val ia (fun _ => R+1) (fun _ => lt_add_one R) K hK cov
  have lim (i : Fin ℓ) : Tendsto (ofOriginal : ↥S → N) (nativeSourceEndFilter (e₀ i)) (𝓝 (puncture i)) :=
    tendsto_puncture p r geom.radius_pos geom.target_eq geom.source_disjoint cpt _ i
      (mem_of_superset ((G i).tail_mem_nativeSourceEndFilter continuous_subtype_val (L i)) (tail i).1)
  have den : DenseRange (ofOriginal : ↥S → N) := by
    intro y
    rcases y with x | i
    · exact subset_closure (mem_range_self x)
    · haveI := nativeSourceEndFilter_neBot (e₀ i)
      exact mem_closure_of_tendsto (lim i) (Eventually.of_forall mem_range_self)
  -- the boundary circles
  obtain ⟨H⟩ := rim_circles rim
  let B : BoundaryCircleParametrization N b ((𝓡∂ 2).boundary N) :=
    { map := fun z => ofOriginal (H z).val
      continuous := emb.continuous.comp (continuous_subtype_val.comp H.continuous)
      injective := fun z w k => H.injective (Subtype.ext (ofOriginal_injective k))
      range_eq := by
        rw [bd,bs]
        ext y
        constructor
        · rintro ⟨z,rfl⟩
          exact ⟨_,(H z).2,rfl⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨H.symm ⟨x,hx⟩,congrArg (fun z => (ofOriginal z.val : N)) (H.apply_symm_apply ⟨x,hx⟩)⟩ }
  have pc : punctureCharts (ofOriginal : ↥S → N) := by
    unfold punctureCharts
    rw [ran,compl_compl]
    refine ⟨finite_range _,?_⟩
    intro y hy
    obtain ⟨j,rfl⟩ := not_not.mp hy
    exact InteriorPunctureNeighborhoods.exists_centered_chart _ (int j)
  have cap : CappedGenus B γ := (markedCapRank_iff_of_image emb.isEmbedding den pc (by rw [bd,bs]) B (2*γ)).mp gen
  let D := markedData B (puncture : Fin ℓ → N) puncture_injective off
  let c : RealizationChallenge.SurfaceCompactification (surfaceImmersion P) D :=
    { sourceHomeomorph := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ran)
      boundary_iff := fun x => (loc x).isBoundaryPoint_iff (by norm_num) }
  refine ⟨N,top,cpt,con,haus,cs,man,D,c,⟨?_⟩,marked_genus B _ _ _ cap,e₀.symm,fun a => ?_⟩
  · exact { metric := geom.compactifiedMetric hp' hpi m μ conf hμ' r₁ r₂ data
            inclusion_smooth := loc.contMDiff
            scale := globalConformalMultiplier p data
            scale_smooth := geom.contMDiff_globalConformalMultiplier r₁ r₂ hp' data
            scale_pos := geom.globalConformalMultiplier_pos r₁ r₂ data
            metric_conformal := fun x v w => by
              have k := geom.compactifiedMetric_pullback_eq hp' hpi m μ conf hμ' r₁ r₂ data x v w
              simpa only [FinitePunctureSmoothEmbedding.ofOriginalTangentEquiv_coe] using! k }
  · have := lim (e₀.symm a)
    rwa [e₀.apply_symm_apply] at this


end SteklovLean.Realization.Assembly
