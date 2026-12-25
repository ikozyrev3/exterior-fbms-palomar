module

public import SteklovLean.Realization.Analytic.Statement.ImmersionInternalBridge
public import SteklovLean.Realization.Assembly.SurfaceOrientation
public import SteklovLean.Realization.Assembly.SurfaceWitness

@[expose] public section

/-! # The surface as an exterior minimal surface of the compactification theory

A connected closed set `S` in the exterior of the ball with smooth patches, a continuous unit normal, zero mean curvature and the
free boundary condition is an `ArticleExteriorMinimalSurface`. No field of that structure is assumed. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionChartConormal
open HigherCodimensionStandardExteriorFBMS (standardBasis ExteriorFBMS)

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Set E3} (P : (X : ↥S) → SmoothPatch S X)

/-- The inclusion of the surface as an immersion of the compactification theory. -/
def articleImmersion : letI := surfaceCharts P; C2Immersion 3 (M := ↥S) (𝓡∂ 2) :=
  letI := surfaceCharts P
  ⟨Subtype.val,surface_immersion P (by simp)⟩

theorem article_differential (X : ↥S) (v : E2) :
    letI := surfaceCharts P
    ambientDifferential (articleImmersion P) X v = fderiv ℝ (P X).F ((P X).G X) v := chart_mvfderiv P X v

theorem article_smooth : letI := surfaceCharts P; ContMDiff (𝓡∂ 2) 𝓘(ℝ,E3) ∞ (articleImmersion P).toFun := by
  letI := surfaceCharts P
  exact (surface_immersion P le_rfl).contMDiff

/-- Minimality in the compactification theory, at every point. -/
theorem article_minimal (h : ∀ X ∈ S, ∃ N, ‖N‖ = 1 ∧ normalAt S X N ∧ curvatureAt S N X 0) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    HigherCodimensionImmersionMinimalCoordinates.IsMinimalImmersion (articleImmersion P) (by simp) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  intro X
  have t := numerator_tangent P X (h X X.2)
  have m : RealizationChallenge.meanCurvatureNumerator (surfaceImmersion P) X ∈
      ImmersionNormalProjection.tangentImage (surfaceImmersion P).toC2Immersion X := by
    rw [← RealizationChallenge.SurfaceImmersion.chartTangentImage_eq_tangentImage,
      RealizationChallenge.SurfaceImmersion.chartTangentImage_eq_span_chartTangent_standardBasis]
    exact t
  refine (RealizationChallenge.SurfaceImmersion.normalComponent_meanCurvatureNumerator_eq_zero_iff_pointwiseMeanCurvature_eq_zero
    (surfaceImmersion P) X).mp ?_
  rw [ImmersionNormalProjection.normalComponent]
  refine (Submodule.starProjection_apply_eq_zero_iff _).mpr ?_
  rw [Submodule.orthogonal_orthogonal]
  exact m

/-- The conormal at the boundary is a multiple of the position. -/
theorem article_conormal (fb : freeBoundary S) (X : ↥S) (sph : ‖X.val‖ = 1) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    ∀ w : E3, ⟪X.val,w⟫ = 0 → ⟪ambientDifferential (articleImmersion P) X (conormal (articleImmersion P) standardBasis X X),w⟫ = 0 := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  intro w hw
  have b := (P X).back X ⟨X.2,(P X).mem⟩
  have ch := (P X).surfaceChart X.2
  obtain ⟨-,cn₁,cn₂⟩ := chart_normal ch.smooth ch.inj
  let n := unitCross (fderiv ℝ (P X).param (P X).centre)
  have nN : normalAt S X n := by
    have := ch.normal cn₂.self_of_nhds
    rwa [(P X).param_centre X.2] at this
  let L := fderiv ℝ (P X).F ((P X).G X)
  obtain ⟨v,hv⟩ := mem_range_of_orthogonal ((P X).injective_fderiv X.2) cn₁.self_of_nhds (patch_orthogonal P X nN) (w := X.val)
    (by rw [real_inner_comm]; exact fb X X.2 sph n nN)
  let x₀ := (P X).G X
  let e₁ : E2 := EuclideanSpace.single 0 1
  let e₂ : E2 := EuclideanSpace.single 1 1
  have split (u : E2) : u = u 0 • e₁+u 1 • e₂ := by
    ext i
    fin_cases i <;> simp [e₁,e₂]
  have dF : HasFDerivAt (P X).F L x₀ := (((P X).smoothAt b.1).differentiableAt (by simp)).hasFDerivAt
  have x00 : x₀ 0 = 0 := by
    refine ((P X).rim x₀ b.1 b.2.1).mpr ?_
    rw [b.2.2]
    exact sph
  have tan : ⟪X.val,L e₂⟫ = 0 := by
    have l : HasDerivAt (fun s : ℝ => x₀+s • e₂) e₂ 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const e₂).const_add x₀
    have dF' : HasFDerivAt (P X).F L (x₀+(0:ℝ) • e₂) := by simpa using dF
    have d := (dF'.comp_hasDerivAt (0:ℝ) l).norm_sq
    have ct : Continuous fun s : ℝ => x₀+s • e₂ := by fun_prop
    have ev : (fun s : ℝ => ‖((P X).F ∘ fun s : ℝ => x₀+s • e₂) s‖^2) =ᶠ[𝓝 0] fun _ => (1:ℝ) := by
      filter_upwards [ct.continuousAt.eventually ((P X).openO.mem_nhds (by simpa using b.1))] with s hs
      have z : (x₀+s • e₂) 0 = 0 := by simp [e₂,x00]
      change ‖(P X).F (x₀+s • e₂)‖^2 = 1
      rw [((P X).rim _ hs z.ge).mp z]
      norm_num
    have u := d.unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq ev)
    have f0 : ((P X).F ∘ fun s : ℝ => x₀+s • e₂) 0 = X.val := by simpa using b.2.2
    rw [f0] at u
    linarith
  have v0 : v 0 ≠ 0 := by
    intro h0
    have : L v = X.val := hv
    rw [split v,h0,zero_smul,zero_add,map_smul] at this
    have q : ⟪X.val,X.val⟫ = 0 := by
      nth_rw 2 [← this]
      rw [real_inner_smul_right,tan,mul_zero]
    rw [real_inner_self_eq_norm_sq,sph] at q
    norm_num at q
  have ax : axis (I := 𝓡∂ 2) standardBasis X 1 X = e₂ := by
    rw [show axis (I := 𝓡∂ 2) standardBasis X 1 X = chartFrameFib (𝓡∂ 2) X X (standardBasis 1) from
      (DFunLike.congr_fun (chartFrame_eq_symmL (𝓡∂ 2) (mem_chart_source (EuclideanHalfSpace 2) X)) (standardBasis 1)).symm]
    change chartFrame (𝓡∂ 2) X X (standardBasis 1) = _
    rw [chartFrame_center]
    simp [standardBasis,FullChartAffineWeakJet.halfSpaceBasis,e₂]
  let c : E2 := conormal (articleImmersion P) standardBasis X X
  have or : ⟪L c,L e₂⟫ = 0 := by
    have := conormal_orthogonal (articleImmersion P) standardBasis X X (mem_chart_source (EuclideanHalfSpace 2) X)
    rw [ax] at this
    change ⟪ambientDifferential (articleImmersion P) X c,ambientDifferential (articleImmersion P) X e₂⟫ = 0 at this
    rwa [article_differential,article_differential] at this
  have e : L c = (c 0/v 0) • X.val+(c 1-c 0/v 0*v 1) • L e₂ := by
    rw [← hv]
    change L c = (c 0/v 0) • L v+(c 1-c 0/v 0*v 1) • L e₂
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext i
    fin_cases i
    · simp [e₂]; field_simp
    · simp [e₂]
  have ne : L e₂ ≠ 0 := by
    intro h
    have := (P X).injective_fderiv X.2 (h.trans (map_zero L).symm)
    have := congrArg (fun u : E2 => u 1) this
    simp [e₂] at this
  have z : c 1-c 0/v 0*v 1 = 0 := by
    rw [e,inner_add_left,real_inner_smul_left,real_inner_smul_left,tan,mul_zero,zero_add] at or
    exact (mul_eq_zero.mp or).resolve_right (inner_self_ne_zero.mpr ne)
  change ⟪ambientDifferential (articleImmersion P) X c,w⟫ = 0
  rw [article_differential]
  change ⟪L c,w⟫ = 0
  rw [e,z,zero_smul,add_zero,real_inner_smul_left,hw,mul_zero]

/-- The geometric properties of a surface of the main theorem, as properties of a set in the space. -/
structure MinimalSet (S : Set E3) : Prop where
  closed : IsClosed S
  connected : IsConnected S
  exterior : S ⊆ {X | 1 ≤ ‖X‖}
  rim : ∃ X ∈ S, ‖X‖ = 1
  freeBoundary : freeBoundary S
  normal : ∃ ν, unitNormalOn S ν
  minimal : ∀ X ∈ S, ∃ N, ‖N‖ = 1 ∧ normalAt S X N ∧ curvatureAt S N X 0

theorem article_geometry (h : MinimalSet S) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    ExteriorFBMS (articleImmersion P) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  haveI : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp h.connected
  refine ⟨article_smooth P,h.closed.isClosedEmbedding_subtypeVal.isProperMap,by simp,article_minimal P h.minimal,fun X => h.exterior X.2,
    fun X => (surface_boundary P X).symm,fun X hX => article_conormal P h.freeBoundary X ((surface_boundary P X).mp hX),fun X => ?_⟩
  obtain ⟨Y,hY,sph⟩ := h.rim
  refine ⟨⟨Y,hY⟩,?_,(surface_boundary P ⟨Y,hY⟩).mpr sph⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

/-- **The surface of the compactification theory.** -/
theorem article_surface (h : MinimalSet S) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    Nonempty (ArticleExteriorMinimalSurface (articleImmersion P)) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  haveI : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp h.connected
  obtain ⟨ν,hν⟩ := h.normal
  obtain ⟨O⟩ := exists_tangentOrientation (articleImmersion P) (article_smooth P) (N := fun X : ↥S => ν X)
    (continuousOn_iff_continuous_domRestrict.mp hν.1) (fun X => (hν.2 X X.2).1)
    (fun X v => by rw [article_differential]; exact patch_orthogonal P X (hν.2 X X.2).2 v)
    (fun X a b e => (P X).injective_fderiv X.2 (((article_differential P X a).symm.trans e).trans (article_differential P X b)))
  exact ⟨ArticleExteriorMinimalSurface.ofGeometry O (article_geometry P h)⟩


end SteklovLean.Realization.Assembly
