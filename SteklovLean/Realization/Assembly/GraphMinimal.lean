module

public import SteklovLean.Realization.Assembly.ArticleSurface
public import SteklovLean.Realization.Assembly.GraphNormal
public import SteklovLean.Realization.Assembly.SurfaceInterior

@[expose] public section

/-! # The graph of a solution is a minimal set

The equation `sourceEq … 0` is a statement at the inner points of the charts of `M`. It gives zero mean curvature of the graph off the
sphere, and by continuity also at the points of the sphere. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux.EndDecay SteklovLean.Realization.Embedding SteklovLean.Realization.Flux

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

variable {M : Set E3}

/-- The image of the filter of `M` under an exterior embedding. -/
theorem graph_nhds {u : E3 → ℝ} {Γ : E3 → E3} (e : exteriorEmbedding M u Γ) {X : E3} (hX : X ∈ M) :
    map Γ (𝓝[M] X) = 𝓝[Γ '' M] (Γ X) := by
  have h := e.1.isEmbedding.map_nhds_eq ⟨X,hX⟩
  rw [← image_eq_range] at h
  rw [← h,nhdsWithin_eq_map_subtype_coe hX,map_map]
  rfl

/-- **A chart of the graph at an inner point.** -/
theorem graph_chart {u : E3 → ℝ} {Γ : E3 → E3} (e : exteriorEmbedding M u Γ) {Φ : Plane → E3} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) (c₃ : ContDiffAt ℝ 3 Φ y) (hu : ContDiffWithinAt ℝ 2 (u ∘ Φ) D y) (int : y ∈ interior D) :
    surfaceChart (Γ '' M) (Γ ∘ Φ) D y := by
  have hX := chart_point h
  have c : ContDiffAt ℝ 2 (Γ ∘ Φ) y :=
    (e.2.2.2 2 Φ D y h (by exact_mod_cast c₃) hu).contDiffAt (mem_interior_iff_mem_nhds.mp int)
  obtain ⟨G',d,near⟩ := e.2.2.1 _ hX
  have dΦ := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have mem : ∀ᶠ z in 𝓝 y, Φ z ∈ M := by
    have t : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := by
      have : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le
      exact this self_mem_nhdsWithin
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp int)] at t
  have d' : HasFDerivAt (Γ ∘ Φ) (G'.comp (fderiv ℝ Φ y)) y :=
    (d.comp y (dΦ.hasFDerivWithinAt (s := Φ ⁻¹' M)) fun z hz => hz).hasFDerivAt mem
  refine ⟨c,?_,h.convex,h.fat,h.mem,?_⟩
  · rw [d'.fderiv]
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have b := near (fderiv ℝ Φ y v) fun N hN => h.orthogonal hN v
    change G' (fderiv ℝ Φ y v) = 0 at hv
    rw [hv,zero_sub,norm_neg] at b
    have z : fderiv ℝ Φ y v = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (fderiv ℝ Φ y v)])
    exact h.inj (by rw [z,map_zero])
  · rw [← map_map,h.nhds,graph_nhds e hX]
    rfl

/-- **Zero mean curvature at the inner points.** -/
theorem graph_curvature {β : Phase × ℝ → Phase} {ν : E3 → E3} (hν : unitNormalOn M ν) {R w : E3 → ℝ} {Γ : E3 → E3}
    (e : exteriorEmbedding M w Γ) (eΓ : ∀ X ∈ M, Γ X = graphOver β ν w X) (hR : ∀ X ∈ M, 0 < R X)
    (src : sourceEq M β ν R w fun _ => 0) {Φ : Plane → E3} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) (c₃ : ContDiffAt ℝ 3 Φ y) (hw : ContDiffWithinAt ℝ 2 (w ∘ Φ) D y) (int : y ∈ interior D) {N : E3}
    (n₁ : ‖N‖ = 1) (n₂ : normalAt (Γ '' M) (Γ (Φ y)) N) : curvatureAt (Γ '' M) N (Γ (Φ y)) 0 := by
  have H := graph_chart e h c₃ hw int
  refine ⟨Γ ∘ Φ,D,y,H,rfl,?_⟩
  obtain ⟨s,hs,sg⟩ := chart_sign hν h
  have ev : graphOver β ν w ∘ Φ =ᶠ[𝓝 y] Γ ∘ Φ := by
    have := sg
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp int)] at this
    exact this.mono fun z hz => (eΓ _ hz.1).symm
  have eq := src Φ D y h c₃ int s hs (sg.self_of_nhdsWithin h.mem).2
  have tr (N' : E3) : secondTrace N' (graphOver β ν w ∘ Φ) y = secondTrace N' (Γ ∘ Φ) y := by
    unfold secondTrace
    rw [ev.fderiv_eq,ev.fderiv.fderiv_eq]
  rw [tr,ev.fderiv_eq] at eq
  have p : articleSectionTwoAuxiliaryAmbientOmega (Φ y)*R (Φ y)^2 ≠ 0 :=
    (mul_pos (articleSectionTwoAuxiliaryAmbientOmega_pos _) (pow_pos (hR _ (chart_point h)) 2)).ne'
  have z := (mul_eq_zero.mp eq).resolve_right p
  have lin (c : ℝ) (V : E3) : secondTrace (c • V) (Γ ∘ Φ) y = c*secondTrace V (Γ ∘ Φ) y := by
    unfold secondTrace AnnulusGraph.traceForm
    simp only [real_inner_smul_left]
    ring
  have s0 : s ≠ 0 := by intro k; rw [k] at hs; norm_num at hs
  rw [lin] at z
  have z' := (mul_eq_zero.mp z).resolve_left s0
  rcases unit_normal_sign H.inj n₁ (H.orthogonal n₂) with k | k
  · rwa [k] at z'
  · have := lin (-1) (unitCross (fderiv ℝ (Γ ∘ Φ) y))
    rw [z',mul_zero,neg_one_smul,k,neg_neg] at this
    exact this

/-- An inner point of a chart of an exterior surface with free boundary is not on the sphere. -/
theorem interior_off {S : Set E3} (ext : S ⊆ {X | 1 ≤ ‖X‖}) (fb : freeBoundary S) {Φ : Plane → E3} {D : Set Plane} {y : Plane}
    (h : surfaceChart S Φ D y) (int : y ∈ interior D) : ‖Φ y‖ ≠ 1 := by
  intro sph
  have mem : ∀ᶠ z in 𝓝 y, Φ z ∈ S := by
    have t : ∀ᶠ z in 𝓝[D] y, Φ z ∈ S := by
      have : Tendsto Φ (𝓝[D] y) (𝓝[S] (Φ y)) := h.nhds.le
      exact this self_mem_nhdsWithin
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp int)] at t
  have dΦ := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have d := dΦ.norm_sq
  have mn : IsLocalMin (fun z => ‖Φ z‖^2) y := by
    filter_upwards [mem] with z hz
    have : 1 ≤ ‖Φ z‖ := ext hz
    rw [sph]
    nlinarith
  have z := mn.hasFDerivAt_eq_zero d
  have o (v : Plane) : ⟪Φ y,fderiv ℝ Φ y v⟫ = 0 := by
    have k := congrArg (fun T : Plane →L[ℝ] ℝ => T v) z
    simpa using k
  have k := fb _ (chart_point h) sph _ (h.normal o)
  rw [real_inner_self_eq_norm_sq,sph] at k
  norm_num at k

/-- **Continuation to the sphere**: a surface with charts which has zero mean curvature off the sphere has it everywhere. -/
theorem minimal_of_off {S : Set E3} (ext : S ⊆ {X | 1 ≤ ‖X‖}) (fb : freeBoundary S) {ν : E3 → E3} (hν : unitNormalOn S ν)
    (ch : ∀ Y ∈ S, ∃ Φ D y, surfaceChart S Φ D y ∧ Φ y = Y) (off : ∀ Y ∈ S, ‖Y‖ ≠ 1 → curvatureAt S (ν Y) Y 0) :
    ∀ Y ∈ S, curvatureAt S (ν Y) Y 0 := by
  choose! Φ D y h e using ch
  let H : E3 → ℝ := fun Y => secondTrace (ν Y) (Φ Y) (y Y)
  have hH (Y : E3) (hY : Y ∈ S) : curvatureAt S (ν Y) Y (H Y) := ⟨_,_,_,h Y hY,e Y hY,rfl⟩
  have c := curvature_continuous hν hH
  have z (Y : E3) (hY : Y ∈ S) (n : ‖Y‖ ≠ 1) : H Y = 0 := curvatureAt_unique (hν.2 Y hY).2 (hH Y hY) (off Y hY n)
  intro Y hY
  suffices H Y = 0 by rw [← this]; exact hH Y hY
  have k := h Y hY
  have : (𝓝[interior (D Y)] (y Y)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp k.closure_mem
  have t : Tendsto (Φ Y) (𝓝[interior (D Y)] (y Y)) (𝓝[S] Y) := by
    have a : Tendsto (Φ Y) (𝓝[D Y] (y Y)) (𝓝[S] (Φ Y (y Y))) := k.nhds.le
    rw [e Y hY] at a
    exact a.mono_left (nhdsWithin_mono _ interior_subset)
  refine tendsto_nhds_unique ((c Y hY).tendsto.comp t) (tendsto_const_nhds.congr' ?_)
  filter_upwards [nhdsWithin_mono _ interior_subset k.nearby,self_mem_nhdsWithin] with x h₁ h₂
  exact (z _ (chart_point h₁) (interior_off ext fb h₁ h₂)).symm

/-- **The graph of a solution is a minimal set.** The premise `ch'` is the regularity of the graph up to the boundary. -/
theorem graph_minimalSet {b : ℕ} (rim : surfaceWithRim M b) (hb : 0 < b) (con : IsPathConnected M) {β : Phase × ℝ → Phase}
    {ν : E3 → E3} (hν : unitNormalOn M ν) {R w : E3 → ℝ} {Γ : E3 → E3} (e : exteriorEmbedding M w Γ) (fb : freeBoundary (Γ '' M))
    (eΓ : ∀ X ∈ M, Γ X = graphOver β ν w X) (hR : ∀ X ∈ M, 0 < R X) {μ : ℝ} (hw : heightOn M R μ w) (sm : ∀ X ∈ M, smoothAt M X)
    (src : sourceEq M β ν R w fun _ => 0) (ch' : ∀ Y ∈ Γ '' M, ∃ Φ D y, surfaceChart (Γ '' M) Φ D y ∧ Φ y = Y) :
    MinimalSet (Γ '' M) := by
  obtain ⟨cl,pc,ext,-⟩ := graph_topology e con
  obtain ⟨ν',hν',-⟩ := graph_unitNormal e hν (fun X hX => by
    obtain ⟨Φ,D,y,h,k,-⟩ := sm X hX
    exact ⟨Φ,D,y,h,k⟩) ch'
  have all := minimal_of_off ext fb hν' ch' fun Y hY n => by
    obtain ⟨X,hX,rfl⟩ := hY
    obtain ⟨Φ,D,y,h,rfl,c₃⟩ := sm X hX
    have int := chart_interior rim h fun k => n ((e.2.1 _ hX).2.mpr k)
    obtain ⟨n₁,n₂⟩ := hν'.2 _ (mem_image_of_mem Γ hX)
    exact graph_curvature hν e eΓ hR src h c₃ (hw.smooth Φ D y h c₃) int n₁ n₂
  refine ⟨cl,pc.isConnected,ext,?_,fb,⟨ν',hν'⟩,fun Y hY => ⟨ν' Y,(hν'.2 Y hY).1,(hν'.2 Y hY).2,all Y hY⟩⟩
  obtain ⟨cs,-,bd,⟨c⟩,-⟩ := rim
  let X := c (⟨0,hb⟩,1)
  exact ⟨Γ X.1,mem_image_of_mem Γ X.1.2,(e.2.1 _ X.1.2).2.mpr ((bd X.1).mp X.2)⟩


end SteklovLean.Realization.Assembly
