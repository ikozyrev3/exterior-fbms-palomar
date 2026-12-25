module

public import SteklovLean.Realization.Assembly.GraphInputs
public import SteklovLean.Realization.Assembly.GraphMinimal

@[expose] public section

/-! # The regularity statement

The paper says: "Elliptic regularity at the free boundary makes `Σ` smooth." `ellipticRegularity` is this statement: a surface of class
`C²` up to its boundary on the sphere, with free boundary and with zero mean curvature off the sphere, has smooth charts.
It is proved in `EllipticRegularity`. Here it is proved that the graph of a height of thm:existence satisfies its hypotheses. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux.EndDecay SteklovLean.Realization.Embedding SteklovLean.Realization.Flux
open HigherCodimensionImmersionPullbackMetric CompactComplementEnds

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- An immersed chart of class `C²` on the convex set `D`, up to the boundary of `D`. -/
structure boundaryChart (S : Set E3) (Φ : Plane → E3) (D : Set Plane) (y : Plane) : Prop where
  smooth : ContDiffWithinAt ℝ 2 Φ D y
  inj : Injective (fderivWithin ℝ Φ D y)
  convex : Convex ℝ D
  fat : (interior D).Nonempty
  mem : y ∈ D
  nhds : map Φ (𝓝[D] y) = 𝓝[S] (Φ y)

/-- A closed exterior surface of class `C²` up to its boundary, which is the set of its points on the sphere, with free boundary and with
zero mean curvature off the sphere. -/
structure minimalC2 (S : Set E3) : Prop where
  closed : IsClosed S
  exterior : S ⊆ {X | 1 ≤ ‖X‖}
  rim : ∃ b, surfaceWithRim S b
  charts : ∀ X ∈ S, ∃ Φ D y, boundaryChart S Φ D y ∧ Φ y = X
  free : freeBoundary S
  minimal : ∀ X ∈ S, ‖X‖ ≠ 1 → ∀ N, ‖N‖ = 1 → normalAt S X N → curvatureAt S N X 0

/-- **Elliptic regularity at the free boundary** (proved: `elliptic_regularity`). -/
def ellipticRegularity : Prop := ∀ S : Set E3, minimalC2 S → smoothCharts S

variable {M : Set E3}

/-- **A chart of the graph up to the boundary.** -/
theorem graph_boundaryChart {u : E3 → ℝ} {Γ : E3 → E3} (e : exteriorEmbedding M u Γ) {Φ : Plane → E3} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) (c₃ : ContDiffAt ℝ 3 Φ y) (hu : ContDiffWithinAt ℝ 2 (u ∘ Φ) D y) :
    boundaryChart (Γ '' M) (Γ ∘ Φ) D y := by
  have hX := chart_point h
  have c : ContDiffWithinAt ℝ 2 (Γ ∘ Φ) D y := e.2.2.2 2 Φ D y h (by exact_mod_cast c₃) hu
  obtain ⟨G',d,near⟩ := e.2.2.1 _ hX
  have dΦ := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have t : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le
  have mem : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := t self_mem_nhdsWithin
  have d' : HasFDerivWithinAt (Γ ∘ Φ) (G'.comp (fderiv ℝ Φ y)) D y :=
    (d.comp y (dΦ.hasFDerivWithinAt (s := Φ ⁻¹' M)) fun z hz => hz).mono_of_mem_nhdsWithin mem
  refine ⟨c,?_,h.convex,h.fat,h.mem,?_⟩
  · rw [d'.fderivWithin (uniqueDiffWithinAt_convex h.convex h.fat (subset_closure h.mem))]
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have b := near (fderiv ℝ Φ y v) fun N hN => h.orthogonal hN v
    change G' (fderiv ℝ Φ y v) = 0 at hv
    rw [hv,zero_sub,norm_neg] at b
    have z : fderiv ℝ Φ y v = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (fderiv ℝ Φ y v)])
    exact h.inj (by rw [z,map_zero])
  · rw [← map_map,h.nhds,graph_nhds e hX]
    rfl

/-- **The graph satisfies the hypotheses of the regularity.** -/
theorem graph_minimalC2 {b : ℕ} (rim : surfaceWithRim M b) (con : IsPathConnected M) {β : Phase × ℝ → Phase} {ν : E3 → E3}
    (hν : unitNormalOn M ν) {R w : E3 → ℝ} (e : exteriorEmbedding M w (graphOver β ν w)) (fb : freeBoundary (graphOver β ν w '' M))
    (hR : ∀ X ∈ M, 0 < R X) {μ : ℝ} (hw : heightOn M R μ w) (sm : ∀ X ∈ M, smoothAt M X) (src : sourceEq M β ν R w fun _ => 0) :
    minimalC2 (graphOver β ν w '' M) := by
  obtain ⟨cl,-,ext,-⟩ := graph_topology e con
  refine ⟨cl,ext,⟨b,(graph_topology e con).2.2.2.1 b rim⟩,?_,fb,?_⟩
  · rintro _ ⟨X,hX,rfl⟩
    obtain ⟨Φ,D,y,h,rfl,c₃⟩ := sm X hX
    exact ⟨_,D,y,graph_boundaryChart e h c₃ (hw.smooth Φ D y h c₃),rfl⟩
  · rintro _ ⟨X,hX,rfl⟩ n N n₁ n₂
    obtain ⟨Φ,D,y,h,rfl,c₃⟩ := sm X hX
    exact graph_curvature hν e (fun _ _ => rfl) hR src h c₃ (hw.smooth Φ D y h c₃)
      (chart_interior rim h fun k => n ((e.2.1 _ hX).2.mpr k)) n₁ n₂


end SteklovLean.Realization.Assembly
