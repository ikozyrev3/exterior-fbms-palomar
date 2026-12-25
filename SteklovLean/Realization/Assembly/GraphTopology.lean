module

public import Mathlib
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Embedding.EmbeddedTube
public import SteklovLean.Realization.Finite.ArticleIntrinsicRank
public import SteklovLean.Realization.Finite.ArticlePolygonManifold

@[expose] public section

/-! # The topology of the graph over a surface

If `Γ` embeds `M` in the exterior of the ball (`exteriorEmbedding`), then the image has the same topology as `M`: it is closed and
connected, its part on the sphere consists of the same number of circles, and the rank after capping is the same. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Embedding

local notation "E3" => ExteriorAmbient

variable {M N : Set E3}

/-- A homeomorphism which preserves the part on the sphere transports the topological surface with its boundary circles. -/
theorem surfaceWithRim_transport {b : ℕ} (h : surfaceWithRim M b) (e : ↥M ≃ₜ ↥N) (he : ∀ X, ‖(e X).val‖ = 1 ↔ ‖X.val‖ = 1) :
    surfaceWithRim N b := by
  obtain ⟨cM,-,bd,⟨c⟩,n⟩ := h
  let cN : ChartedSpace (EuclideanHalfSpace 2) ↥N :=
    { atlas := (fun f => e.symm.toOpenPartialHomeomorph.trans f) '' atlas (EuclideanHalfSpace 2) ↥M
      chartAt := fun Y => e.symm.toOpenPartialHomeomorph.trans (chartAt (EuclideanHalfSpace 2) (e.symm Y))
      mem_chart_source := fun Y => ⟨mem_univ _,mem_chart_source _ (e.symm Y)⟩
      chart_mem_atlas := fun Y => mem_image_of_mem _ (chart_mem_atlas _ (e.symm Y)) }
  have bd' : ∀ Y : ↥N, (𝓡∂ 2).IsBoundaryPoint Y ↔ ‖Y.val‖ = 1 := by
    intro Y
    have a := he (e.symm Y)
    rw [e.apply_symm_apply] at a
    rw [a,← bd (e.symm Y)]
    exact Iff.rfl
  have eq : e '' (𝓡∂ 2).boundary ↥M = (𝓡∂ 2).boundary ↥N := by
    ext Y
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact (bd' _).mpr ((he X).mpr ((bd X).mp hX))
    · intro hY
      refine ⟨e.symm Y,(bd _).mpr ?_,e.apply_symm_apply Y⟩
      rw [← he,e.apply_symm_apply]
      exact (bd' Y).mp hY
  let g := (e.image ((𝓡∂ 2).boundary ↥M)).trans (Homeomorph.setCongr eq)
  exact ⟨cN,inferInstance,bd',⟨c.trans g⟩,
    (Nat.card_congr (HuberConnectedCompactExhaustion.connectedComponentsEquivOfHomeomorph g)).symm.trans n⟩

/-- The graph map as a homeomorphism onto the graph. -/
def graphHomeomorph {u : E3 → ℝ} {Γ : E3 → E3} (h : exteriorEmbedding M u Γ) : ↥M ≃ₜ ↥(Γ '' M) :=
  h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by rw [← image_eq_range]))

theorem graphHomeomorph_val {u : E3 → ℝ} {Γ : E3 → E3} (h : exteriorEmbedding M u Γ) (X : ↥M) :
    (graphHomeomorph h X).val = Γ X := rfl

/-- **The topology of the graph.** -/
theorem graph_topology {u : E3 → ℝ} {Γ : E3 → E3} (h : exteriorEmbedding M u Γ) (con : IsPathConnected M) :
    IsClosed (Γ '' M) ∧ IsPathConnected (Γ '' M) ∧ Γ '' M ⊆ {X | 1 ≤ ‖X‖} ∧
      (∀ b, surfaceWithRim M b → surfaceWithRim (Γ '' M) b) ∧
      ∀ n, markedCapRank {x : ↥M | ‖x.val‖ = 1} n → markedCapRank {x : ↥(Γ '' M) | ‖x.val‖ = 1} n := by
  have nm (X : ↥M) : ‖(graphHomeomorph h X).val‖ = 1 ↔ ‖X.val‖ = 1 := (h.2.1 X X.2).2
  have cΓ : ContinuousOn Γ M := continuousOn_iff_continuous_restrict.mpr h.1.continuous
  refine ⟨?_,con.image' cΓ,?_,fun b k => surfaceWithRim_transport k (graphHomeomorph h) nm,fun n k => ?_⟩
  · rw [image_eq_range]
    exact h.1.isClosed_range
  · rintro _ ⟨X,hX,rfl⟩
    exact (h.2.1 X hX).1
  · refine k.transport (graphHomeomorph h) ?_
    ext Y
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact (nm X).mpr hX
    · intro hY
      refine ⟨(graphHomeomorph h).symm Y,(nm _).mp ?_,Homeomorph.apply_symm_apply _ _⟩
      rw [Homeomorph.apply_symm_apply]
      exact hY


end SteklovLean.Realization.Assembly
