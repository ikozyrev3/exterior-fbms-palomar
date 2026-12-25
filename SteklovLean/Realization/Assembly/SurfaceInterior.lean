module

public import SteklovLean.Realization.Assembly.ConvexFrontier
public import SteklovLean.Realization.Finite.ArticlePolygonManifold
public import SteklovLean.Realization.Flux.SideCharts

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Flux.EndDecay
end SteklovLean.Realization.Flux.EndDecay

@[expose] public section

/-! # The charts of a surface with boundary on the sphere

The topological theorems describe a surface `M` by an atlas with values in the half plane, in which the boundary consists of
the points of `M` on the sphere. The geometric theorems use charts `Φ : D → M` on convex sets `D`. The two descriptions agree:
a point off the sphere is an interior point of the domain of each chart. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The map from the ambient space which reads a point of `M` in a chart. -/
def readOff {M : Set E3} (ψ : ↥M → E2) : E3 → E2 := extend Subtype.val ψ 0

theorem readOff_val {M : Set E3} (ψ : ↥M → E2) (x : ↥M) : readOff ψ x.val = ψ x := Subtype.val_injective.extend_apply _ _ _

theorem readOff_continuous {M : Set E3} {ψ : ↥M → E2} {x : ↥M} (h : ContinuousAt ψ x) :
    ContinuousWithinAt (readOff ψ) M x.val := by
  unfold ContinuousWithinAt
  rw [readOff_val,← map_nhds_subtype_val,tendsto_map'_iff]
  exact h.tendsto.congr fun y => (readOff_val ψ y).symm

/-- **A chart point off the sphere is an interior point of the chart.** -/
theorem chart_interior {M : Set E3} {b : ℕ} (hM : surfaceWithRim M b) {Φ : Plane → E3} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) (off : ‖Φ y‖ ≠ 1) : y ∈ interior D := by
  obtain ⟨cs,-,bd,-⟩ := hM
  let X : ↥M := ⟨Φ y,SteklovLean.Realization.Flux.chart_point h⟩
  have int : (𝓡∂ 2).IsInteriorPoint X := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,bd]
    exact off
  let ψ := extChartAt (𝓡∂ 2) X
  have tar : ∀ᶠ q in 𝓝 (ψ X), q ∈ ψ.target := by
    have := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) X
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp int)] at this
  obtain ⟨Y,cY,hY⟩ := immersion_local_parameters (n := 2) (by norm_num) h.smooth h.inj
  have ev : ∀ᶠ Z in 𝓝[M] (Φ y), Φ (Y Z) = Z ∧ Y Z ∈ D ∧ ContinuousAt Y Z := by
    have c : ∀ᶠ Z in 𝓝 (Φ y), ContinuousAt Y Z := (cY.eventually (by simp)).mono fun _ h => h.continuousAt
    have a : ∀ᶠ Z in 𝓝[M] (Φ y), Φ (Y Z) = Z ∧ Y Z ∈ D := by
      rw [← h.nhds]
      change ∀ᶠ z in 𝓝[D] y, Φ (Y (Φ z)) = Φ z ∧ Y (Φ z) ∈ D
      filter_upwards [hY.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h₁ h₂
      rw [h₁]
      exact ⟨rfl,h₂⟩
    exact (a.and (c.filter_mono nhdsWithin_le_nhds)).mono fun Z h => ⟨h.1.1,h.1.2,h.2⟩
  have ev' : ∀ᶠ Z : ↥M in 𝓝 X, Φ (Y Z) = Z ∧ Y Z ∈ D ∧ ContinuousAt Y Z := by
    rw [← map_nhds_subtype_val X] at ev
    exact ev
  let ι := Complex.orthonormalBasisOneI.repr
  let e : ℂ → Plane := fun x => Y (ψ.symm (ψ X+ι x)).val
  let g : Plane → ℂ := fun w => ι.symm (readOff ψ (Φ w)-ψ X)
  have back : Tendsto (fun x : ℂ => ψ X+ι x) (𝓝 0) (𝓝 (ψ X)) := by
    have : Continuous fun x : ℂ => ψ X+ι x := by fun_prop
    simpa using this.tendsto 0
  have sX : ψ.symm (ψ X) = X := extChartAt_to_inv X
  have cs : ∀ᶠ q in 𝓝 (ψ X), ContinuousAt ψ.symm q := by
    filter_upwards [tar.eventually_nhds] with q hq
    exact (continuousOn_extChartAt_symm X).continuousAt hq
  have lim : Tendsto ψ.symm (𝓝 (ψ X)) (𝓝 X) := by
    have := cs.self_of_nhds.tendsto
    rwa [sX] at this
  refine convex_interior_of_disc h.convex h.fat h.mem (e := e) (g := g) ?_ ?_ ?_
  · change Y (ψ.symm (ψ X+ι 0)).val = y
    rw [map_zero,add_zero,sX]
    exact hY.self_of_nhds
  · filter_upwards [back.eventually (cs.and (tar.and (lim.eventually ev')))] with x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hx
    refine ⟨?_,h₄,?_⟩
    · have a : ContinuousAt (fun x : ℂ => (ψ.symm (ψ X+ι x)).val) x :=
        continuous_subtype_val.continuousAt.comp (ContinuousAt.comp (g := ψ.symm) h₁ (by fun_prop))
      exact ContinuousAt.comp (g := Y) h₅ a
    · change ι.symm (readOff ψ (Φ (Y (ψ.symm (ψ X+ι x)).val))-ψ X) = x
      rw [h₃,readOff_val,ψ.right_inv h₂,add_sub_cancel_left,LinearIsometryEquiv.symm_apply_apply]
  · have tΦ : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le
    have src : ∀ᶠ Z in 𝓝[M] (Φ y), ∃ m : Z ∈ M, (⟨Z,m⟩ : ↥M) ∈ ψ.source := by
      have : ∀ᶠ Z : ↥M in 𝓝 X, ∃ m : Z.val ∈ M, (⟨Z.val,m⟩ : ↥M) ∈ ψ.source :=
        Eventually.mono (extChartAt_source_mem_nhds (I := 𝓡∂ 2) X) fun Z hZ => ⟨Z.2,hZ⟩
      rw [← map_nhds_subtype_val X]
      exact this
    have mem : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := (tΦ.eventually self_mem_nhdsWithin)
    have cΦ : ∀ᶠ z in 𝓝[D] y, ContinuousAt Φ z :=
      ((h.smooth.eventually (by simp)).mono fun _ h => h.continuousAt).filter_mono nhdsWithin_le_nhds
    filter_upwards [tΦ.eventually src,eventually_eventually_nhdsWithin.mpr mem,cΦ,
      hY.filter_mono nhdsWithin_le_nhds] with w h₁ h₂ h₃ h₄
    obtain ⟨m,s⟩ := h₁
    constructor
    · have a := readOff_continuous (x := ⟨Φ w,m⟩) (continuousAt_extChartAt' (I := 𝓡∂ 2) (by simpa [ψ] using s))
      have t : Tendsto Φ (𝓝[D] w) (𝓝[M] (Φ w)) :=
        tendsto_nhdsWithin_iff.mpr ⟨h₃.tendsto.mono_left nhdsWithin_le_nhds,h₂⟩
      exact (ι.symm.continuous.tendsto _).comp ((a.tendsto.comp t).sub_const _)
    · change Y (ψ.symm (ψ X+ι (ι.symm (readOff ψ (Φ w)-ψ X)))).val = w
      rw [LinearIsometryEquiv.apply_symm_apply,add_sub_cancel,readOff_val ψ ⟨Φ w,m⟩,ψ.left_inv s]
      exact h₄


end SteklovLean.Realization.Assembly
