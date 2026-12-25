module

public import SteklovLean.Realization.Finite.SourceGraphPunctureEnds

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite

/-- Restrict the actual chart by reducing its punctured target disk. -/
def shrinkPunctureChart {M : Type*} [TopologicalSpace M]
    (q : OpenPartialHomeomorph M ℂ) (r : ℝ) : OpenPartialHomeomorph M ℂ :=
  (q.symm.restrOpen (Metric.ball (0 : ℂ) r) Metric.isOpen_ball).symm

theorem shrinkPunctureChart_source {M : Type*} [TopologicalSpace M]
    (q : OpenPartialHomeomorph M ℂ) (r : ℝ) :
    (shrinkPunctureChart q r).source = q.source ∩ q ⁻¹' Metric.ball (0 : ℂ) r := rfl

theorem shrinkPunctureChart_target {M : Type*} [TopologicalSpace M]
    (q : OpenPartialHomeomorph M ℂ) {R r : ℝ} (ht : q.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < R})
    (hr : r ≤ R) : (shrinkPunctureChart q r).target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < r} := by
  change q.target ∩ Metric.ball (0 : ℂ) r = _
  rw [ht]
  ext w
  simp only [mem_inter_iff,mem_ofPred_eq,Metric.mem_ball,dist_zero_right]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.trans_le hr⟩,h.2⟩⟩

universe u

/-- Lift the complex parameter carrier to the universe of the source paths.
This permits the exact arbitrary-path equivalence to be used in both directions. -/
theorem inverse_puncture_limit_of_path_equivalence
    {M : Type u} [TopologicalSpace M] (q : OpenPartialHomeomorph M ℂ) (f : Filter M)
    {R : ℝ} (hR : 0 < R) (ht : q.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < R})
    (hend : ∀ (α : Type u) (l : Filter α) (z : α → M),
      Tendsto z l f ↔ (∀ᶠ a in l, z a ∈ q.source) ∧
        Tendsto (fun a ↦ q (z a)) l (𝓝[≠] (0 : ℂ))) :
    Tendsto q.symm (𝓝[≠] (0 : ℂ)) f := by
  have htmem : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ q.target := by
    have hb : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < R :=
      (continuous_norm.tendsto 0).eventually (Iio_mem_nhds (by simpa using hR))
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hn
    rw [ht]
    exact ⟨by simpa using hn,hw⟩
  let l : Filter (ULift.{u} ℂ) := Filter.map ULift.up (𝓝[≠] (0 : ℂ))
  have hd : Tendsto (ULift.down : ULift.{u} ℂ → ℂ) l (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_map'_iff]
    exact tendsto_id
  have hz := (hend (ULift.{u} ℂ) l (fun w ↦ q.symm w.down)).mpr
    ⟨(hd.eventually htmem).mono (fun w hw ↦ q.map_target hw),
      hd.congr' ((hd.eventually htmem).mono (fun w hw ↦ (q.right_inv hw).symm))⟩
  simpa only [Function.comp_def,ULift.down_up] using hz.comp
    (show Tendsto (ULift.up : ℂ → ULift.{u} ℂ) (𝓝[≠] (0 : ℂ)) l from tendsto_map)

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- A smaller genuine conformal disk lies in ANY actual native end
neighborhood, and still contains a whole original source tail. -/
theorem RegularGraphEndPresentation.shrink_puncture_into_native_neighborhood {n : WithTop ℕ∞}
    (G : RegularGraphEndPresentation F.toFun) (q : OpenPartialHomeomorph M ℂ)
    {R : ℝ} (hR : 0 < R) (ht : q.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < R})
    (hq : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) n q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) n q.symm q.target)
    (hsource : q.source ∈ nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous))
    (hlim : Tendsto q (nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous)) (𝓝[≠] (0 : ℂ)))
    (hi : Tendsto q.symm (𝓝[≠] (0 : ℂ))
      (nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous)))
    (U : Set M) (hU : U ∈ nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous)) :
    ∃ e : OpenPartialHomeomorph M ℂ, ∃ r L : ℝ, 0 < r ∧
      e.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < r} ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) n e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) n e.symm e.target ∧
      G.tail L ⊆ e.source ∧ e.source ⊆ q.source ∩ U ∧
      (e : M → ℂ) = q := by
  obtain ⟨ε,hε,hbound⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hi.eventually hU))
  let r := min (ε/2) (R/2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r ≤ R := (min_le_right _ _).trans (by linarith)
  have hrε : r ≤ ε := (min_le_left _ _).trans (by linarith)
  let e := shrinkPunctureChart q r
  have hes := shrinkPunctureChart_source q r
  have het := shrinkPunctureChart_target q ht hrR
  have hsub : e.source ⊆ q.source ∩ U := by
    rw [hes]
    rintro x ⟨hx,hsmall⟩
    have htq := q.map_source hx
    rw [ht] at htq
    have hne : q x ∈ ({0} : Set ℂ)ᶜ := by simpa using htq.1
    have hh := hbound (y := q x) (by
      simpa only [Metric.mem_ball,dist_zero_right] using
        (Metric.mem_ball.mp hsmall).trans_le hrε) hne
    rw [q.left_inv hx] at hh
    exact ⟨hx,hh⟩
  have hmem : e.source ∈ nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous) := by
    have hb : Metric.ball (0 : ℂ) r ∈ 𝓝[≠] (0 : ℂ) := by
      apply nhdsWithin_le_nhds
      exact Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_self] using hr)
    rw [hes]
    exact inter_mem hsource (hlim.eventually hb)
  obtain ⟨L,hGL,h1L,htail⟩ :=
    (G.mem_nativeEndFilter_iff_tail F.contMDiff_two.continuous e.source).mp hmem
  refine ⟨e,r,L,hr,het,?_,?_,htail,hsub,rfl⟩
  · exact hq.mono (fun x hx ↦ (hsub hx).1)
  · apply hqi.mono
    intro w hw
    change w ∈ q.target ∩ Metric.ball (0 : ℂ) r at hw
    exact hw.1


open CompactComplementEnds SourceEndNeighborhoods
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


end SteklovLean.Realization.Finite


