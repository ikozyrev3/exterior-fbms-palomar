module

public import SteklovLean.FinitePunctureCompactness
public import SteklovLean.Realization.Finite.SourceGraphPunctureEnds

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite

/-- Moving finitely many ORIGINAL graph tails outward only discards compact
closed collars. The compact remainder is derived from a geometric tail cover. -/
theorem isCompact_complement_finite_regular_tails
    {M J : Type*} [TopologicalSpace M] [Finite J] {X : M → ExteriorAmbient}
    (G : J → RegularGraphEndPresentation X) (A : J → ℝ)
    (hA : ∀ j, (G j).radius < A j) (K : Set M) (hK : IsCompact K)
    (hcover : K ∪ ⋃ j, (G j).tail (A j) = univ) (T : J → ℝ) :
    IsCompact ((⋃ j, (G j).tail (T j))ᶜ) := by
  have hc : IsCompact (K ∪ ⋃ j, (G j).closedCollar (A j) (T j)) :=
    hK.union (isCompact_iUnion (fun j ↦ (G j).closedCollar_isCompact (hA j) (T j)))
  apply IsCompact.of_isClosed_subset hc (isOpen_iUnion (fun j ↦ (G j).tail_isOpen (T j))).isClosed_compl
  intro x hx
  have hxcover : x ∈ K ∪ ⋃ j, (G j).tail (A j) := by rw [hcover]; exact mem_univ x
  rcases hxcover with hxK | hxend
  · exact Or.inl hxK
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hxend
    right
    apply mem_iUnion.mpr
    refine ⟨j,(G j).tail_diff_subset_closedCollar (A j) (T j) ⟨hj,?_⟩⟩
    intro ht
    exact hx (mem_iUnion.mpr ⟨j,ht⟩)

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureCompactness
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Exact small-coordinate truncations are compact, rather than being
supplied as an extra premise, for a finite geometric graph-tail cover. -/
theorem isCompact_conformal_truncation_of_regular_tail_cover
    {J : Type*} [Finite J] (G : J → RegularGraphEndPresentation F.toFun)
    (A : J → ℝ) (hA : ∀ j, (G j).radius < A j) (K : Set M) (hK : IsCompact K)
    (hcover : K ∪ ⋃ j, (G j).tail (A j) = univ)
    (p : J → OpenPartialHomeomorph M ℂ) (L rho : J → ℝ)
    (htail : ∀ j, (G j).tail (L j) ⊆ (p j).source)
    (hrho : ∀ j, 0 < rho j)
    (hlim : ∀ j, Tendsto (p j) (nativeSourceEndFilter ((G j).sourceEnd F.contMDiff_two.continuous))
      (𝓝[≠] (0 : ℂ))) : IsCompact (truncatedCore p rho) := by
  classical
  have hs : ∀ j, ∃ T : ℝ, (G j).tail T ⊆ (p j).source ∩ (p j) ⁻¹' Metric.ball (0 : ℂ) (rho j) := by
    intro j
    have hb : Metric.ball (0 : ℂ) (rho j) ∈ 𝓝[≠] (0 : ℂ) := by
      apply nhdsWithin_le_nhds
      exact Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_self] using hrho j)
    have hm : (p j).source ∩ (p j) ⁻¹' Metric.ball (0 : ℂ) (rho j) ∈
        nativeSourceEndFilter ((G j).sourceEnd F.contMDiff_two.continuous) :=
      inter_mem (Filter.mem_of_superset
        ((G j).tail_mem_nativeSourceEndFilter F.contMDiff_two.continuous (L j)) (htail j))
        ((hlim j).eventually hb)
    obtain ⟨T,hGT,h1T,hsub⟩ :=
      ((G j).mem_nativeEndFilter_iff_tail F.contMDiff_two.continuous _).mp hm
    exact ⟨T,hsub⟩
  choose T hT using hs
  apply IsCompact.of_isClosed_subset
    (isCompact_complement_finite_regular_tails G A hA K hK hcover T) (isClosed_truncatedCore p rho)
  intro x hx hxt
  obtain ⟨j,hj⟩ := mem_iUnion.mp hxt
  have hh := hT j hj
  have hn := hx j hh.1
  exact (not_lt_of_ge hn) (by simpa only [mem_preimage,Metric.mem_ball,dist_zero_right] using hh.2)


end SteklovLean.Realization.Finite


