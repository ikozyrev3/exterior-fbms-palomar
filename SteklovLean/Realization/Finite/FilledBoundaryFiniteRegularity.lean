module

public import SteklovLean.Realization.Finite.FilledFiniteRegularity

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Metric Set Filter Bundle Manifold Topology ChartedSpace IsManifold
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite.FilledBoundaryFiniteRegularity
open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureChartedSpace FinitePunctureHalfSpaceCharts
variable {n : WithTop ℕ∞} {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) n M]

theorem ofOriginal_isInteriorPoint_iff (hn : n ≤ ∞) (h1 : 1 ≤ n)
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) n
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) n
      (p l).symm (p l).target)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (𝓡∂ 2).IsInteriorPoint (ofOriginal q : Filling (M := M) (J := J)) ↔
      (𝓡∂ 2).IsInteriorPoint q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) n (Filling (M := M) (J := J)) :=
    FilledFiniteRegularity.filling_isManifold hn
      p R hR htarget hdisjoint hp hpInv
  let e := chartAt (EuclideanHalfSpace 2) q
  let eFill := liftedOriginalChart p R hR htarget e
  have heSource : q ∈ e.source := mem_chart_source _ q
  have heAtlas : e ∈ atlas (EuclideanHalfSpace 2) M := chart_mem_atlas _ q
  have heFillSource : (ofOriginal q : Filling (M := M) (J := J)) ∈ eFill.source := by
    dsimp [eFill, liftedOriginalChart]
    exact ⟨q, heSource, rfl⟩
  have heFillAtlas : eFill ∈ atlas (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) := by
    dsimp [eFill, e]
    rw [← fillingChartedSpace_chartAt_ofOriginal p R hR htarget
      (halfSpaceFilledChart p R hR htarget hdisjoint)
      (puncture_mem_halfSpaceFilledChart_source
        p R hR htarget hdisjoint) q]
    exact chart_mem_atlas _ _
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas
      (n := n) (ne_of_gt (lt_of_lt_of_le zero_lt_one h1)) heFillAtlas heFillSource,
    (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas
      (n := n) (ne_of_gt (lt_of_lt_of_le zero_lt_one h1)) heAtlas heSource]
  simp only [eFill, liftedOriginalChart,
    OpenPartialHomeomorph.lift_openEmbedding_target,
    OpenPartialHomeomorph.extend_target]
  change (𝓡∂ 2) (eFill (ofOriginal q)) ∈
      interior ((𝓡∂ 2).symm ⁻¹' e.target ∩ range (𝓡∂ 2)) ↔
    (𝓡∂ 2) (e q) ∈
      interior ((𝓡∂ 2).symm ⁻¹' e.target ∩ range (𝓡∂ 2))
  have happ : eFill (ofOriginal q) = e q := by
    dsimp [eFill, liftedOriginalChart]
    exact OpenPartialHomeomorph.lift_openEmbedding_apply e
      (isOpenEmbedding_ofOriginal p R hR htarget)
  rw [happ]

/-- Boundary status of every original point is preserved and reflected. -/
theorem ofOriginal_isBoundaryPoint_iff (hn : n ≤ ∞) (h1 : 1 ≤ n)
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) n
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) n
      (p l).symm (p l).target)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (𝓡∂ 2).IsBoundaryPoint (ofOriginal q : Filling (M := M) (J := J)) ↔
      (𝓡∂ 2).IsBoundaryPoint q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) n (Filling (M := M) (J := J)) :=
    FilledFiniteRegularity.filling_isManifold hn
      p R hR htarget hdisjoint hp hpInv
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint,
    (𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint,
    ofOriginal_isInteriorPoint_iff hn h1 p R hR htarget hdisjoint hp hpInv q]

/-- Exact boundary formula: filling finitely many interior punctures introduces
no new boundary points and removes no old ones. -/
theorem boundary_filling_eq_image (hn : n ≤ ∞) (h1 : 1 ≤ n)
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) n
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) n
      (p l).symm (p l).target) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (𝓡∂ 2).boundary (Filling (M := M) (J := J)) =
      ofOriginal '' (𝓡∂ 2).boundary M := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) n (Filling (M := M) (J := J)) :=
    FilledFiniteRegularity.filling_isManifold hn
      p R hR htarget hdisjoint hp hpInv
  ext x
  cases x with
  | inl q =>
      change (𝓡∂ 2).IsBoundaryPoint (ofOriginal q) ↔
        ofOriginal q ∈ ofOriginal '' (𝓡∂ 2).boundary M
      rw [ofOriginal_isBoundaryPoint_iff hn h1
        p R hR htarget hdisjoint hp hpInv q]
      change (𝓡∂ 2).IsBoundaryPoint q ↔
        ∃ q', (𝓡∂ 2).IsBoundaryPoint q' ∧ ofOriginal q' = ofOriginal q
      constructor
      · intro hq
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q', hq', hqq'⟩
        exact (Sum.inl.inj hqq') ▸ hq'
  | inr l =>
      change (𝓡∂ 2).IsBoundaryPoint (puncture l) ↔
        puncture l ∈ ofOriginal '' (𝓡∂ 2).boundary M
      have hi := FilledFiniteRegularity.filling_puncture_isInteriorPoint hn h1
        p R hR htarget hdisjoint hp hpInv l
      rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint]
      constructor
      · intro hni
        exact (hni hi).elim
      · rintro ⟨q, _hq, hq⟩
        intro _hi
        exact Sum.inl_ne_inr
          (show (Sum.inl q : M ⊕ J) = Sum.inr l from hq)


end SteklovLean.Realization.Finite.FilledBoundaryFiniteRegularity

namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


