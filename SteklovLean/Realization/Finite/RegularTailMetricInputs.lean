module

public import SteklovLean.FinitePunctureStandingGeometry
public import SteklovLean.Realization.Finite.RegularTailCoverCompactness
public import SteklovLean.Realization.Finite.SourceGraphInteriorGeometry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureCompactness
open FinitePunctureStandingGeometry
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Construct EVERY standing topological field from actual finite graph-tail
coverage and genuine chart properties. No compact coordinate core is assumed. -/
def standingEndGeometry_of_regular_tail_cover
    {J : Type*} [Fintype J] (G : J → RegularGraphEndPresentation F.toFun)
    (A : J → ℝ) (hA : ∀ j, (G j).radius < A j) (K : Set M) (hK : IsCompact K)
    (hcover : K ∪ ⋃ j, (G j).tail (A j) = univ)
    (p : J → OpenPartialHomeomorph M ℂ) (R L : J → ℝ)
    (hR : ∀ j, 0 < R j) (ht : ∀ j, (p j).target = Metric.ball (0 : ℂ) (R j) \ {0})
    (hd : ∀ {i j : J}, i ≠ j → Disjoint (p i).source (p j).source)
    (htail : ∀ j, (G j).tail (L j) ⊆ (p j).source)
    (hsub : ∀ j, (p j).source ⊆ (G j).source)
    (hlim : ∀ j, Tendsto (p j) (nativeSourceEndFilter ((G j).sourceEnd F.contMDiff_two.continuous))
      (𝓝[≠] (0 : ℂ)))
    (hinf : FinitePunctureHausdorff.PuncturesLieAtInfinity p R) : StandingEndGeometry p R := by
  have hc := isCompact_conformal_truncation_of_regular_tail_cover F G A hA K hK hcover p L
    (fun j ↦ R j/2) htail (fun j ↦ half_pos (hR j)) hlim
  have hcore : IsCompact (punctureCore p) :=
    isCompact_punctureCore_of_isCompact_truncatedCore p (fun j ↦ R j/2) hc
  have hboundary : (𝓡∂ 2).boundary M ⊆ punctureCore p := by
    intro x hx
    change x ∉ ⋃ j, (p j).source
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact Set.disjoint_left.mp ((G j).source_disjoint_boundary F.isImmersion) (hsub j hj) hx
  exact StandingEndGeometry.ofArticleHypotheses p R hR ht hd (punctureCore p) hcore hboundary
    (punctureCore_compl p) hc hinf


open FinitePunctureCutoffFamily ConformalMetricPatching


end SteklovLean.Realization.Finite


