module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.FinitePunctureOpenCharts
public import SteklovLean.Realization.Finite.CapFiniteCurvature

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CompactComplementEnds
end SteklovLean.CompactComplementEnds
namespace SteklovLean.FinitePunctureConformalMetricOverlap
end SteklovLean.FinitePunctureConformalMetricOverlap
namespace SteklovLean.FinitePunctureCutoffFamily
end SteklovLean.FinitePunctureCutoffFamily
namespace SteklovLean.FinitePunctureGlobalConformalMultiplier
end SteklovLean.FinitePunctureGlobalConformalMultiplier
namespace SteklovLean.FinitePunctureHalfSpaceCharts
end SteklovLean.FinitePunctureHalfSpaceCharts
namespace SteklovLean.FinitePunctureSmoothTransitions
end SteklovLean.FinitePunctureSmoothTransitions
namespace SteklovLean.FinitePunctureStandingGeometry
end SteklovLean.FinitePunctureStandingGeometry
namespace SteklovLean.SourceEndNeighborhoods
end SteklovLean.SourceEndNeighborhoods

@[expose] public section

/-! Compact metric filling from finite curvature and actual outer graph charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureStandingGeometry
open FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
open CompactComplementEnds SourceEndNeighborhoods FinitePunctureOpenCharts
open FinitePunctureConformalMetricOverlap
open FinitePunctureCutoffFamily FinitePunctureGlobalConformalMultiplier


/-- The actual inclusion into the filled surface tends to the labelled
puncture along the native end filter whenever its puncture coordinate does. -/
theorem tendsto_ofOriginal_puncture_of_coordinate
    {M J : Type*} [TopologicalSpace M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ j, 0 < R j)
    (ht : ∀ j, (p j).target = Metric.ball (0 : ℂ) (R j) \ {0})
    (hd : ∀ {i j}, i ≠ j → Disjoint (p i).source (p j).source)
    (j : J) (f : Filter M) (hs : (p j).source ∈ f)
    (hl : Tendsto (p j) f (𝓝[≠] (0 : ℂ))) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Tendsto (ofOriginal : M → Filling (M := M) (J := J)) f (𝓝 (puncture j)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let c := filledChart p R hR ht hd j
  have hz : (0 : ℂ) ∈ c.target := by
    rw [show c.target = Metric.ball (0 : ℂ) (R j) from filledChart_target p R hR ht hd j]
    simpa using hR j
  have hlim : Tendsto (fun x ↦ c.symm (p j x)) f (𝓝 (puncture j)) := by
    have hc := (c.continuousAt_symm hz).tendsto.comp (hl.mono_right nhdsWithin_le_nhds)
    simpa only [c, Function.comp_def, filledChart_symm_zero] using hc
  apply hlim.congr'
  filter_upwards [hs] with x hx
  change (filledChart p R hR ht hd j).symm (p j x) = ofOriginal x
  have hc : ofOriginal x ∈ (filledChart p R hR ht hd j).source := by
    rw [filledChart_source, range_filledDiskMap_eq p R hR ht]
    exact Or.inr ⟨x,hx,rfl⟩
  rw [← filledChart_ofOriginal p R hR ht hd j hx]
  exact (filledChart p R hR ht hd j).left_inv hc

/-- The filled chart identifies its puncture neighborhood with the
restricted original coordinate filter. -/
theorem comap_ofOriginal_puncture
    {M J : Type*} [TopologicalSpace M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ j, 0 < R j)
    (ht : ∀ j, (p j).target = Metric.ball (0 : ℂ) (R j) \ {0})
    (hd : ∀ {i j}, i ≠ j → Disjoint (p i).source (p j).source) (j : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    comap (ofOriginal : M → Filling (M := M) (J := J)) (𝓝 (puncture j)) =
      comap (p j) (𝓝[≠] (0 : ℂ)) ⊓ 𝓟 (p j).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let c := filledChart p R hR ht hd j
  have hj : puncture j ∈ c.source := by
    rw [show c.source = range (filledDiskMap p R j) from filledChart_source p R hR ht hd j,
      range_filledDiskMap_eq p R hR ht j]
    exact Or.inl rfl
  have hsrc : ∀ᶠ x in comap (ofOriginal : M → Filling (M := M) (J := J)) (𝓝 (puncture j)),
      x ∈ (p j).source := by
    have h := preimage_mem_comap (m := (ofOriginal : M → Filling (M := M) (J := J)))
      (c.open_source.mem_nhds hj)
    filter_upwards [h] with x hx
    rw [show c.source = range (filledDiskMap p R j) from filledChart_source p R hR ht hd j,
      range_filledDiskMap_eq p R hR ht j] at hx
    rcases hx with hx | ⟨y,hy,he⟩
    · exact False.elim (by
        have hh : ofOriginal x = (puncture j : Filling (M := M) (J := J)) := hx
        exact ofOriginal_ne_puncture x j hh)
    · exact (ofOriginal_injective he).symm ▸ hy
  have hcoord : Tendsto (p j)
      (comap (ofOriginal : M → Filling (M := M) (J := J)) (𝓝 (puncture j)))
      (𝓝[≠] (0 : ℂ)) := by
    have h := (c.continuousAt hj).tendsto.comp
      (tendsto_comap (f := (ofOriginal : M → Filling (M := M) (J := J)))
        (x := 𝓝 (puncture j)))
    have hzero : c (puncture j) = 0 := filledChart_puncture p R hR ht hd j
    rw [hzero] at h
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply h.congr'
      filter_upwards [hsrc] with x hx
      exact filledChart_ofOriginal p R hR ht hd j hx
    · filter_upwards [hsrc] with x hx
      have hh := (p j).map_source hx
      rw [ht j] at hh
      exact hh.2
  apply le_antisymm
  · exact le_inf (Filter.map_le_iff_le_comap.mp hcoord) (le_principal_iff.mpr hsrc)
  · have hf := tendsto_ofOriginal_puncture_of_coordinate p R hR ht hd j
      (comap (p j) (𝓝[≠] (0 : ℂ)) ⊓ 𝓟 (p j).source)
      (mem_inf_of_right (mem_principal_self _))
      (tendsto_comap.mono_left inf_le_left)
    exact Filter.map_le_iff_le_comap.mp hf

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {b : ℕ} (rim : (𝓡∂ 2).boundary M ≃ₜ RimFamily (fun _ : Fin b ↦ (1 : ℝ)))
  (F : C2Immersion 3 (M := M) (𝓡∂ 2)) (S : ArticleExteriorMinimalSurface F)
  [MeasurableSpace (CapFiniteCurvature.Carrier rim)] [BorelSpace (CapFiniteCurvature.Carrier rim)]
  [SecondCountableTopology (CapFiniteCurvature.Carrier rim)] [T2Space (CapFiniteCurvature.Carrier rim)]
  [ChartedSpace (ℝ × ℝ) (CapFiniteCurvature.Carrier rim)]
  [IsManifold 𝓘(ℝ,ℝ × ℝ) ∞ (CapFiniteCurvature.Carrier rim)]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,ℝ × ℝ) ∞ (ℝ × ℝ)
    (fun p : CapFiniteCurvature.Carrier rim ↦ TangentSpace 𝓘(ℝ,ℝ × ℝ) p))
  (ho : ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ × ℝ) ∞ (CapFiniteCurvature.originalMap rim))
  (hMetric : ∀ x : M, ∀ v w : TangentSpace (𝓡∂ 2) x,
    g.inner (CapFiniteCurvature.originalMap rim x)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ,ℝ × ℝ) (CapFiniteCurvature.originalMap rim) x v)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ,ℝ × ℝ) (CapFiniteCurvature.originalMap rim) x w) =
      pullbackInner F x v w)
  (hOrig : ∀ x : M, (𝓡∂ 2).IsInteriorPoint x →
    TransferredOriginalMetric.ChartDataAt (𝓡∂ 2)
      (CapFiniteCurvature.originalMap rim) (CapFiniteCurvature.originalMap rim x))
  (hinj : ∀ x, Function.Injective
    (mfderiv (𝓡∂ 2) 𝓘(ℝ,ℝ × ℝ) (CapFiniteCurvature.originalMap rim) x))


end SteklovLean.Realization.Finite


