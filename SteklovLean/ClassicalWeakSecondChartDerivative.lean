module

public import SteklovLean.ClassicalWeakChartDerivative

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.ClassicalWeakSecondChartDerivative
open ClosableManifold WeakDeriv ClassicalWeakChartDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Local C2 regularity survives the actual chart representative and its zero extension. -/
theorem contDiffAt_chartRep (c : M) {S : Set M} (hS : IsOpen S) {r : M → ℝ}
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) 2 r S) {y : E} (hy : y ∈ modelDomain I c S) :
    ContDiffAt ℝ 2 (chartRep I c r) y := by
  have ht : (extChartAt I c).target ∈ 𝓝 y :=
    mem_of_superset ((isOpen_chartU I c).mem_nhds hy.1) (chartU_subset_target I c)
  have hi : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I c).symm y :=
    (contMDiffWithinAt_extChartAt_symm_target c (chartU_subset_target I c hy.1)).contMDiffAt ht
  have hF := (hr _ hy.2).contMDiffAt (hS.mem_nhds hy.2)
  exact (hF.comp y hi).contDiffAt.congr_of_eventuallyEq (chartRep_eventuallyEq I c r hy.1)

variable (μ : Measure E) [μ.IsAddHaarMeasure]


end SteklovLean.ClassicalWeakSecondChartDerivative


