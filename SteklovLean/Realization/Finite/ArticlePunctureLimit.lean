module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.FinitePunctureOpenCharts
public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.Realization.Finite.InteriorPunctureNeighborhoods

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff

@[expose] public section

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space Y] [T2Space Z] [CompactSpace Z] {i : X → Y} {j : X → Z}

omit [T2Space Z] [CompactSpace Z] in
theorem missingPoint_avoids (hi : IsEmbedding i) (hj : IsEmbedding j)
    {y : Y} (hy : y ∉ range i) {K : Set Z} (hc : IsCompact K) (hk : K ⊆ range j) :
    Kᶜ ∈ map j (comap i (𝓝 y)) := by
  have hu := ((hj.isInducing.isCompact_preimage' hc hk).image hi.continuous).isClosed
  have hm : y ∉ i '' (j ⁻¹' K) := by rintro ⟨x,_,rfl⟩; exact hy (mem_range_self _)
  exact mem_comap.mpr ⟨_,hu.isOpen_compl.mem_nhds hm,fun x hx h => hx ⟨x,h,rfl⟩⟩

theorem missingPoint_limit (hi : IsEmbedding i) (hd : DenseRange i) (hj : IsEmbedding j)
    (hf : (range j)ᶜ.Finite) {y : Y} (hy : y ∉ range i)
    (hb : ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (i ⁻¹' V)) :
    ∃ z, Tendsto j (comap i (𝓝 y)) (𝓝 z) := by
  let F := map j (comap i (𝓝 y))
  have di : IsDenseInducing i := ⟨hi.isInducing,hd⟩
  have := di.comap_nhds_neBot y
  obtain ⟨z,hz⟩ := exists_clusterPt_of_compactSpace F
  refine ⟨z,?_⟩
  intro S hS
  have hu : S ∩ ((range j)ᶜ \ {z})ᶜ ∈ 𝓝 z :=
    inter_mem hS ((hf.sdiff).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
  obtain ⟨V,ho,hzV,hV⟩ := (isCompact_singleton (x := z)).exists_isOpen_closure_subset
    (by rwa [nhdsSet_singleton])
    (U := S ∩ ((range j)ᶜ \ {z})ᶜ)
  have hmem := singleton_subset_iff.mp hzV
  have sub : closure V \ V ⊆ range j := by
    intro w hw
    by_contra hn
    exact (hV hw.1).2 ⟨hn,fun e => hw.2 ((mem_singleton_iff.mp e).symm ▸ hmem)⟩
  have hav := missingPoint_avoids hi hj hy (isClosed_closure.inter ho.isClosed_compl).isCompact sub
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp (mem_map.mp hav)
  obtain ⟨W,hW,hwu,hconn⟩ := hb U hU
  have hm : j '' (i ⁻¹' W) ∈ F :=
    mem_map.mpr (mem_comap.mpr ⟨W,hW,subset_preimage_image _ _⟩)
  have hint := clusterPt_iff_nonempty.mp hz (ho.mem_nhds hmem) hm
  have hs := (hconn.image j hj.continuous.continuousOn).subset_of_closure_inter_subset ho
    (by rwa [inter_comm]) (by
      rintro _ ⟨hcl,x,hx,rfl⟩
      by_contra hn
      exact hsub (hwu hx) ⟨hcl,hn⟩)
  exact mem_of_superset hm (fun _ h => (hV (subset_closure (hs h))).1)

def punctureCharts (i : X → Y) :=
  (range i)ᶜ.Finite ∧ ∀ y ∉ range i,
    ∃ e : OpenPartialHomeomorph Y ℂ, y ∈ e.source ∧ e y = 0

theorem punctureCharts.extension (hi : IsEmbedding i) (hd : DenseRange i)
    (hj : IsEmbedding j) (pi : punctureCharts i) (fj : (range j)ᶜ.Finite) :
    ∃ f : Y → Z, Continuous f ∧ ∀ x, f (i x) = j x := by
  have di : IsDenseInducing i := ⟨hi.isInducing,hd⟩
  refine ⟨di.extend j,di.continuous_extend ?_,di.extend_eq hj.continuous⟩
  intro y
  by_cases hy : y ∈ range i
  · obtain ⟨x,rfl⟩ := hy
    exact ⟨j x,by rw [← di.nhds_eq_comap]; exact hj.continuous.continuousAt⟩
  apply missingPoint_limit hi hd hj fj hy
  intro U hU
  obtain ⟨e,he,hz⟩ := pi.2 y hy
  let O := ((range i)ᶜ \ {y})ᶜ
  have ho : IsOpen O := pi.1.sdiff.isClosed.isOpen_compl
  obtain ⟨W,hw,hwop,hyW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V,op,mem,sub,_,conn,_⟩ := InteriorPunctureNeighborhoods.chart_neighborhood_basis
    e y he hz (W ∩ O) (hwop.inter ho) ⟨hyW,fun h => h.2 rfl⟩
  refine ⟨V 0,(op 0).mem_nhds (mem 0),fun _ h => hw (sub 0 h).1,?_⟩
  apply hi.isInducing.isPreconnected_image.mp
  rw [image_preimage_eq_inter_range]
  have eq : V 0 ∩ range i = V 0 \ {y} := by
    ext z
    exact ⟨fun h => ⟨h.1,fun hzy => hy (mem_singleton_iff.mp hzy ▸ h.2)⟩,
      fun h => ⟨h.1,Classical.byContradiction fun hn => (sub 0 h.1).2 ⟨hn,h.2⟩⟩⟩
  rw [eq]
  exact (conn 0).isPreconnected

theorem punctureCharts.compare [CompactSpace Y] (hi : IsEmbedding i) (hd : DenseRange i)
    (hj : IsEmbedding j) (hd' : DenseRange j) (pi : punctureCharts i) (pj : punctureCharts j) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (i x) = j x := by
  obtain ⟨f,hf,ef⟩ := punctureCharts.extension hi hd hj pi pj.1
  obtain ⟨g,hg,eg⟩ := punctureCharts.extension hj hd' hi pj pi.1
  have gf : g ∘ f = id := hd.equalizer (hg.comp hf) continuous_id
    (funext fun x => (congrArg g (ef x)).trans (eg x))
  have fg : f ∘ g = id := hd'.equalizer (hf.comp hg) continuous_id
    (funext fun x => (congrArg f (eg x)).trans (ef x))
  exact ⟨⟨⟨f,g,congrFun gf,congrFun fg⟩,hf,hg⟩,ef⟩

theorem filling_punctureCharts {J : Type} [Finite J]
    (p : J → OpenPartialHomeomorph X ℂ) (R : J → ℝ) (hr : ∀ j, 0 < R j)
    (ht : ∀ i, (p i).target = Metric.ball (0 : ℂ) (R i) \ {0})
    (hd : Pairwise fun i j => Disjoint (p i).source (p j).source) :
    letI := fillingTopology p R
    punctureCharts (ofOriginal : X → Filling (M := X) (J := J)) := by
  let := fillingTopology p R
  have hs : (range (ofOriginal : X → Filling (M := X) (J := J)))ᶜ ⊆
      range (puncture : J → Filling (M := X) (J := J)) := by
    rintro (x|j) h
    · exact (h ⟨x,rfl⟩).elim
    exact ⟨j,rfl⟩
  refine ⟨(finite_range _).subset hs,?_⟩
  intro y hy
  obtain ⟨j,rfl⟩ := hs hy
  refine ⟨filledChart p R hr ht (fun ne => hd ne) j,?_,
    filledChart_puncture p R hr ht (fun ne => hd ne) j⟩
  rw [filledChart_source,range_filledDiskMap_eq p R hr ht]
  exact Or.inl rfl

end SteklovLean.Realization.Finite.BridgeScale
