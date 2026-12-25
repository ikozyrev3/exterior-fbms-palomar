module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.HigherCodimensionStandardExteriorFBMS
public import SteklovLean.SmoothFieldFamilyUniqueness

@[expose] public section

/-! A finite family of genuine auxiliary spray charts covers the compact
physical boundary, with a common positive time interval. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionChartConormal (conormal)
open HigherCodimensionStandardExteriorFBMS (standardBasis)
open SmoothFieldFamilyUniqueness

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Two smooth local solution families of the same locally Lipschitz field,
with the identity initial condition, agree for one positive time radius
uniformly over any compact set contained in both phase neighborhoods. The
proof first uses ODE uniqueness near each initial phase, then a finite cover
of the compact set. -/
theorem smoothLocalFlows_agree_uniform_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (K U₁ U₂ : Set E)
    (δ₁ δ₂ : ℝ) (α β : E × ℝ → E)
    (hK : IsCompact K) (hK₁ : K ⊆ U₁) (hK₂ : K ⊆ U₂)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hα : ContDiffOn ℝ ∞ α (U₁ ×ˢ ball (0 : ℝ) δ₁))
    (hβ : ContDiffOn ℝ ∞ β (U₂ ×ˢ ball (0 : ℝ) δ₂))
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hα₀ : ∀ q ∈ U₁, α (q, 0) = q)
    (hβ₀ : ∀ q ∈ U₂, β (q, 0) = q)
    (hαflow : ∀ q ∈ U₁, ∀ t ∈ ball (0 : ℝ) δ₁,
      HasDerivAt (fun s => α (q, s)) (f (α (q, t))) t)
    (hβflow : ∀ q ∈ U₂, ∀ t ∈ ball (0 : ℝ) δ₂,
      HasDerivAt (fun s => β (q, s)) (f (β (q, t))) t)
    (hf : ∀ q ∈ K, ContDiffAt ℝ 1 f q) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ q ∈ K, ∀ t ∈ ball (0 : ℝ) ε, α (q, t) = β (q, t) := by
  classical
  have hlocal : ∀ q : K, ∃ r : ℝ, 0 < r ∧
      ∀ q' ∈ ball (q : E) r, ∀ t ∈ ball (0 : ℝ) r,
        α (q', t) = β (q', t) := by
    intro q
    have hq₁ : (q : E) ∈ U₁ := hK₁ q.2
    have hq₂ : (q : E) ∈ U₂ := hK₂ q.2
    have hαc : ContinuousAt α (q, (0 : ℝ)) :=
      hα.continuousOn.continuousAt
        ((hU₁.prod isOpen_ball).mem_nhds ⟨hq₁, mem_ball_self hδ₁⟩)
    have hβc : ContinuousAt β (q, (0 : ℝ)) :=
      hβ.continuousOn.continuousAt
        ((hU₂.prod isOpen_ball).mem_nhds ⟨hq₂, mem_ball_self hδ₂⟩)
    have hinitial : ∀ᶠ q' in 𝓝 (q : E), α (q', 0) = β (q', 0) := by
      filter_upwards [hU₁.mem_nhds hq₁, hU₂.mem_nhds hq₂] with q' hq'₁ hq'₂
      rw [hα₀ q' hq'₁, hβ₀ q' hq'₂]
    have hαderiv : ∀ᶠ z in 𝓝 ((q : E), (0 : ℝ)),
        HasDerivAt (fun t => α (z.1, t)) (f (α z)) z.2 := by
      filter_upwards [((hU₁.prod isOpen_ball).mem_nhds
        ⟨hq₁, mem_ball_self hδ₁⟩)] with z hz
      exact hαflow z.1 hz.1 z.2 hz.2
    have hβderiv : ∀ᶠ z in 𝓝 ((q : E), (0 : ℝ)),
        HasDerivAt (fun t => β (z.1, t)) (f (β z)) z.2 := by
      filter_upwards [((hU₂.prod isOpen_ball).mem_nhds
        ⟨hq₂, mem_ball_self hδ₂⟩)] with z hz
      exact hβflow z.1 hz.1 z.2 hz.2
    have heq := SmoothFieldFamilyUniqueness.eventuallyEq_families
      (hf q.1 q.2) hαc hβc (hα₀ q hq₁) (hβ₀ q hq₂)
      hinitial hαderiv hβderiv
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp heq
    refine ⟨r / 2, half_pos hr, ?_⟩
    intro q' hq' t ht
    apply hball
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (by linarith) hq',
      ball_subset_ball (by linarith) ht⟩
  choose r hr hEq using hlocal
  let U : K → Set E := fun q => ball (q : E) (r q / 2)
  have hUopen : ∀ q : K, IsOpen (U q) := fun _ => isOpen_ball
  have hcover : K ⊆ ⋃ q : K, U q := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (half_pos (hr ⟨q, hq⟩))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUopen hcover
  let values : Finset ℝ := s.image r
  let ε : ℝ := if hsne : s.Nonempty then values.min' (hsne.image r) else 1
  have hε : 0 < ε := by
    by_cases hsne : s.Nonempty
    · have hεeq : ε = values.min' (hsne.image r) := by simp [ε, hsne]
      rw [hεeq]
      have hmin := Finset.min'_mem values (hsne.image r)
      obtain ⟨q, hq, hvalue⟩ := Finset.mem_image.mp hmin
      rw [← hvalue]
      exact hr q
    · have hεeq : ε = 1 := by simp [ε, hsne]
      rw [hεeq]
      norm_num
  have hεle (q : K) (hq : q ∈ s) : ε ≤ r q := by
    by_cases hsne : s.Nonempty
    · have hεeq : ε = values.min' (hsne.image r) := by simp [ε, hsne]
      rw [hεeq]
      exact Finset.min'_le values (r q)
        (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    · exact (hsne ⟨q, hq⟩).elim
  refine ⟨ε, hε, ?_⟩
  intro q hq t ht
  obtain ⟨q₀, hq₀, hqq₀⟩ := Set.mem_iUnion₂.mp (hs hq)
  have hqball : (q : E) ∈ ball (q₀ : E) (r q₀) :=
    ball_subset_ball (by linarith [hr q₀] : r q₀ / 2 ≤ r q₀) hqq₀
  have htball : t ∈ ball (0 : ℝ) (r q₀) :=
    ball_subset_ball (hεle q₀ hq₀) ht
  exact hEq q₀ q hqball t htball


/-- A finite family of positive real radii has a positive common lower bound.
The empty family is assigned radius one. -/
theorem finiteSet_positive_common_lowerBound
    {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ r i := by
  classical
  let values : Finset ℝ := s.image r
  by_cases hs : s.Nonempty
  · refine ⟨values.min' (hs.image r), ?_, ?_⟩
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (Finset.min'_mem values (hs.image r))
      rw [← heq]
      exact hr i hi
    · intro i hi
      exact Finset.min'_le values (r i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · refine ⟨1, by norm_num, ?_⟩
    intro i hi
    exact (hs ⟨i, hi⟩).elim


end SteklovLean.Realization.Finite
