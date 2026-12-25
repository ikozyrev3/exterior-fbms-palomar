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
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.Realization.Finite.ExteriorTarget

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale

@[expose] public section

/-!
# Neighbourhoods in the surface at an interior point of a sheet

If a sheet is embedded over a retained set of the cylinder, then at an interior point of this set the
lifted map from the half-plane `t ≥ t₀` carries neighbourhoods to neighbourhoods in the surface.
-/

noncomputable section
open Set Filter Metric Topology
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The half-plane of the lifted coordinates. -/
def upperHalf (T : ℝ) : Set Plane := {y | T ≤ y.1}

theorem upperHalf_closed (T : ℝ) : IsClosed (upperHalf T) :=
  isClosed_le continuous_const continuous_fst

theorem upperHalf_convex (T : ℝ) : Convex ℝ (upperHalf T) := by
  intro x hx y hy a b ha hb hab
  change T ≤ a*x.1+b*y.1
  have h₁ : a*T ≤ a*x.1 := mul_le_mul_of_nonneg_left hx ha
  have h₂ : b*T ≤ b*y.1 := mul_le_mul_of_nonneg_left hy hb
  have h₃ : a*T+b*T = T := by rw [← add_mul,hab,one_mul]
  linarith

theorem upperHalf_fat (T : ℝ) : (interior (upperHalf T)).Nonempty := by
  refine ⟨(T+1,0),mem_interior.mpr ⟨{y | T < y.1},fun y h => (show T < y.1 from h).le,
    isOpen_lt continuous_const continuous_fst,?_⟩⟩
  change T < T+1
  linarith

/-- The projection to the half cylinder. -/
def cylinderPoint (T : ℝ) (y : Plane) : HalfCylinder T :=
  (⟨max T y.1,mem_Ici.mpr (le_max_left _ _)⟩,(y.2 : AddCircle (2*Real.pi)))

theorem cylinderPoint_eq {T : ℝ} {y : Plane} (h : T ≤ y.1) :
    cylinderPoint T y = (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi))) :=
  by
  unfold cylinderPoint
  congr 1
  exact Subtype.ext (max_eq_right h)

theorem cylinderPoint_nhds {T : ℝ} {y : Plane} (h : y ∈ upperHalf T) :
    map (cylinderPoint T) (𝓝[upperHalf T] y) = 𝓝 (cylinderPoint T y) := by
  have e₁ : upperHalf T = Ici T ×ˢ (univ : Set ℝ) := by ext z; simp [upperHalf]
  have m₁ : map (fun t : ℝ => (⟨max T t,mem_Ici.mpr (le_max_left _ _)⟩ : Ici T)) (𝓝[Ici T] y.1) =
      𝓝 (⟨max T y.1,mem_Ici.mpr (le_max_left _ _)⟩ : Ici T) := by
    have hy : (⟨max T y.1,mem_Ici.mpr (le_max_left _ _)⟩ : Ici T) = ⟨y.1,h⟩ := Subtype.ext (max_eq_right h)
    rw [hy,← map_nhds_subtype_val (⟨y.1,h⟩ : Ici T),map_map]
    have : ((fun t : ℝ => (⟨max T t,mem_Ici.mpr (le_max_left _ _)⟩ : Ici T)) ∘ Subtype.val) = id :=
      funext fun t => Subtype.ext (max_eq_right t.2)
    rw [this,map_id]
  have m₂ : map (fun θ : ℝ => (θ : AddCircle (2*Real.pi))) (𝓝 y.2) = 𝓝 (y.2 : AddCircle (2*Real.pi)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk).isOpenMap.map_nhds_eq
      (AddCircle.continuous_mk' _).continuousAt
  have e₂ : 𝓝[upperHalf T] y = 𝓝[Ici T] y.1 ×ˢ 𝓝 y.2 := by
    rw [e₁,← nhdsWithin_univ y.2]
    exact nhdsWithin_prod_eq y.1 y.2 _ _
  have e₃ : cylinderPoint T = Prod.map (fun t : ℝ => (⟨max T t,mem_Ici.mpr (le_max_left _ _)⟩ : Ici T))
      (fun θ : ℝ => (θ : AddCircle (2*Real.pi))) := rfl
  rw [e₂,e₃]
  refine (prod_map_map_eq' _ _ _ _).symm.trans ?_
  rw [m₁,m₂]
  exact nhds_prod_eq.symm

/-- **Neighbourhoods at an interior point of an embedded sheet.** -/
theorem sheet_nhds {T : ℝ} {G : HalfCylinder T → ExteriorAmbient} {cut : Set (HalfCylinder T)}
    {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {y : Plane}
    (emb : IsEmbedding (cut.domRestrict G)) (hy : y ∈ upperHalf T) (hq : cut ∈ 𝓝 (cylinderPoint T y))
    (sub : G '' cut ⊆ M) (nh : G '' cut ∈ 𝓝[M] (G (cylinderPoint T y)))
    (e : ∀ᶠ z in 𝓝[upperHalf T] y, Φ z = G (cylinderPoint T z)) :
    map Φ (𝓝[upperHalf T] y) = 𝓝[M] (Φ y) := by
  have e₀ : Φ y = G (cylinderPoint T y) := e.self_of_nhdsWithin hy
  have h₁ : 𝓝[M] (G (cylinderPoint T y)) = 𝓝[G '' cut] (G (cylinderPoint T y)) :=
    le_antisymm (nhdsWithin_le_iff.mpr nh) (nhdsWithin_mono _ sub)
  have h₂ := emb.isInducing.map_nhds_eq ⟨cylinderPoint T y,mem_of_mem_nhds hq⟩
  have h₃ : map G (𝓝 (cylinderPoint T y)) = 𝓝[G '' cut] (G (cylinderPoint T y)) := by
    rw [Set.range_domRestrict] at h₂
    refine Eq.trans ?_ h₂
    rw [show cut.domRestrict G = G ∘ Subtype.val from rfl,← map_map,map_nhds_subtype_val,
      nhdsWithin_eq_nhds.mpr hq]
  rw [e₀,h₁,← h₃,← cylinderPoint_nhds hy,map_map]
  exact map_congr e

/-- A closed piece of a finite union of closed sets is a neighbourhood at the points outside the
others. -/
theorem piece_nhds {ι : Type} [Finite ι] {A : ι → Set ExteriorAmbient} (hA : ∀ i, IsClosed (A i))
    {M : Set ExteriorAmbient} (hM : M ⊆ ⋃ i, A i) {k : ι} {X : ExteriorAmbient}
    (h : ∀ i, i ≠ k → X ∉ A i) : A k ∈ 𝓝[M] X := by
  have : ∀ᶠ Y in 𝓝 X, ∀ i, i ≠ k → Y ∉ A i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = k
    · exact Eventually.of_forall fun _ h' => absurd hi h'
    · exact Filter.mem_of_superset ((hA i).isOpen_compl.mem_nhds (h i hi)) fun _ hY _ => hY
  filter_upwards [this.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Y h₁ h₂
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hM h₂)
  by_contra hk
  exact h₁ i (fun e => hk (e ▸ hi)) hi

end SteklovLean.Realization.Finite.StackOuter
