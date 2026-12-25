module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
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
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.Realization.Finite.ArticleForcedCoreRectangle

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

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

variable {X : Type} [TopologicalSpace X]

theorem arc_retraction [NormalSpace X] {a : ↥coreAngles → X} (ha : IsClosedEmbedding a) :
    ∃ f : X → X, Continuous f ∧ (∀ x, f x ∈ range a) ∧ ∀ x ∈ range a, f x = x := by
  let t : C(↥coreAngles,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have hn : coreAngles.Nonempty := ⟨0,by constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨g,hg,eq⟩ := t.exists_extension_forall_mem_of_isClosedEmbedding
    (fun x => x.property) hn ha
  refine ⟨fun x => a ⟨g x,hg x⟩,ha.continuous.comp (g.continuous.subtype_mk _),
    fun _ => mem_range_self _,?_⟩
  rintro _ ⟨x,rfl⟩
  exact congrArg a (Subtype.ext (congrFun eq x))

theorem finite_arc_retraction [NormalSpace X] {J : Type} [Finite J]
    (U : J → Set X) (hop : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (ha : ∀ i, ∃ a : ↥coreAngles → X, IsClosedEmbedding a ∧ range a = frontier (U i)) :
    ∃ f : X → X, Continuous f ∧ (∀ x, f x ∉ ⋃ i, U i) ∧ ∀ x ∉ ⋃ i, U i, f x = x := by
  classical
  have step (s : Set J) (hs : s.Finite) :
      ∃ f : X → X, Continuous f ∧ (∀ x, f x ∉ ⋃ i ∈ s, U i) ∧ ∀ x ∉ ⋃ i ∈ s, U i, f x = x := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨id,continuous_id,by simp,fun _ _ => rfl⟩
    | @insert i s hi _ ih =>
      obtain ⟨f,hf,hout,hfix⟩ := ih
      obtain ⟨a,he,ea⟩ := ha i
      obtain ⟨g,hg,hmem,eg⟩ := arc_retraction he
      have hfront (x) (hx : x ∈ frontier (U i)) : x ∉ U i ∪ ⋃ j ∈ s, U j := by
        rw [frontier,(hop i).interior_eq] at hx
        rintro (h|h)
        · exact hx.2 h
        obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
        exact disjoint_left.mp ((hd (show i ≠ j by rintro rfl; contradiction)).closure_left
          (hop j)) hx.1 hxj
      rw [biUnion_insert]
      let k := (U i).piecewise g id
      have hk : Continuous k := Continuous.piecewise (fun x hx => eg x (ea.symm ▸ hx))
        hg continuous_id
      refine ⟨k ∘ f,hk.comp hf,?_,?_⟩
      · intro x
        change k (f x) ∉ _
        by_cases h : f x ∈ U i
        · rw [show k (f x) = g (f x) from piecewise_eq_of_mem _ _ _ h]
          exact hfront _ (ea ▸ hmem (f x))
        rw [show k (f x) = f x from piecewise_eq_of_notMem _ _ _ h]
        exact fun m => m.elim h (hout x)
      · intro x hx
        rw [Function.comp_apply,hfix x (fun h => hx (.inr h))]
        exact piecewise_eq_of_notMem _ _ _ (fun h => hx (.inl h))
  simpa using step univ finite_univ

theorem finite_arc_contractible [NormalSpace X] [ContractibleSpace X] {J : Type} [Finite J]
    (U : J → Set X) (hop : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (ha : ∀ i, ∃ a : ↥coreAngles → X, IsClosedEmbedding a ∧ range a = frontier (U i)) :
    ContractibleSpace ↥((⋃ i, U i)ᶜ) := by
  obtain ⟨f,hf,hm,he⟩ := finite_arc_retraction U hop hd ha
  let S := (⋃ i, U i)ᶜ
  let g : C(X,↥S) := ⟨fun x => ⟨f x,hm x⟩,hf.subtype_mk _⟩
  let j : C(↥S,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have eq : g.comp ((ContinuousMap.id X).comp j) = ContinuousMap.id ↥S :=
    ContinuousMap.ext fun x => Subtype.ext (he x x.property)
  rw [contractible_iff_id_nullhomotopic,← eq]
  exact ((id_nullhomotopic X).comp_left j).comp_right g

end SteklovLean.Realization.Finite.BridgeScale
