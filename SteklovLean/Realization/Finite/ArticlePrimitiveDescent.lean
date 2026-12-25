module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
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
public import Mathlib.Analysis.Normed.Module.Normalize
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
public import Mathlib.Geometry.Manifold.Instances.Sphere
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
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.FraserSargentProperEmbedding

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

/-! Local differences with values in any abelian group on a simply connected sheet. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open Function

structure DifferenceAtlas (X G : Type) [TopologicalSpace X] [AddCommGroup G] where
  U : X → Set X
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  f : X → X → G
  agree : ∀ i j x, x ∈ U i → x ∈ U j →
    ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x

namespace DifferenceAtlas
variable {X G : Type} [TopologicalSpace X] [AddCommGroup G] (A : DifferenceAtlas X G)

structure Space (A : DifferenceAtlas X G) where
  base : X
  value : G

-- Keep the topology indexed by the primitive atlas.
def sectionAt (i : X) (c : G) (x : X) : Space A := ⟨x,A.f i x + c⟩

instance : TopologicalSpace (Space A) where
  IsOpen W := ∀ i c, IsOpen (A.U i ∩ A.sectionAt i c ⁻¹' W)
  isOpen_univ := by intro i c; simpa using A.op i
  isOpen_inter := by
    intro W V hw hv i c
    rw [preimage_inter,← inter_self (A.U i),inter_inter_inter_comm]
    exact (hw i c).inter (hv i c)
  isOpen_sUnion := by
    intro S h i c
    rw [preimage_sUnion,inter_iUnion]
    exact isOpen_iUnion fun W => by
      rw [inter_iUnion]
      exact isOpen_iUnion fun hw => h W hw i c


def sheet (i : X) (c : G) : Set (Space A) :=
  {p | p.base ∈ A.U i ∧ p.value = A.f i p.base + c}

theorem open_sheet (i : X) (c : G) : IsOpen (A.sheet i c) := by
  intro j d
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hix,he⟩
  change A.f j x + d = A.f i x + c at he
  filter_upwards [(A.op j).mem_nhds hx,(A.op i).mem_nhds hix,A.agree j i x hx hix]
    with y hy hiy eq
  refine ⟨hy,hiy,?_⟩
  change A.f j y + d = A.f i y + c
  calc
    _ = A.f i y + ((A.f j y - A.f i y) + d) := by abel
    _ = _ := by rw [eq,sub_add_eq_add_sub,he,add_sub_cancel_left]

theorem covering : IsCoveringMap (Space.base (A := A)) := by
  let : Nonempty (X → Space A) := ⟨fun x => ⟨x,0⟩⟩
  let : TopologicalSpace (ULift.{0} G) := ⊥
  let : DiscreteTopology (ULift.{0} G) := ⟨rfl⟩
  intro i
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage  («I» := ULift.{0} G)
  have ho (c : ULift.{0} G) {W : Set X} (hw : W ⊆ A.U i) :
      IsOpen W ↔ IsOpen (Space.base ⁻¹' W ∩ A.sheet i c.down) := by
    constructor
    · intro h
      have hp : IsOpen (Space.base (A := A) ⁻¹' W) := fun j _ => (A.op j).inter h
      exact hp.inter (A.open_sheet i _)
    · intro h
      have eq : W = A.U i ∩ A.sectionAt i c.down ⁻¹' (Space.base ⁻¹' W ∩ A.sheet i c.down) :=
        Set.ext fun x => ⟨fun hx => ⟨hw hx,hx,hw hx,rfl⟩,fun hx => hx.2.1⟩
      exact eq.symm ▸ h i c.down
  have inj (c : ULift.{0} G) : InjOn Space.base (A.sheet i c.down) := by
    rintro ⟨x,a⟩ ⟨_,ha⟩ ⟨y,b⟩ ⟨_,hb⟩ e
    change x = y at e
    subst y
    exact congrArg (Space.mk x) (ha.trans hb.symm)
  have sur (c : ULift.{0} G) : SurjOn Space.base (A.sheet i c.down) (A.U i) :=
    fun x hx => ⟨A.sectionAt i c.down x,⟨hx,rfl⟩,rfl⟩
  have pair : Pairwise (Disjoint on (fun c : ULift.{0} G => A.sheet i c.down)) := by
    intro c d h
    exact disjoint_left.mpr fun _ a b => h (ULift.ext (add_left_cancel (a.2.symm.trans b.2)))
  have cov : Space.base ⁻¹' A.U i ⊆ ⋃ c : ULift.{0} G, A.sheet i c.down := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p.value - A.f i p.base⟩,hp,(add_sub_cancel ..).symm⟩
  exact IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete
    (fun c : ULift.{0} G => A.sheet i c.down) _ (A.op i) ho inj sur pair cov) (A.mem i)

theorem globalize [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    ∃ g : X → G, ∀ i x, x ∈ A.U i → ∀ᶠ y in 𝓝 x, g y - g x = A.f i y - A.f i x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,⟨_,hs⟩,_⟩ := A.covering.existsUnique_continuousMap_lifts (ContinuousMap.id X)
    x₀ ⟨x₀,0⟩ rfl
  have base (x) : (s x).base = x := congrFun hs x
  refine ⟨fun y => (s y).value,?_⟩
  intro i x hx
  let c := (s x).value - A.f i x
  have mem : s x ∈ A.sheet i c := by
    unfold sheet
    simp [base,c,hx]
  filter_upwards [s.continuous.continuousAt ((A.open_sheet i c).mem_nhds mem)] with y hy
  have e : (s y).value = A.f i (s y).base + c := hy.2
  rw [e,base]
  unfold c
  abel

end DifferenceAtlas

variable {Y G : Type} [TopologicalSpace Y] [AddCommGroup G] {S : Set Y}

def localDifference (S : Set Y) (f g : Y → G) (x : Y) :=
  ∀ᶠ y in 𝓝 x, y ∈ S → f y - f x = g y - g x

theorem finite_difference_descent [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {J : Type} [Finite J] (P : J → Set Y)
    (cov : ∀ x, ∃ j, x ∈ P j)
    (U : Y → Set Y) (op : ∀ x, IsOpen (U x)) (mem : ∀ x, x ∈ U x)
    (f : Y → Y → G)
    (agree : ∀ i j x, x ∈ U i → x ∈ U j → ∀ k, localDifference (P k) (f i) (f j) x) :
    ∃ g : Y → G, ∀ i x, x ∈ U i → ∀ᶠ y in 𝓝 x, g y - g x = f i y - f i x := by
  have a (i j x) (hi : x ∈ U i) (hj : x ∈ U j) :
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x := by
    have ev : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ P k → f i y - f i x = f j y - f j x :=
      eventually_all.mpr (agree i j x hi hj)
    filter_upwards [ev] with y hy
    obtain ⟨k,hk⟩ := cov y
    calc
      _ = (f i y - f i x) + f i x - f j y := by abel
      _ = _ := by rw [hy k hk]; abel
  exact DifferenceAtlas.globalize ⟨U,op,mem,f,a⟩

end SteklovLean.Realization.Finite.BridgeScale
