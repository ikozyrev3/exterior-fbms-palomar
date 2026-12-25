module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.CapRealPeriods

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

/-! Pairing parallel paths with real periods to bound the rational Betti number below. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open CartesianCap CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial unitInterval
variable (X : TopCat.{0})
local notation "K" => chains X

def parallelClass {x y : X} (p q : Path x y) : firstModule X :=
  ((K).liftCycles _ _ (by simp) (parallel_boundary X p q) ≫ (K).homologyπ 1)
    (ULift.up (1 : ℚ))

theorem parallelClass_eval {x y : X} (p q : Path x y)
    {F : ∀ {a b : X}, Path a b → ℝ} {l : firstModule X →ₗ[ℚ] ℝ}
    (rep : Represents X F l) : l (parallelClass X p q) = F p - F q := by
  obtain ⟨P,hp,hl⟩ := rep
  have e := congrArg (fun g => (K).liftCycles _ _ (by simp) (parallel_boundary X p q) ≫ g)
    hl.symm
  rw [← Category.assoc,(K).liftCycles_i,Preadditive.sub_comp,hp,hp,
    pathValue_edge,pathValue_edge,← Category.assoc] at e
  have eq := congrArg ULift.down (ConcreteCategory.congr_hom e.symm (ULift.up (1:ℚ)))
  change l (parallelClass X p q) = (1:ℚ) • F p - (1:ℚ) • F q at eq
  simpa using eq

def detectsClass (u : firstModule X) (s : Set (firstModule X)) :=
  ∃ l : firstModule X →ₗ[ℚ] ℝ, l u ≠ 0 ∧ ∀ v ∈ s, l v = 0

variable {J : Type} [Fintype J]

theorem triangular_rank (u v : J → firstModule X)
    (a : ∀ j, detectsClass X (u j) (u '' {i | i ≠ j} ∪ range v))
    (b : ∀ j, detectsClass X (v j) (v '' {i | i ≠ j})) :
    ↑(2 * Fintype.card J) ≤ firstRationalRank X := by
  classical
  have clear (f : J → firstModule X) (g : J → ℚ) (j : J) (l : firstModule X →ₗ[ℚ] ℝ)
      (nz : l (f j) ≠ 0) (off : ∀ i, i ≠ j → l (f i) = 0)
      (h : l (∑ i, g i • f i) = 0) : g j = 0 := by
    rw [map_sum,Finset.sum_eq_single j] at h
    · rw [map_smul] at h
      exact (smul_eq_zero.mp h).resolve_right nz
    · intro i _ hi
      rw [map_smul,off i hi,smul_zero]
    simp
  have independent : LinearIndependent ℚ (Sum.elim u v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl,Sum.elim_inr] at hg
    have left (j) : g (.inl j) = 0 := by
      obtain ⟨l,nz,off⟩ := a j
      refine clear u (fun i => g (.inl i)) j l nz (fun i hi => off _ (.inl ⟨i,hi,rfl⟩)) ?_
      rw [eq_neg_of_add_eq_zero_left hg,map_neg,map_sum]
      simp [map_smul,show ∀ i, l (v i) = 0 from fun i => off _ (.inr ⟨i,rfl⟩)]
    simp only [left,zero_smul,Finset.sum_const_zero,zero_add] at hg
    rintro (j|j)
    · exact left j
    obtain ⟨l,nz,off⟩ := b j
    exact clear v (fun i => g (.inr i)) j l nz (fun i hi => off _ ⟨i,hi,rfl⟩) (by rw [hg,map_zero])
  have e := independent.cardinal_le_rank
  rw [Cardinal.mk_fintype,Fintype.card_sum,← two_mul] at e
  exact e

def realPathPeriod (F : ∀ {a b : X}, Path a b → ℝ) :=
  (∀ {a b c : X} (p : Path a b) (q : Path b c), F (p.trans q) = F p + F q) ∧
  ∀ {a b : X} (p q : Path a b), p.Homotopic q → F p = F q

theorem triangular_path_rank {a b c d : J → X}
    (p q : ∀ j, Path (a j) (b j)) (r s : ∀ j, Path (c j) (d j))
    (long : ∀ j, ∃ F : ∀ {x y : X}, Path x y → ℝ, realPathPeriod X F ∧
      F (p j) ≠ F (q j) ∧ (∀ i, i ≠ j → F (p i) = F (q i)) ∧ ∀ i, F (r i) = F (s i))
    (mer : ∀ j, ∃ F : ∀ {x y : X}, Path x y → ℝ, realPathPeriod X F ∧
      F (r j) ≠ F (s j) ∧ ∀ i, i ≠ j → F (r i) = F (s i)) :
    ↑(2 * Fintype.card J) ≤ firstRationalRank X := by
  refine triangular_rank X (fun j => parallelClass X (p j) (q j))
    (fun j => parallelClass X (r j) (s j)) ?_ ?_
  · intro j
    obtain ⟨F,⟨add,hom⟩,nz,off,h⟩ := long j
    obtain ⟨l,rep,_⟩ := real_descent X F add hom
    refine ⟨l,?_,?_⟩
    · rw [parallelClass_eval X _ _ rep]
      exact sub_ne_zero.mpr nz
    rintro _ (⟨i,hi,rfl⟩|⟨i,rfl⟩)
    · rw [parallelClass_eval X _ _ rep,off i hi,sub_self]
    rw [parallelClass_eval X _ _ rep,h,sub_self]
  intro j
  obtain ⟨F,⟨add,hom⟩,nz,off⟩ := mer j
  obtain ⟨l,rep,_⟩ := real_descent X F add hom
  refine ⟨l,?_,?_⟩
  · rw [parallelClass_eval X _ _ rep]
    exact sub_ne_zero.mpr nz
  rintro _ ⟨i,hi,rfl⟩
  rw [parallelClass_eval X _ _ rep,off i hi,sub_self]

end SteklovLean.Realization.Finite.BridgeScale
