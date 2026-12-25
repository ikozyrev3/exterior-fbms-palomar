module

public import Mathlib.Algebra.Order.Chebyshev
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
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.CapFiniteHomology
public import SteklovLean.Realization.Finite.CapSphereRank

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

open CartesianCap

variable {X : Type} [TopologicalSpace X] {G : Type*} [AddCommGroup G]

def pathPrimitive (F : ∀ {x y : X}, Path x y → G) (f : X → G) (S : Set X) :=
  ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ S) → F p = f y - f x

theorem pathPrimitive.agree {F : ∀ {x y : X}, Path x y → G} {f g : X → G}
    {S U : Set X} (hf : pathPrimitive F f S) (hg : pathPrimitive F g U)
    (hs : IsClosed S) (hl : LocallyPathConnectedSpace S) (hu : IsOpen U) {x : X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ S → f y - f x = g y - g x := by
  by_cases h : x ∈ S
  · apply eventually_nhdsWithin_iff.mp
    rw [nhdsWithin_eq_map_subtype_coe h, eventually_map]
    let W : Set ↥S := Subtype.val ⁻¹' U
    let a : ↥S := ⟨x,h⟩
    have ha : a ∈ W := hx
    filter_upwards [((hu.preimage continuous_subtype_val).pathComponentIn a).mem_nhds
      (mem_pathComponentIn_self ha)] with y hy
    obtain ⟨p,hp⟩ := (show JoinedIn W a y from hy)
    let q : Path x y.val := p.map continuous_subtype_val
    exact (hf q (fun t => (p t).property)).symm.trans (hg q hp)
  filter_upwards [hs.isOpen_compl.mem_nhds h] with y hy
  exact fun e => (hy e).elim

variable [ChartedSpace (ℝ × ℝ) X]
    (F : ∀ {x y : X}, Path x y → G)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q)

include add hom in
theorem primitive_closed_cover [CompactSpace X] {J : Type} [Finite J] (S : J → Set X)
    (cl : ∀ i, IsClosed (S i)) (loc : ∀ i, LocallyPathConnectedSpace (S i))
    (cov : ∀ x, ∃ i, x ∈ S i) (f : X → G) (hf : ∀ i, pathPrimitive F f (S i)) :
    ∀ {x y : X} (p : Path x y), F p = f y - f x := by
  classical
  have near (x : X) : ∃ V, IsOpen V ∧ x ∈ V ∧ pathPrimitive F f V := by
    obtain ⟨U,ho,hx,cu⟩ := contractible_patch x
    obtain ⟨g,_,hg⟩ := patch_primitive F add hom U cu x hx
    have ev : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ S i → f y - f x = g y - g x :=
      eventually_all.mpr fun i => pathPrimitive.agree (F := F) (g := g) (hf i) hg (cl i) (loc i) ho hx
    obtain ⟨V,hv,op,mem⟩ := mem_nhds_iff.mp (ev.and (ho.mem_nhds hx))
    have eq (y) (hy : y ∈ V) : f y - f x = g y - g x := by
      obtain ⟨i,hi⟩ := cov y
      exact (hv hy).1 i hi
    refine ⟨V,op,mem,?_⟩
    intro a b p hp
    have ea := eq a (p.source ▸ hp 0)
    have eb := eq b (p.target ▸ hp 1)
    change F p = _
    rw [hg p (fun t => (hv (hp t)).2)]
    calc
      _ = (g b - g x) - (g a - g x) := by abel
      _ = _ := by rw [← ea,← eb]; abel
  choose W op mem hw using near
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover W op
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  let e := (Fintype.equivFin s).symm
  have hcov (x) : ∃ i, x ∈ W (e i) := by
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    exact ⟨i,by rw [hi]; exact hxy⟩
  intro x y p
  exact global_potential (fun i => W (e i)) (fun i => op _) hcov
    F add hom f (fun i => hw (e i)) p

open CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial unitInterval

theorem rank_zero_closed_cover (Y : TopCat.{0}) [ChartedSpace (ℝ × ℝ) Y] [CompactSpace Y]
    {J : Type} [Finite J] (U : J → Set Y) (cl : ∀ i, IsClosed (U i))
    (loc : ∀ i, LocallyPathConnectedSpace (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (glue : ∀ {H : Type} [AddCommGroup H] (A : ∀ {x y : Y}, Path x y → H),
      (∀ {x y z : Y} (p : Path x y) (q : Path y z), A (p.trans q) = A p + A q) →
      (∀ {x y : Y} (p q : Path x y), p.Homotopic q → A p = A q) →
      ∃ f, ∀ i, pathPrimitive A f (U i)) : firstRationalRank Y = 0 := by
  let K := chains Y
  let S := TopCat.toSSet.obj Y
  obtain ⟨P,hP,hzero⟩ := extend_cycles K
  let F : S _⦋1⦌ → (rationals ⟶ K.homology 1) := fun a => S.ιChainComplex a ≫ P
  have rel := edge_relation Y P hzero
  obtain ⟨f,h⟩ := glue (fun p => F (edge (X := Y) p.toContinuousMap))
    (edge_add F rel) (edge_hom F rel)
  have hf := @primitive_closed_cover Y _ _ _ _ (fun p => F (edge (X := Y) p.toContinuousMap))
    (edge_add F rel) (edge_hom F rel) _ J _ U cl loc cov f h
  obtain ⟨d,hd⟩ := endpoint_boundary Y f
  have eq : P = K.d 1 0 ≫ d := by
    apply SSet.chainComplex_hom_ext
    intro a
    rw [hd]
    let g := Y.toSSetObjEquiv _ a
    let p : Path (g (StdSimplex.homeomorphI.symm 0)) (g (StdSimplex.homeomorphI.symm 1)) :=
      { toFun := fun t => g (StdSimplex.homeomorphI.symm t)
        continuous_toFun := g.continuous.comp StdSimplex.homeomorphI.symm.continuous
        source' := rfl
        target' := rfl }
    have he : edge (X := Y) p.toContinuousMap = a := by
      apply (Y.toSSetObjEquiv _).injective
      ext z
      rw [edge,Equiv.apply_symm_apply]
      change g (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI z)) = g z
      rw [Homeomorph.symm_apply_apply]
    have h := hf p
    rw [he] at h
    exact h
  have zero : K.homologyπ 1 = 0 := by
    rw [← hP,eq,← Category.assoc,HomologicalComplex.iCycles_d,zero_comp]
  have sub : Subsingleton (K.homology 1) := by
    have all (x : K.homology 1) : x = 0 := by
      obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 1)).mp inferInstance x
      rw [zero]
      rfl
    exact ⟨fun a b => (all a).trans (all b).symm⟩
  change Module.rank ℚ (K.homology 1) = 0
  simp

end SteklovLean.Realization.Finite.BridgeScale
