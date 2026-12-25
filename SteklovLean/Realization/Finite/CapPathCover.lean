module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology Metric
namespace SteklovLean.Realization.Finite.CartesianCap

theorem contractible_patch {X : Type*} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]
    (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContractibleSpace U := by
  let e := chartAt (ℝ × ℝ) x
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (chart_target_mem_nhds (H := ℝ × ℝ) x)
  let f := e.symm.restrOpen (ball (e x) r) isOpen_ball
  have src : f.source = ball (e x) r := inter_eq_self_of_subset_right sub
  have h : ContractibleSpace f.source := by rw [src]; exact Metric.contractibleSpace_ball hr
  refine ⟨f.target,f.open_target,?_,f.toHomeomorphSourceTarget.symm.contractibleSpace⟩
  have m : e x ∈ f.source := src.symm ▸ mem_ball_self hr
  have a := f.map_source m
  change e.symm (e x) ∈ f.target at a
  rwa [e.left_inv (mem_chart_source _ _)] at a

/-- Every overlap of two patches can be treated in one contractible region,
even if the overlap itself is disconnected. -/
theorem finite_path_cover {X : Type*} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]
    [SecondCountableTopology X] [CompactSpace X] [T2Space X] :
    ∃ n : ℕ, ∃ U : Fin n → Set X,
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧
      (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i j, (U i ∩ U j).Nonempty → ∃ W : Set X, IsOpen W ∧ ContractibleSpace W ∧
        U i ∪ U j ⊆ W := by
  classical
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (ℝ × ℝ) X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  choose V vo vx vc using (contractible_patch (X := X))
  obtain ⟨δ,hd,leb⟩ := lebesgue_number_lemma_of_metric isCompact_univ vo
    (fun x _ => mem_iUnion.mpr ⟨x,vx x⟩)
  let U := fun x : X => pathComponentIn (ball x (δ/4)) x
  have pos : 0 < δ/4 := by positivity
  have op (x) : IsOpen (U x) := isOpen_ball.pathComponentIn x
  have mem (x) : x ∈ U x := mem_pathComponentIn_self (mem_ball_self pos)
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => U (e i),fun i => ⟨op _,isPathConnected_pathComponentIn
    (mem_ball_self pos)⟩,?_,?_⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    exact ⟨i,by change x ∈ U (e i); rw [hi]; exact hxy⟩
  · rintro i j ⟨x,hi,hj⟩
    obtain ⟨z,hz⟩ := leb x (mem_univ x)
    have small (a : X) (ha : x ∈ U a) : U a ⊆ ball x δ := by
      intro y hy
      have h₁ : dist y a < δ/4 := mem_ball.mp (pathComponentIn_subset hy)
      have h₂ : dist x a < δ/4 := mem_ball.mp (pathComponentIn_subset ha)
      rw [mem_ball]
      linarith [dist_triangle_right y x a]
    exact ⟨V z,vo z,vc z,(union_subset (small _ hi) (small _ hj)).trans hz⟩

variable {X : Type*} [TopologicalSpace X]

theorem homotopic_in_patch {W : Set X} (hw : ContractibleSpace W) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ W) (hq : ∀ t, q t ∈ W) : p.Homotopic q := by
  have hx : x ∈ W := p.source ▸ hp 0
  have hy : y ∈ W := p.target ▸ hp 1
  let lift (a : Path x y) (ha : ∀ t, a t ∈ W) : Path (⟨x,hx⟩ : W) ⟨y,hy⟩ :=
    { toFun := fun t => ⟨a t,ha t⟩
      continuous_toFun := a.continuous.subtype_mk _
      source' := Subtype.ext a.source
      target' := Subtype.ext a.target }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(W,X))

open scoped unitInterval
variable {G : Type*} [AddCommGroup G]

/-- An additive homotopy invariant of paths is determined by its restrictions
to an open cover. The endpoint terms telescope across arbitrary subdivisions. -/
theorem global_potential {n : ℕ} (U : Fin n → Set X)
    (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (F : ∀ {x y : X}, Path x y → G)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q)
    (f : X → G) (local_eq : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
      F p = f y - f x) {x y : X} (p : Path x y) : F p = f y - f x := by
  obtain ⟨t,t0,mono,⟨N,hN⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (op i).preimage p.continuous)
    (fun a _ => mem_iUnion.mpr (cov (p a)))
  have main (k : ℕ) : F (p.subpath (t 0) (t k)) = f (p (t k)) - f (p (t 0)) := by
    induction k with
    | zero =>
      rw [Path.subpath_self]
      obtain ⟨i,hi⟩ := cov (p (t 0))
      exact local_eq i _ (fun _ => hi)
    | succ k ih =>
      obtain ⟨i,hi⟩ := sub k
      have h : ∀ a, p.subpath (t k) (t (k+1)) a ∈ U i := by
        intro a
        have m := mem_range_self (f := (p.subpath (t k) (t (k+1)) : I → X)) a
        rw [Path.range_subpath_of_le _ _ _ (mono (Nat.le_succ k))] at m
        obtain ⟨b,hb,eq⟩ := m
        rw [← eq]
        exact hi hb
      rw [← hom _ _ (Path.Homotopic.subpath_trans_subpath p (t 0) (t k) (t (k+1))),
        add,ih,local_eq i _ h]
      abel
  have hh := main N
  rw [t0,hN N le_rfl,Path.subpath_zero_one] at hh
  have cast_eq {a b : X} (ha : a = x) (hb : b = y) : F (p.cast ha hb) = F p := by
    subst a b
    rfl
  rwa [cast_eq,p.source,p.target] at hh

/-- Local primitives differ by a single constant per pair of patches.
The larger contractible set makes this valid across distinct components
of the intersection. -/
theorem overlap_potentials {n : ℕ} (U : Fin n → Set X)
    (pc : ∀ i, IsPathConnected (U i))
    (joint : ∀ i j, (U i ∩ U j).Nonempty → ∃ W : Set X, IsOpen W ∧ ContractibleSpace W ∧
      U i ∪ U j ⊆ W)
    (F : ∀ {x y : X}, Path x y → G)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q) :
    ∃ f : Fin n → X → G, ∃ c : Fin n × Fin n → G,
      (∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) → F p = f i y - f i x) ∧
      ∀ i j x, x ∈ U i ∩ U j → f i x - f j x = c (i,j) := by
  classical
  choose a ha path using fun i => pc i
  let f := fun i x => if h : x ∈ U i then F (path i h).somePath else 0
  have loc (i : Fin n) {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ U i) :
      F p = f i y - f i x := by
    have hx : x ∈ U i := p.source ▸ hp 0
    have hy : y ∈ U i := p.target ▸ hp 1
    obtain ⟨W,_,hw,sub⟩ := joint i i ⟨x,hx,hx⟩
    have h := hom ((path i hx).somePath.trans p) (path i hy).somePath
      (homotopic_in_patch hw _ _ (by
        intro t
        apply sub
        have m := mem_range_self (f := (((path i hx).somePath.trans p) : I → X)) t
        rw [Path.trans_range] at m
        rcases m with (⟨s,eq⟩|⟨s,eq⟩) <;> rw [← eq]
        · exact Or.inl ((path i hx).somePath_mem s)
        · exact Or.inr (hp s)) (fun t => sub (Or.inl ((path i hy).somePath_mem t))))
    rw [add,add_comm] at h
    simp only [f,dite_eq_left hx,dite_eq_left hy]
    exact eq_sub_iff_add_eq.mpr h
  let c := fun ij : Fin n × Fin n =>
    if h : (U ij.1 ∩ U ij.2).Nonempty then f ij.1 h.choose - f ij.2 h.choose else 0
  refine ⟨f,c,loc,?_⟩
  intro i j x hx
  have ne : (U i ∩ U j).Nonempty := ⟨x,hx⟩
  obtain ⟨W,_,hw,sub⟩ := joint i j ne
  have hi := (pc i).joinedIn _ ne.choose_spec.1 _ hx.1
  have hj := (pc j).joinedIn _ ne.choose_spec.2 _ hx.2
  have eq := hom hi.somePath hj.somePath (homotopic_in_patch hw _ _
    (fun t => sub (Or.inl (hi.somePath_mem t))) (fun t => sub (Or.inr (hj.somePath_mem t))))
  rw [loc i _ hi.somePath_mem,loc j _ hj.somePath_mem] at eq
  simp only [c,dite_eq_left ne]
  rw [sub_eq_iff_eq_add,← sub_add_cancel (f i x) (f i ne.choose),eq]
  abel

/-- All periods of an additive path invariant on a compact surface lie in
one finitely generated subgroup of the coefficient group. -/
theorem finite_periods [ChartedSpace (ℝ × ℝ) X] [SecondCountableTopology X]
    [CompactSpace X] [T2Space X]
    (F : ∀ {x y : X}, Path x y → G)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q) :
    ∃ s : Set G, s.Finite ∧ ∀ x : X, ∀ p : Path x x, F p ∈ AddSubgroup.closure s := by
  classical
  obtain ⟨n,U,h,cov,joint⟩ := finite_path_cover (X := X)
  obtain ⟨f,c,loc,diff⟩ := overlap_potentials U (fun i => (h i).2) joint F add hom
  let S := AddSubgroup.closure (range c)
  let π := QuotientAddGroup.mk' S
  choose i hi using fun x => cov x
  let g := fun x => π (f (i x) x)
  have same (j) (x) (hx : x ∈ U j) : π (f j x) = g x := by
    apply sub_eq_zero.mp
    rw [show g x = π (f (i x) x) from rfl,← map_sub,diff j (i x) x ⟨hx,hi x⟩]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (mem_range_self _))
  have global {x y : X} (p : Path x y) := global_potential U (fun j => (h j).1) cov (fun p => π (F p))
    (fun p q => by rw [add,map_add]) (fun p q hp => congrArg π (hom p q hp)) g
    (by
      intro j x y p hp
      rw [loc j p hp,map_sub,same j y (p.target ▸ hp 1),same j x (p.source ▸ hp 0)]) p
  refine ⟨range c,finite_range c,?_⟩
  intro x p
  exact (QuotientAddGroup.eq_zero_iff _).mp ((global p).trans (sub_self _))

end SteklovLean.Realization.Finite.CartesianCap


