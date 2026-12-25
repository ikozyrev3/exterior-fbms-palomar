module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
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

@[expose] public section

/-! Descending an open patch through an attaching relation. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

theorem seam_descent {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (R : Y → Y → Prop) {f : X → Y} {q : X → Z}
    (hf : IsOpenEmbedding f) (hq : IsQuotientMap q)
    (hs : ∀ x y, R x y →
      (x ∉ range f ∧ y ∉ range f) ∨ ∃ a b, f a = x ∧ f b = y ∧ q a = q b)
    (he : ∀ a b, q a = q b → Quot.mk R (f a) = Quot.mk R (f b)) :
    ∃ g : Z → Quot R, IsOpenEmbedding g ∧ ∀ a, g (q a) = Quot.mk R (f a) := by
  classical
  let g := fun z => Quot.mk R (f (hq.surjective.hasRightInverse.choose z))
  have eg (a) : g (q a) = Quot.mk R (f a) :=
    he _ _ (hq.surjective.hasRightInverse.choose_spec _)
  let k : Y → Option Z := Function.extend f (fun a => some (q a)) (fun _ => none)
  have ek (a) : k (f a) = some (q a) := hf.injective.extend_apply _ _ _
  have glue : ∀ x y, R x y → k x = k y := by
    intro x y h
    rcases hs x y h with ⟨hx,hy⟩ | ⟨a,b,rfl,rfl,e⟩
    · simp [k,show ¬ ∃ a, f a = x from hx,show ¬ ∃ b, f b = y from hy]
    rw [ek,ek,e]
  have inv (z) : Quot.lift k glue (g z) = some z := by
    obtain ⟨a,rfl⟩ := hq.surjective z
    rw [eg]
    exact ek a
  refine ⟨g,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨?_,?_,?_⟩,eg⟩
  · rw [hq.continuous_iff,show g ∘ q = Quot.mk R ∘ f from funext eg]
    exact continuous_quot_mk.comp hf.continuous
  · intro x y h
    exact Option.some.inj ((inv x).symm.trans ((congrArg (Quot.lift k glue) h).trans (inv y)))
  intro S hS
  apply (isQuotientMap_quot_mk (r := R)).isOpen_preimage.mp
  have eq : Quot.mk R ⁻¹' (g '' S) = f '' (q ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨z,hz,e⟩
      have h : k y = some z := (congrArg (Quot.lift k glue) e.symm).trans (inv z)
      by_cases hy : y ∈ range f
      · obtain ⟨a,rfl⟩ := hy
        rw [ek] at h
        exact ⟨a,show q a ∈ S from (Option.some.inj h).symm ▸ hz,rfl⟩
      simp [k,show ¬ ∃ a, f a = y from hy] at h
    rintro ⟨a,ha,rfl⟩
    exact ⟨q a,ha,eg a⟩
  rw [eq]
  exact hf.isOpenMap _ (hS.preimage hq.continuous)

abbrev seamHalf := ↥(Ico (0:ℝ) 1)
abbrev seamInterval := ↥(Ioo (-1:ℝ) 1)

def seamPositive (x : seamHalf) : seamInterval :=
  ⟨x.val,by linarith [x.property.1],x.property.2⟩

def seamNegative (x : seamHalf) : seamInterval :=
  ⟨-x.val,by linarith [x.property.2],by linarith [x.property.1]⟩

theorem seam_halves (A : Type) [TopologicalSpace A] :
    IsQuotientMap (Sum.elim (Prod.map seamNegative (@id A)) (Prod.map seamPositive id)) := by
  have hp : IsClosedEmbedding seamPositive := by
    have e : range seamPositive = {x : seamInterval | 0 ≤ x.val} := by
      ext x
      exact ⟨by rintro ⟨t,rfl⟩; exact t.property.1,
        fun h => ⟨⟨x.val,h,x.property.2⟩,rfl⟩⟩
    refine ⟨?_,by rw [e]; exact isClosed_le continuous_const continuous_subtype_val⟩
    exact IsEmbedding.of_comp (by unfold seamPositive; fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  have hn : IsClosedEmbedding seamNegative := by
    have e : range seamNegative = {x : seamInterval | x.val ≤ 0} := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact neg_nonpos.mpr t.property.1
      intro h
      exact ⟨⟨-x.val,neg_nonneg.mpr h,by linarith [x.property.1]⟩,Subtype.ext (neg_neg _)⟩
    refine ⟨?_,by rw [e]; exact isClosed_le continuous_subtype_val continuous_const⟩
    exact IsEmbedding.of_comp (by unfold seamNegative; fun_prop) continuous_subtype_val
      ((Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal)
  have p := hp.prodMap (IsClosedEmbedding.id (X := A))
  have n := hn.prodMap (IsClosedEmbedding.id (X := A))
  apply (n.isClosedMap.sumElim p.isClosedMap).isQuotientMap (n.continuous.sumElim p.continuous)
  rintro ⟨x,a⟩
  rcases le_total 0 x.val with h|h
  · exact ⟨.inr (⟨x.val,h,x.property.2⟩,a),rfl⟩
  exact ⟨.inl (⟨-x.val,neg_nonneg.mpr h,by linarith [x.property.1]⟩,a),
    Prod.ext (Subtype.ext (neg_neg _)) rfl⟩

abbrev seamOrigin : seamHalf := ⟨0,by simp⟩

theorem seam_strip {A D B : Type} [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace B] (R : D ⊕ B → D ⊕ B → Prop)
    {f : seamHalf × A → D} {g : seamHalf × A → B}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (h : ∀ a, R (.inl (f (seamOrigin,a))) (.inr (g (seamOrigin,a))))
    (hs : ∀ x y, R x y →
      (x ∉ range (Sum.map f g) ∧ y ∉ range (Sum.map f g)) ∨
      ∃ a, x = .inl (f (seamOrigin,a)) ∧ y = .inr (g (seamOrigin,a))) :
    ∃ e : seamInterval × A → Quot R, IsOpenEmbedding e ∧
      (∀ t a, e (seamNegative t,a) = Quot.mk R (.inl (f (t,a)))) ∧
      (∀ t a, e (seamPositive t,a) = Quot.mk R (.inr (g (t,a)))) := by
  have H : IsOpenEmbedding (Sum.map f g) :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨hf.continuous.sumMap hg.continuous,Sum.map_injective.mpr ⟨hf.injective,hg.injective⟩,
       hf.isOpenMap.sumMap hg.isOpenMap⟩
  have cross (s t : seamHalf) (a b : A) (e : (seamNegative s,a) = (seamPositive t,b)) :
      Quot.mk R (.inl (f (s,a))) = Quot.mk R (.inr (g (t,b))) := by
    have es : -s.val = t.val := congrArg (fun p => p.1.val) e
    have ha : a = b := congrArg Prod.snd e
    rw [ha,show s = seamOrigin from Subtype.ext (show s.val = 0 by linarith [s.property.1,t.property.1]),
      show t = seamOrigin from Subtype.ext (show t.val = 0 by linarith [s.property.1,t.property.1])]
    exact Quot.sound (h b)
  obtain ⟨e,he,eq⟩ := seam_descent R H (seam_halves A) (by
    intro x y hxy
    rcases hs x y hxy with hn|⟨a,rfl,rfl⟩
    · exact .inl hn
    exact .inr ⟨.inl (seamOrigin,a),.inr (seamOrigin,a),rfl,rfl,
      Prod.ext (Subtype.ext (neg_zero : -(0:ℝ) = 0)) rfl⟩) (by
    rintro (⟨s,a⟩|⟨s,a⟩) (⟨t,b⟩|⟨t,b⟩) he
    · have es : -s.val = -t.val := congrArg (fun p => p.1.val) he
      rw [show s = t from Subtype.ext (neg_injective es),show a = b from congrArg Prod.snd he]
    · exact cross s t a b he
    · exact (cross t s b a he.symm).symm
    have es : s.val = t.val := congrArg (fun p => p.1.val) he
    rw [show s = t from Subtype.ext es,show a = b from congrArg Prod.snd he])
  exact ⟨e,he,fun t a => eq (.inl (t,a)),fun t a => eq (.inr (t,a))⟩

end SteklovLean.Realization.Finite.BridgeScale
