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

/-! # Functions that vanish on a set of parameters

The derivative of a function vanishes at almost every point of a measurable set on which the function vanishes. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function MeasureTheory
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly

local notation "Plane" => ℝ × ℝ

theorem ae_fderiv_zero_real {h : Plane → ℝ} {K : Set Plane} (hK : MeasurableSet K) (hd : ∀ y ∈ K, DifferentiableAt ℝ h y)
    (hz : ∀ y ∈ K, h y = 0) : ∀ᵐ y ∂volume.restrict K, fderiv ℝ h y = 0 := by
  let I := ContinuousLinearMap.inl ℝ ℝ ℝ
  have ap : ApproximatesLinearOn (fun y => I (h y)) (0 : Plane →L[ℝ] Plane) K 0 := by
    intro x hx y hy
    simp [hz x hx,hz y hy]
  have := ap.norm_fderiv_sub_le volume hK (fun y => I.comp (fderiv ℝ h y))
    fun y hy => (I.hasFDerivAt.comp y (hd y hy).hasFDerivAt).hasFDerivWithinAt
  filter_upwards [this] with y hy
  have e : I.comp (fderiv ℝ h y) = 0 := by
    rw [sub_zero,nonpos_iff_eq_zero,nnnorm_eq_zero] at hy
    exact hy
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg Prod.fst (DFunLike.congr_fun e v)

theorem ae_fderiv_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {h : Plane → V} {K : Set Plane}
    (hK : MeasurableSet K) (hd : ∀ y ∈ K, DifferentiableAt ℝ h y) (hz : ∀ y ∈ K, h y = 0) :
    ∀ᵐ y ∂volume.restrict K, fderiv ℝ h y = 0 := by
  let b := Module.finBasis ℝ V
  let l (i) : V →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have all : ∀ᵐ y ∂volume.restrict K, ∀ i, fderiv ℝ (l i ∘ h) y = 0 := ae_all_iff.mpr fun i =>
    ae_fderiv_zero_real hK (fun y hy => (l i).differentiableAt.comp y (hd y hy)) fun y hy => by simp [hz y hy]
  filter_upwards [all,ae_restrict_mem hK] with y hy yK
  refine ContinuousLinearMap.ext fun v => b.ext_elem fun i => ?_
  have e := DFunLike.congr_fun (hy i) v
  rw [((l i).hasFDerivAt.comp y (hd y yK).hasFDerivAt).fderiv] at e
  simpa [l] using e

/-- **Two maps of class `C²` that agree on a measurable set** have the same second jet at almost every point of the set. -/
theorem ae_two_jet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f g : Plane → V} {K : Set Plane}
    (hK : MeasurableSet K) (hf : ∀ y ∈ K, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ K, ContDiffAt ℝ 2 g y) (e : EqOn f g K) :
    ∀ᵐ y ∂volume.restrict K, fderiv ℝ f y = fderiv ℝ g y ∧ fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y := by
  have df (y) (hy : y ∈ K) := (hf y hy).differentiableAt (by norm_num)
  have dg (y) (hy : y ∈ K) := (hg y hy).differentiableAt (by norm_num)
  have ddf (y) (hy : y ∈ K) := ((hf y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ddg (y) (hy : y ∈ K) := ((hg y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have one : ∀ᵐ y ∂volume.restrict K, fderiv ℝ f y = fderiv ℝ g y := by
    filter_upwards [ae_fderiv_zero (h := f-g) hK (fun y hy => (df y hy).sub (dg y hy)) fun y hy => sub_eq_zero.mpr (e hy),
      ae_restrict_mem hK] with y hy yK
    rw [((df y yK).hasFDerivAt.sub (dg y yK).hasFDerivAt).fderiv] at hy
    exact sub_eq_zero.mp hy
  -- the points with equal differentials form a set of full measure; take a measurable part
  have nul : volume (K ∩ {y | fderiv ℝ f y ≠ fderiv ℝ g y}) = 0 := by
    have := (ae_restrict_iff' hK).mp one
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp this)
    exact fun q => hy.2 (q hy.1)
  let N := toMeasurable volume (K ∩ {y | fderiv ℝ f y ≠ fderiv ℝ g y})
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have zN : volume N = 0 := (measure_toMeasurable _).trans nul
  have eq (y) (hy : y ∈ K \ N) : fderiv ℝ f y = fderiv ℝ g y := by
    by_contra n
    exact hy.2 (subset_toMeasurable _ _ ⟨hy.1,n⟩)
  have two := ae_fderiv_zero (h := fderiv ℝ f-fderiv ℝ g) (hK.diff mN) (fun y hy => (ddf y hy.1).sub (ddg y hy.1))
    fun y hy => sub_eq_zero.mpr (eq y hy)
  rw [ae_restrict_iff' (hK.diff mN)] at two
  rw [ae_restrict_iff' hK]
  filter_upwards [two,measure_eq_zero_iff_ae_notMem.mp zN] with y h₁ h₂ yK
  have k := h₁ ⟨yK,h₂⟩
  rw [((ddf y yK).hasFDerivAt.sub (ddg y yK).hasFDerivAt).fderiv] at k
  exact ⟨eq y ⟨yK,h₂⟩,sub_eq_zero.mp k⟩


end SteklovLean.Realization.Assembly
