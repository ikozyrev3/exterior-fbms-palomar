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
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.AnnulusCylinder
public import SteklovLean.Realization.Finite.AnnulusPhysicalGraph
public import SteklovLean.Realization.Finite.ArticleAuxiliaryAmbientMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale

@[expose] public section

/-!
# A tube around the base

The auxiliary normal exponential map of the rotational annulus is injective on
the tube of auxiliary heights smaller than a fixed multiple of the radius `λ(t)`,
for all parameters `1/2 ≤ c ≤ 4/5`. These include `c = 4/5` and the parameters of the
doubling. The outer sheets of the three constructions lie in every such tube
when the small parameter tends to zero, and sheets with ordered heights are
disjoint.

The modules on the sheets use the Euclidean speed `f` as parameter: `annulusTube c p f`
is the endpoint of the geodesic with initial velocity `f n`. The auxiliary height
is `Ω f`, because the unit normal of the auxiliary metric is `Ω⁻¹ n`. All
statements here are in the auxiliary height.
-/

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {c : ℝ}

/-- The conformal factor at a point of the annulus. -/
def baseOmega (c : ℝ) (p : HalfCylinder (Real.artanh c)) : ℝ :=
  articleSectionTwoAuxiliaryAmbientOmega (annulusCylinderPosition c p)


theorem baseOmega_bounds (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) :
    1/3 ≤ baseOmega c p ∧ baseOmega c p ≤ 1 := by
  have hX := annulusCylinderPosition_exterior hc hc1 p
  unfold baseOmega
  rw [articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior hX]
  generalize ‖annulusCylinderPosition c p‖ = r at hX
  rcases le_total 3 r with h | h
  · rw [articleSectionTwoAuxiliaryOmegaProfile_eq_one_of_three_le h]; norm_num
  have hl := Real.log_nonneg hX
  have h3 : Real.log r ≤ Real.log 3 := Real.log_le_log (by linarith) h
  have a := Real.smoothTransition.nonneg (r-2)
  have b := Real.smoothTransition.le_one (r-2)
  unfold articleSectionTwoAuxiliaryOmegaProfile
  constructor
  · rw [← Real.log_le_iff_le_exp (by norm_num), one_div, Real.log_inv]
    nlinarith
  · rw [Real.exp_le_one_iff]
    nlinarith


/-- The radius and the distance to the origin are comparable. -/
theorem radius_le_norm (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) :
    annulusRadius c p.1 ≤ ‖annulusCylinderPosition c p‖ := by
  rcases p with ⟨t, φ⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep φ
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [annulusCylinderPosition_coe, annulusPosition_norm_sq c hc hc1]
  nlinarith [sq_nonneg (annulusHeight c t)]


end SteklovLean.Realization.Embedding
