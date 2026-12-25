module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticlePregluingInterpolation

@[expose] public section

/-! The linear curvature of the actual radial interpolation in physical coordinates. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

def physicalPregluingWeight (r₀ r₁ : ℝ) (z : ℂ) : ℝ :=
  articlePregluingRadialWeight r₀ r₁ (z.re, z.im)

def physicalPregluingBlend (r₀ r₁ : ℝ) (f g : ℂ → ℝ) (z : ℂ) : ℝ :=
  g z + physicalPregluingWeight r₀ r₁ z * (f z - g z)

theorem physicalPregluingWeight_smooth (r₀ r₁ : ℝ) :
    ContDiff ℝ ∞ (physicalPregluingWeight r₀ r₁) :=
  articlePregluingRadialWeight_contDiff.comp
    (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)

theorem physicalPregluingBlend_eq (r₀ r₁ : ℝ) (f g : ℂ → ℝ) (z : ℂ) :
    physicalPregluingBlend r₀ r₁ f g z =
      articlePregluingGraphBlend r₀ r₁ (fun p ↦ f ⟨p.1,p.2⟩)
        (fun p ↦ g ⟨p.1,p.2⟩) (z.re,z.im) := by
  dsimp [physicalPregluingBlend, physicalPregluingWeight, articlePregluingGraphBlend]
  ring

theorem physicalPregluingBlend_smooth {U : Set ℂ} (r₀ r₁ : ℝ) {f g : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (physicalPregluingBlend r₀ r₁ f g) U :=
  hg.add ((physicalPregluingWeight_smooth r₀ r₁).contDiffOn.mul (hf.sub hg))


end SteklovLean.Realization.Finite


