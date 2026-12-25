module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A positive lower bound on `d*s` converts the inverse critical parameter
into the actual logarithmic scale of the waist. -/
theorem inverseParameter_le_logScale {Γ d s : ℝ}
    (hΓ : 0 < Γ) (hd : 0 < d) (hs : 0 ≤ s) (hscale : Γ/2 ≤ d*s) :
    1+d⁻¹ ≤ (1+2/Γ)*(1+s) := by
  have hh := mul_le_mul_of_nonneg_right hscale (inv_nonneg.mpr hd.le)
  have he : d*s*d⁻¹ = s := by field_simp
  rw [he] at hh
  have hnum : d⁻¹*Γ ≤ 2*s := by nlinarith [hh]
  have hinv : d⁻¹ ≤ (2/Γ)*s := by
    calc
      _ ≤ (2*s)/Γ := (le_div_iff₀ hΓ).2 (by nlinarith [hnum])
      _ = _ := by ring
  have hfactor : 0 ≤ 2/Γ := by positivity
  nlinarith [mul_nonneg hfactor hs]


end SteklovLean.Realization.Finite
