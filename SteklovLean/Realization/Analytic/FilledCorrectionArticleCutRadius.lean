module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! The pinned article's cut radius is R=(5/2)*sqrt(tau), line 932.
The finite-data pole inequality is explicit input, not an assumed limit. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter Set

def realizationArticleCutRadius (τ : ℝ) : ℝ := (5/2)*Real.sqrt τ

theorem realizationArticleCutRadius_pos {τ : ℝ} (hτ : 0<τ) :
    0<realizationArticleCutRadius τ := by unfold realizationArticleCutRadius; positivity

theorem log_realizationArticleCutRadius {τ : ℝ} (hτ : 0<τ) :
    Real.log (realizationArticleCutRadius τ)=Real.log (5/2)+Real.log τ/2 := by
  unfold realizationArticleCutRadius
  rw [Real.log_mul (by norm_num : (5/2 : ℝ)≠0) (Real.sqrt_pos.mpr hτ).ne',Real.log_sqrt hτ.le]

theorem articleCutRadius_log_le_tau_log {τ : ℝ} (hτ : 0<τ) :
    1+|Real.log (realizationArticleCutRadius τ)| ≤
      (1+|Real.log (5/2)|)*(1+|Real.log τ|) := by
  rw [log_realizationArticleCutRadius hτ]
  have htri : |Real.log (5/2)+Real.log τ/2| ≤
      |Real.log (5/2)|+|Real.log τ/2| := abs_add_le _ _
  have hdiv : |Real.log τ/2|=|Real.log τ|/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [hdiv] at htri
  nlinarith [abs_nonneg (Real.log (5/2)),abs_nonneg (Real.log τ),
    mul_nonneg (abs_nonneg (Real.log (5/2))) (abs_nonneg (Real.log τ))]

theorem abs_log_tau_le_articleCutRadius {τ : ℝ} (hτ : 0<τ) :
    |Real.log τ|≤2*(1+|Real.log (5/2)|)*(1+|Real.log (realizationArticleCutRadius τ)|) := by
  have he : Real.log τ=2*(Real.log (realizationArticleCutRadius τ)-Real.log (5/2)) := by
    rw [log_realizationArticleCutRadius hτ]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have hs := abs_sub (Real.log (realizationArticleCutRadius τ)) (Real.log (5/2))
  nlinarith [abs_nonneg (Real.log (5/2)),abs_nonneg (Real.log (realizationArticleCutRadius τ)),
    mul_nonneg (abs_nonneg (Real.log (5/2))) (abs_nonneg (Real.log (realizationArticleCutRadius τ)))]


theorem article_pole_le_cut_log {d τ C : ℝ} (hτ : 0<τ) (hC : 0≤C)
    (hpole : d⁻¹≤C*|Real.log τ|) :
    d⁻¹≤(2*C*(1+|Real.log (5/2)|))*(1+|Real.log (realizationArticleCutRadius τ)|) := by
  have h := hpole.trans (mul_le_mul_of_nonneg_left (abs_log_tau_le_articleCutRadius hτ) hC)
  apply h.trans_eq
  ring


end Steklov.Realization.Analytic
