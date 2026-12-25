module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed

@[expose] public section

/-! Integration of an explicit exponentially weighted far-tail bound. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory

theorem weightedExponentialTail_integral_bound {δ : ℝ} (hδ1 : δ<1)
    (C t L : ℝ) (g : ℝ→ℝ)
    (hg : ∀ r>L, Real.exp (δ*t)*|g r|≤C*Real.exp (-(1-δ)*r)) :
    Real.exp (δ*t)*|∫ r in Ioi L, g r|≤C*Real.exp (-(1-δ)*L)/(1-δ) := by
  have hb : ∀ᵐ r ∂volume.restrict (Ioi L),
      ‖Real.exp (δ*t)*g r‖≤C*Real.exp (-(1-δ)*r) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall (fun r hr => by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using hg r hr)
  have h := norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (by linarith : -(1-δ)<0) L).const_mul C) hb
  rw [integral_const_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
    integral_const_mul,integral_exp_mul_Ioi (by linarith : -(1-δ)<0) L] at h
  simp only [neg_div,div_neg,neg_neg] at h
  convert h using 1 <;> ring

end Steklov.Realization.Analytic
