module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckGlobalSourceExtension

@[expose] public section

/-! Local weighted increments and a weighted point bound imply a genuine
global Holder bound for exponential conjugation, with unchanged exponent. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem exponentialConjugate_holder {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    {δ M K : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hM : 0≤M) (hK : 0≤K)
    (F : GlobalAngularCylinder→ℝ)
    (hb : ∀ p, Real.exp (δ*p.1)*|F p|≤M)
    (hi : ∀ p z, dist p z≤1 → Real.exp (δ*p.1)*|F p-F z|≤K*(dist p z)^(α : ℝ))
    (p z : GlobalAngularCylinder) :
    |Real.exp (δ*p.1)*F p-Real.exp (δ*z.1)*F z|≤(K+2*M)*(dist p z)^(α : ℝ) := by
  have hv (p) : |Real.exp (δ*p.1)*F p|≤M := by
    simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using hb p
  by_cases hd : dist p z≤1
  · have hheight : |p.1-z.1|≤dist p z := by
      rw [Prod.dist_eq,Real.dist_eq]
      exact le_max_left _ _
    have harg : |δ*(p.1-z.1)|≤dist p z := by
      rw [abs_mul,abs_of_nonneg hδ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hδ1).trans hheight
    have he := Real.abs_exp_sub_one_le (harg.trans hd)
    have he' : |Real.exp (δ*(p.1-z.1))-1|≤2*dist p z := he.trans (by linarith)
    have hexp : Real.exp (δ*(p.1-z.1))*Real.exp (δ*z.1)=Real.exp (δ*p.1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have halg : Real.exp (δ*p.1)*F p-Real.exp (δ*z.1)*F z=
        Real.exp (δ*p.1)*(F p-F z)+
          (Real.exp (δ*(p.1-z.1))-1)*(Real.exp (δ*z.1)*F z) := by
      rw [sub_mul,one_mul,← mul_assoc,hexp]
      ring
    have hpow : dist p z≤(dist p z)^(α : ℝ) :=
      Real.self_le_rpow_of_le_one dist_nonneg hd hα1
    rw [halg]
    calc
      _ ≤ _ := abs_add_le _ _
      _ = Real.exp (δ*p.1)*|F p-F z|+
          |Real.exp (δ*(p.1-z.1))-1| * |Real.exp (δ*z.1)*F z| := by
        rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
      _ ≤ K*(dist p z)^(α : ℝ)+(2*dist p z)*M :=
        add_le_add (hi p z hd) (mul_le_mul he' (hv z) (abs_nonneg _) (by positivity))
      _ ≤ K*(dist p z)^(α : ℝ)+2*(dist p z)^(α : ℝ)*M := by
        gcongr
      _ = _ := by ring
  · have hp : (1 : ℝ)≤(dist p z)^(α : ℝ) := Real.one_le_rpow (le_of_not_ge hd) α.property
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ 2*M := by linarith [hv p,hv z]
      _ ≤ (2*M)*(dist p z)^(α : ℝ) := le_mul_of_one_le_right (by positivity) hp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : 2*M≤K+2*M) (by positivity)

end Steklov.Realization.Analytic
