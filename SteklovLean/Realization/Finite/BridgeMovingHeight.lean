module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.AnnulusCoordinates
public import SteklovLean.Realization.Finite.SelfForceFarHeight

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.MazetMendesHalfCylinder
end SteklovLean.MazetMendesHalfCylinder
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField MazetMendesHalfCylinder

theorem small_inverse_radius {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t-realizationCriticalHeight d| ≤ 1 →
      (annulusRadius (realizationCriticalParameter d) t)⁻¹ < ε := by
  have hcont : Continuous (fun d => neckScale (realizationCriticalParameter d)) := by
    unfold neckScale realizationCriticalParameter
    fun_prop
  have hlim : 1/4 < neckScale (realizationCriticalParameter 0) := by
    unfold neckScale realizationCriticalParameter
    norm_num [Real.sq_sqrt]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  filter_upwards [(hcont.continuousAt.eventually_const_lt hlim).filter_mono nhdsWithin_le_nhds,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-ε⁻¹-1)] with d hn hl t ht
  have ht' : 8*ε⁻¹ < t := by
    unfold realizationCriticalHeight at ht
    rw [one_div,Real.log_inv] at ht
    have hp : 0 ≤ realizationCriticalParameter d := Real.sqrt_nonneg _
    linarith [Real.artanh_nonneg hp,(abs_le.mp ht).1,inv_pos.mpr hε]
  have hL : 4*ε⁻¹ < Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp t,Real.exp_pos (-t)]
  have hr : ε⁻¹ < annulusRadius (realizationCriticalParameter d) t := by
    unfold annulusRadius
    nlinarith [Real.cosh_pos t]
  exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr hε) hr) hε).mpr hr


end SteklovLean.Realization.Finite.BridgeScale


