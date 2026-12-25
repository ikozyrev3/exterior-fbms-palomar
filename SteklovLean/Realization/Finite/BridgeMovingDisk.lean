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

theorem high_centres {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t-realizationCriticalHeight d| ≤ 1 →
      Real.artanh (realizationCriticalParameter d) + 1 < t ∧
      dist (Real.tanh t) 1 < ε ∧ 1 ≤ annulusRadius (realizationCriticalParameter d) t := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (Real.log ε - 2)] with d hd hd1 hl he t ht
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  unfold realizationCriticalHeight at ht
  rw [one_div,Real.log_inv] at ht
  have hx : Real.artanh c + 8 < t := by unfold c; linarith [(abs_le.mp ht).1]
  have ht0 : 8 < t := by linarith [Real.artanh_nonneg hc.1.le]
  have hn : 1/4 ≤ neckScale c := by
    have hhalf : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
    have hsq : c^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
    have hh : 1/2 ≤ Real.sqrt (1-c^2) := by
      apply Real.le_sqrt_of_sq_le
      linarith [show 0 < d from hd]
    exact (show (1:ℝ)/4 = 1/2 * (1/2) by norm_num).le.trans
      (mul_le_mul hhalf hh (by norm_num) hc.1.le)
  refine ⟨by change Real.artanh c + 1 < t; linarith,?_,?_⟩
  · have hlog : -t < Real.log ε := by
      have h0 := Real.artanh_nonneg hc.1.le
      unfold c at h0
      linarith [(abs_le.mp ht).1]
    have hlt := (Real.lt_log_iff_exp_lt hε).mp hlog
    rw [Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr
      ((le_abs_self _).trans_lt (Real.abs_tanh_lt_one t))),Real.tanh_eq_sinh_div_cosh,
      ← div_self (Real.cosh_pos t).ne', ← sub_div, div_lt_iff₀ (Real.cosh_pos t)]
    have hdiff : Real.cosh t - Real.sinh t = Real.exp (-t) := by
      rw [Real.cosh_eq,Real.sinh_eq]; ring
    rw [hdiff]
    exact hlt.trans_le (le_mul_of_one_le_right hε.le (Real.one_le_cosh t))
  · have hl : 4 ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]
    change 1 ≤ neckScale c * Real.cosh t
    nlinarith


end SteklovLean.Realization.Finite.BridgeScale


