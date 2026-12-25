module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.CriticalPhysicalLogRadius

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.RegularField
end SteklovLean.Realization.Finite.RegularField
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder ForceBallField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem far_radius :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      K ≤ neckScale c ∧ Real.artanh c ≤ realizationCriticalHeight d ∧
      ∀ t : ℝ, realizationCriticalHeight d ≤ t → 4 ≤ annulusRadius c t := by
  obtain ⟨C,hC,h⟩ := criticalPhysicalLogConstants_eventually_bound
  let K := Real.exp (-C)/2
  have kp : 0 < K := by unfold K; positivity
  refine ⟨K,kp,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(8/K))] with d hb hd hd1 hl
  intro c
  change 0 < d at hd
  change d < 1 at hd1
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,hd1⟩
  have hk : K ≤ neckScale c := by
    have he : -C ≤ Real.log (2*neckScale c) := by
      change |Real.log (2*neckScale c)| + |Real.artanh c| ≤ C at hb
      linarith [neg_le_abs (Real.log (2*neckScale c)),abs_nonneg (Real.artanh c)]
    have hh := Real.exp_le_exp.mpr he
    rw [Real.exp_log (mul_pos (by norm_num) (neckScale_pos hc.1 hc.2))] at hh
    unfold K
    linarith
  have hx : 8/K ≤ Real.log (1/d) := by rw [one_div,Real.log_inv]; linarith
  have hx0 : 0 ≤ Real.log (1/d) := le_trans (by positivity : 0 ≤ 8/K) hx
  refine ⟨hk,le_add_of_nonneg_right (by positivity : 0 ≤ 10 * Real.log (1/d)),?_⟩
  intro t ht
  have hh : 8/K ≤ t := by
    change Real.artanh c + 10*Real.log (1/d) ≤ t at ht
    linarith [Real.artanh_nonneg hc.1.le]
  have he : 8 ≤ Real.exp t * K := (div_le_iff₀ kp).mp
    (hh.trans (by linarith [Real.add_one_le_exp t]))
  rw [annulusRadius,Real.cosh_eq]
  nlinarith [mul_le_mul_of_nonneg_left hk (Real.exp_pos t).le,
    mul_pos (neckScale_pos hc.1 hc.2) (Real.exp_pos (-t))]


open RegularField


