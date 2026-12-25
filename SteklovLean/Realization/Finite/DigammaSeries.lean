module

public import Mathlib.Analysis.Convex.Deriv
public import SteklovLean.Realization.Finite.BoundaryKernelDiagonalSeries
public import SteklovLean.Realization.Finite.GenusZeroParameters

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual complex Gamma logarithmic derivative restricts to the actual
real Gamma derivative ratio on the positive real axis. -/
theorem realizationRealDigamma_eq_gamma_derivative_ratio {x : ℝ} (hx : 0<x) :
    realizationRealDigamma x = deriv Real.Gamma x/Real.Gamma x := by
  have hnx : ∀ m : ℕ, (x:ℂ) ≠ -m := by
    intro m hm
    have hh := congrArg Complex.re hm
    simp only [Complex.neg_re,Complex.natCast_re,Complex.ofReal_re] at hh
    have hn : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd := (Complex.differentiableAt_Gamma (x:ℂ) hnx).hasDerivAt.real_of_complex.deriv
  change deriv Real.Gamma x = (deriv Complex.Gamma (x:ℂ)).re at hd
  unfold realizationRealDigamma Complex.digamma
  rw [logDeriv_apply,Complex.Gamma_ofReal,Complex.div_ofReal_re,← hd]

/-- Genuine scalar derivative of log Gamma, the convex function used below. -/
theorem realizationRealDigamma_eq_deriv_logGamma {x : ℝ} (hx : 0<x) :
    realizationRealDigamma x = deriv (fun y : ℝ => Real.log (Real.Gamma y)) x := by
  have hg : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma
    (fun m => ne_of_gt (by have hn : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith))
  rw [realizationRealDigamma_eq_gamma_derivative_ratio hx]
  exact (hg.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne').deriv.symm

/-- The source real digamma is monotone on its whole positive domain. -/
theorem realizationRealDigamma_monotoneOn : MonotoneOn realizationRealDigamma (Ioi (0:ℝ)) := by
  have hd : ∀ x ∈ Ioi (0:ℝ), DifferentiableAt ℝ (fun y : ℝ => Real.log (Real.Gamma y)) x := by
    intro x hx
    exact (Real.differentiableAt_Gamma (fun m => ne_of_gt
      (by have hn : (0:ℝ) ≤ m := Nat.cast_nonneg m; change 0<x at hx; linarith))).log
      (Real.Gamma_pos_of_pos hx).ne'
  intro x hx y hy hxy
  rw [realizationRealDigamma_eq_deriv_logGamma hx,realizationRealDigamma_eq_deriv_logGamma hy]
  exact Real.convexOn_log_Gamma.monotoneOn_deriv hd hx hy hxy

/-- Exact source digamma recurrence, with the actual Gamma normalization. -/
theorem realizationRealDigamma_add_one {x : ℝ} (hx : 0<x) :
    realizationRealDigamma (x+1) = realizationRealDigamma x+x⁻¹ := by
  have hnx : ∀ m : ℕ, (x:ℂ) ≠ -m := by
    intro m hm
    have hh := congrArg Complex.re hm
    simp only [Complex.neg_re,Complex.natCast_re,Complex.ofReal_re] at hh
    have hn : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hh := congrArg Complex.re (Complex.digamma_apply_add_one (x:ℂ) hnx)
  simpa only [realizationRealDigamma,Complex.ofReal_add,Complex.ofReal_one,Complex.add_re,
    ← Complex.ofReal_inv,Complex.ofReal_re] using hh

theorem realizationRealDigamma_one :
    realizationRealDigamma 1 = -Real.eulerMascheroniConstant := by
  have hh := congrArg Complex.re Complex.digamma_one
  simpa only [realizationRealDigamma,Complex.ofReal_one,Complex.neg_re,Complex.ofReal_re] using hh

/-- Exact finite partial sums of reciprocals as ACTUAL digamma differences. -/
theorem realizationRealDigamma_add_nat {x : ℝ} (hx : 0<x) (n : ℕ) :
    realizationRealDigamma (x+(n:ℝ)) = realizationRealDigamma x+
      ∑ k ∈ Finset.range n, (x+(k:ℝ))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < x+(n:ℝ) := by positivity
    rw [Nat.cast_succ,← add_assoc,realizationRealDigamma_add_one hp,ih,Finset.sum_range_succ]
    ring


/-- Fixed shifts of the ACTUAL digamma have vanishing difference at positive
integers. Convexity and the exact recurrence prove this, without assuming
an asymptotic expansion or differentiating a pointwise Gamma limit. -/
theorem realizationRealDigamma_shift_difference_tendsto {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => realizationRealDigamma ((n:ℝ)+x)-
      realizationRealDigamma ((n:ℝ)+1)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := exists_nat_gt x
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => -(n:ℝ)⁻¹) atTop (𝓝 0) := by simpa using hi.neg
  have hhi : Tendsto (fun n : ℕ => (M:ℝ)*(n:ℝ)⁻¹) atTop (𝓝 0) := by simpa using hi.const_mul (M:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnp : (0:ℝ)<n := by exact_mod_cast hn
    have hlow := realizationRealDigamma_monotoneOn hnp (by positivity : (0:ℝ)<(n:ℝ)+x)
      (by linarith : (n:ℝ) ≤ (n:ℝ)+x)
    have hrec := realizationRealDigamma_add_one hnp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnp : (0:ℝ)<n := by exact_mod_cast hn
    have hMP : (0:ℝ)<(n:ℝ)+(M:ℝ) := by positivity
    have hupper := realizationRealDigamma_monotoneOn (by positivity : (0:ℝ)<(n:ℝ)+x) hMP
      (by linarith : (n:ℝ)+x ≤ (n:ℝ)+(M:ℝ))
    have hrec := realizationRealDigamma_add_one hnp
    have hsum : (∑ k ∈ Finset.range M, ((n:ℝ)+(k:ℝ))⁻¹) ≤ (M:ℝ)*(n:ℝ)⁻¹ := by
      calc
        _ ≤ ∑ k ∈ Finset.range M, (n:ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro k hk
          exact inv_anti₀ hnp (by have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
        _ = _ := by simp
    have hnM := realizationRealDigamma_add_nat hnp M
    linarith [inv_pos.mpr hnp]

/-- The exact partial-sum identity behind the source digamma regular value. -/
theorem realizationRealDigamma_reciprocal_partial_sum {a : ℝ} (ha : -1<a) (N : ℕ) :
    (∑ k ∈ Finset.range N, (1/((k:ℝ)+1)-1/((k:ℝ)+1+a))) =
      Real.eulerMascheroniConstant+realizationRealDigamma (1+a)-
        (realizationRealDigamma ((N:ℝ)+1+a)-realizationRealDigamma ((N:ℝ)+1)) := by
  have h1 := realizationRealDigamma_add_nat (by norm_num : (0:ℝ)<1) N
  have h2 := realizationRealDigamma_add_nat (by linarith : (0:ℝ)<1+a) N
  rw [realizationRealDigamma_one] at h1
  have he1 : (∑ k ∈ Finset.range N, (1+(k:ℝ))⁻¹) =
      ∑ k ∈ Finset.range N, 1/((k:ℝ)+1) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [one_div,add_comm]
  have he2 : (∑ k ∈ Finset.range N, (1+a+(k:ℝ))⁻¹) =
      ∑ k ∈ Finset.range N, 1/((k:ℝ)+1+a) := by
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he1] at h1
  rw [he2] at h2
  rw [Finset.sum_sub_distrib]
  have harg1 : 1+(N:ℝ)=(N:ℝ)+1 := by ring
  have harg2 : 1+a+(N:ℝ)=(N:ℝ)+1+a := by ring
  rw [harg1] at h1
  rw [harg2] at h2
  linarith

/-- The source digamma series identity, proved for EVERY a>-1 with the
actual Gamma logarithmic derivative and the actual Euler constant. -/
theorem realizationRealDigamma_reciprocal_hasSum {a : ℝ} (ha : -1<a) :
    HasSum (fun k : ℕ => 1/((k:ℝ)+1)-1/((k:ℝ)+1+a))
      (Real.eulerMascheroniConstant+realizationRealDigamma (1+a)) := by
  have ht := (realizationRealDigamma_shift_difference_tendsto (by linarith : (0:ℝ)<1+a)).const_sub
    (Real.eulerMascheroniConstant+realizationRealDigamma (1+a))
  have ht' : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (1/((k:ℝ)+1)-1/((k:ℝ)+1+a))) atTop
      (𝓝 (Real.eulerMascheroniConstant+realizationRealDigamma (1+a))) := by
    convert ht using 1
    · funext N
      rw [realizationRealDigamma_reciprocal_partial_sum ha N]
      congr 2
      congr 1
      ring
    · simp
  have hs : Summable (fun k : ℕ => 1/((k:ℝ)+1)-1/((k:ℝ)+1+a)) := by
    have hdiag := boundaryKernelDiagonalTerm_summable ha 0
    apply hdiag.congr
    intro k
    have hn : (0:ℝ)<(k:ℝ)+1 := by positivity
    have hna : (0:ℝ)<(k:ℝ)+1+a := by have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
    simp only [boundaryKernelDiagonalTerm,mul_zero,Real.cos_zero,mul_one,Nat.cast_add,Nat.cast_one]
    field_simp [hn.ne',hna.ne']
    ring
  have heq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht'
  exact heq ▸ hs.hasSum


/-- The ORIGINAL absolutely convergent diagonal correction is the actual
Euler/digamma value, not a new definition of either function. -/
theorem boundaryKernelRegularCorrection_zero_eq_digamma {a : ℝ} (ha : -1<a) :
    boundaryKernelRegularCorrection a 0 = Real.eulerMascheroniConstant+realizationRealDigamma (1+a) := by
  unfold boundaryKernelRegularCorrection
  have heq : boundaryKernelDiagonalTerm a 0 =
      (fun k : ℕ => 1/((k:ℝ)+1)-1/((k:ℝ)+1+a)) := by
    funext k
    have hn : (0:ℝ)<(k:ℝ)+1 := by positivity
    have hna : (0:ℝ)<(k:ℝ)+1+a := by have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
    simp only [boundaryKernelDiagonalTerm,mul_zero,Real.cos_zero,mul_one,Nat.cast_add,Nat.cast_one]
    field_simp [hn.ne',hna.ne']
    ring
  rw [heq]
  exact (realizationRealDigamma_reciprocal_hasSum ha).tsum_eq

/-- Exact source E_b equals the scaled ORIGINAL Fourier regular corrections,
for every positive boundary count and every actual 0<c<1. -/
theorem genusZeroCorrection_eq_scaled_regular_corrections (b : ℕ) [NeZero b]
    {c : ℝ} (hc : 0<c) (hc1 : c<1) :
    genusZeroCorrection b c = (1/2:ℝ)*
      (boundaryKernelRegularCorrection ((c-Real.sqrt (1-c^2))/(b:ℝ)) 0+
        boundaryKernelRegularCorrection ((c+Real.sqrt (1-c^2))/(b:ℝ)) 0) := by
  obtain ⟨hm,hp⟩ := boundaryShiftKernel_indices hc hc1
  have hb : (0:ℝ)<b := by exact_mod_cast NeZero.pos b
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hbm : -1 < (c-Real.sqrt (1-c^2))/(b:ℝ) :=
    (lt_div_iff₀ hb).mpr (by nlinarith)
  have hbp : -1 < (c+Real.sqrt (1-c^2))/(b:ℝ) :=
    (lt_div_iff₀ hb).mpr (by nlinarith)
  rw [boundaryKernelRegularCorrection_zero_eq_digamma hbm,
    boundaryKernelRegularCorrection_zero_eq_digamma hbp]
  unfold genusZeroCorrection
  ring


end SteklovLean.Realization.Finite


