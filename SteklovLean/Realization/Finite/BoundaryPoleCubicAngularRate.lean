module

public import SteklovLean.Realization.Finite.BoundaryKernelQuadraticLog
public import SteklovLean.Realization.Finite.BoundaryPoleTwoVariableModes

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Uniform domination of the angular variation of the actual two-variable
cubic remainder by the universal nonnegative cubic cosine defect. -/
theorem boundaryPoleCubicSeries_angular_uniform_domination {c h φ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) :
    |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h 0| ≤
      24*|boundaryKernelCubicCorrection 1 φ-boundaryKernelCubicCorrection 1 0| := by
  let f : ℝ → ℕ → ℝ := fun t k => Real.exp (-(((k+1:ℕ):ℝ))*h) *
    boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) * Real.cos (((k+1:ℕ):ℝ)*t)
  let g : ℝ → ℕ → ℝ := fun t k =>
    ((1:ℝ)^2/((((k+1:ℕ):ℝ)^2)*(((k+1:ℕ):ℝ)+1))) * Real.cos (((k+1:ℕ):ℝ)*t)
  have hf (t : ℝ) : Summable (f t) := (boundaryPole_twoVariable_series_summable hc hc1 hh t).2
  have hg (t : ℝ) : Summable (g t) := by
    simpa [g] using boundaryKernelCubicCorrection_summable (a := 1) (by norm_num) t
  have hpoint (k : ℕ) : ‖f φ k-f 0 k‖ ≤ 24*(g 0 k-g φ k) := by
    let n : ℝ := ((k+1:ℕ):ℝ)
    have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hn0 : 0 < n := by linarith
    have he : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn0.le) hh)
    have hb := boundaryPoleCubicCoefficient_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
    change |boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 12/n^3 at hb
    have hcoeff : 12/n^3 ≤ 24*(1/(n^2*(n+1))) := by
      apply (div_le_iff₀ (by positivity : 0 < n^3)).2
      have heq : 24*(1/(n^2*(n+1)))*n^3 = 24*n/(n+1) := by field_simp
      rw [heq]
      apply (le_div_iff₀ (by linarith : 0 < n+1)).2
      linarith
    have hdef : 0 ≤ 1-Real.cos (n*φ) := sub_nonneg.mpr (Real.cos_le_one _)
    have hcoef : |Real.exp (-n*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤
        24*(1/(n^2*(n+1))) := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hb.trans hcoeff)
    have hfexpr : f φ k-f 0 k =
        -(Real.exp (-n*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h))*(1-Real.cos (n*φ)) := by
      dsimp [f,n]
      simp only [mul_zero,Real.cos_zero,mul_one]
      ring
    have hgexpr : g 0 k-g φ k = (1/(n^2*(n+1)))*(1-Real.cos (n*φ)) := by
      dsimp [g,n]
      simp only [one_pow,mul_zero,Real.cos_zero,mul_one]
      ring
    rw [hfexpr,hgexpr,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hdef]
    nlinarith [mul_le_mul_of_nonneg_right hcoef hdef]
  have hmajor : Summable (fun k => 24*(g 0 k-g φ k)) := ((hg 0).sub (hg φ)).mul_left 24
  have hbound := tsum_of_norm_bounded hmajor.hasSum hpoint
  have hnon : 0 ≤ boundaryKernelCubicCorrection 1 0-boundaryKernelCubicCorrection 1 φ := by
    unfold boundaryKernelCubicCorrection
    rw [← Summable.tsum_sub (hg 0) (hg φ)]
    apply tsum_nonneg
    intro k
    dsimp [g]
    simp only [one_pow,mul_zero,Real.cos_zero,mul_one]
    have hh := Real.cos_le_one (((k+1:ℕ):ℝ)*φ)
    have hp : 0 ≤ 1/((((k+1:ℕ):ℝ)^2)*(((k+1:ℕ):ℝ)+1)) := by positivity
    nlinarith
  change ‖(∑' k, (f φ k-f 0 k))‖ ≤ ∑' k, 24*(g 0 k-g φ k) at hbound
  rw [Summable.tsum_sub (hf φ) (hf 0),tsum_mul_left,Summable.tsum_sub (hg 0) (hg φ)] at hbound
  change ‖boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h 0‖ ≤
    24*(boundaryKernelCubicCorrection 1 0-boundaryKernelCubicCorrection 1 φ) at hbound
  rw [Real.norm_eq_abs] at hbound
  have hneg : boundaryKernelCubicCorrection 1 φ-boundaryKernelCubicCorrection 1 0 ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]
  linarith

/-- On every physical height, including the edge, the actual cubic series
has a uniform quadratic-logarithmic angular increment. -/
theorem boundaryPoleCubicSeries_angular_uniform_quadratic_log {c h φ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h)
    (hφ : 0 < |φ|) (hsmall : |φ| ≤ 1) :
    |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h 0| ≤
      24*(φ^2/4 + 2*((3*φ^2/2)*(1+Real.log (2/|φ|)) + 6*φ^2)) := by
  exact (boundaryPoleCubicSeries_angular_uniform_domination hc hc1 hh).trans
    (mul_le_mul_of_nonneg_left (boundaryKernelCubic_one_quadratic_log hφ hsmall) (by norm_num))
end SteklovLean.Realization.Finite


