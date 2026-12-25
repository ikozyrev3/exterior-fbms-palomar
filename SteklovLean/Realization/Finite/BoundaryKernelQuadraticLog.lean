module

public import SteklovLean.Realization.Finite.BoundaryKernelDiagonalCusp
public import SteklovLean.Realization.Finite.BoundaryKernelUniformCusp
public import SteklovLean.Realization.Finite.BridgeUniformAngularLog

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite
open BridgeScale

/-- The universal cubic defect is controlled by the already established
quadratic-logarithmic direct Green series, with frequency one explicit. -/
theorem boundaryKernelCubic_one_quadratic_log {θ : ℝ}
    (hθ : 0 < |θ|) (hsmall : |θ| ≤ 1) :
    |boundaryKernelCubicCorrection 1 θ-boundaryKernelCubicCorrection 1 0| ≤
      θ^2/4 + 2*((3*θ^2/2)*(1+Real.log (2/|θ|)) + 6*θ^2) := by
  let f : ℝ → ℕ → ℝ := fun t k =>
    ((1:ℝ)^2/((((k+1:ℕ):ℝ)^2)*(((k+1:ℕ):ℝ)+1))) * Real.cos (((k+1:ℕ):ℝ)*t)
  let g : ℕ → ℝ := fun k => greenDirectMode (k+2) 0 (0,θ)-greenDirectMode (k+2) 0 (0,0)
  have hf (t : ℝ) : Summable (f t) := boundaryKernelCubicCorrection_summable (a := 1) (by norm_num) t
  have hg : Summable g := (greenDirectMode_summable_norm 0 (0,θ)).of_norm.sub
    (greenDirectMode_summable_norm 0 (0,0)).of_norm
  have hdiff : Summable (fun k : ℕ => f 0 k-f θ k) := (hf 0).sub (hf θ)
  have hpoint (k : ℕ) : 0 ≤ f 0 (k+1)-f θ (k+1) ∧
      f 0 (k+1)-f θ (k+1) ≤ 2*g k := by
    let n : ℝ := ((k+2:ℕ):ℝ)
    have hn : (2:ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 2 ≤ k+2 by omega)
    have hn0 : 0 < n := by linarith
    have hn1 : 0 < n^2-1 := by nlinarith
    have hcos : 0 ≤ 1-Real.cos (n*θ) := sub_nonneg.mpr (Real.cos_le_one _)
    have hcoef : 1/(n^2*(n+1)) ≤ 1/(n*(n^2-1)) := by
      apply one_div_le_one_div_of_le (by positivity : 0 < n*(n^2-1))
      nlinarith [sq_nonneg n]
    have he : f 0 (k+1)-f θ (k+1) = (1-Real.cos (n*θ))/(n^2*(n+1)) := by
      dsimp [f,n]
      push_cast
      simp only [one_pow,mul_zero,Real.cos_zero,mul_one]
      ring
    have he' : g k = (1-Real.cos (n*θ))/(2*n*(n^2-1)) := by
      dsimp [g,greenDirectMode,greenDirectRemainder,radialW,n]
      push_cast
      simp only [sub_self,abs_zero,mul_zero,neg_zero,Real.exp_zero,Real.tanh_zero,
        max_self,min_self,zero_sub,sub_zero,one_mul,zero_mul,Real.cos_zero,mul_one]
      ring
    rw [he,he']
    constructor
    · positivity
    · have hh := mul_le_mul_of_nonneg_right hcoef hcos
      have hl : (1-Real.cos (n*θ))/(n^2*(n+1)) =
          (1/(n^2*(n+1)))*(1-Real.cos (n*θ)) := by ring
      have hr : 2*((1-Real.cos (n*θ))/(2*n*(n^2-1))) =
          (1/(n*(n^2-1)))*(1-Real.cos (n*θ)) := by field_simp
      rw [hl,hr]
      exact hh
  have hsum : (∑' k : ℕ, (f 0 (k+1)-f θ (k+1))) ≤ 2*(∑' k, g k) := by
    have hs := (summable_nat_add_iff 1).2 hdiff
    have hh := Summable.tsum_le_tsum (fun k => (hpoint k).2) hs (hg.mul_left 2)
    simpa only [tsum_mul_left] using hh
  have hsum0 : 0 ≤ ∑' k, g k := tsum_nonneg (fun k => by have h := hpoint k; linarith)
  have hfirst : 0 ≤ f 0 0-f θ 0 ∧ f 0 0-f θ 0 ≤ θ^2/4 := by
    have hcos0 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
    dsimp [f]
    norm_num
    constructor <;> nlinarith
  have hnon : 0 ≤ boundaryKernelCubicCorrection 1 0-boundaryKernelCubicCorrection 1 θ := by
    change 0 ≤ (∑' k, f 0 k)-(∑' k, f θ k)
    rw [← Summable.tsum_sub (hf 0) (hf θ)]
    apply tsum_nonneg
    intro k
    dsimp [f]
    simp only [one_pow,mul_zero,Real.cos_zero,mul_one]
    have hcos := Real.cos_le_one (((k+1:ℕ):ℝ)*θ)
    have hp : 0 ≤ 1/((((k+1:ℕ):ℝ)^2)*(((k+1:ℕ):ℝ)+1)) := by positivity
    nlinarith
  have hmain : boundaryKernelCubicCorrection 1 0-boundaryKernelCubicCorrection 1 θ ≤
      θ^2/4 + 2*(∑' k, g k) := by
    change (∑' k, f 0 k)-(∑' k, f θ k) ≤ _
    rw [← Summable.tsum_sub (hf 0) (hf θ),← hdiff.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one]
    linarith [hfirst.2,hsum]
  have hseries : (∑' k, g k) = greenDirectSeries 0 (0,θ)-greenDirectSeries 0 (0,0) := by
    unfold greenDirectSeries
    exact Summable.tsum_sub (greenDirectMode_summable_norm 0 (0,θ)).of_norm
      (greenDirectMode_summable_norm 0 (0,0)).of_norm
  rw [hseries] at hmain
  have hq := green_direct_series_angular_quadratic_log 0 0 θ hθ hsmall
  have hnegative : boundaryKernelCubicCorrection 1 θ-boundaryKernelCubicCorrection 1 0 ≤ 0 := by linarith
  rw [abs_of_nonpos hnegative]
  have habs : greenDirectSeries 0 (0,θ)-greenDirectSeries 0 (0,0) ≤
      |greenDirectSeries 0 (0,θ)-greenDirectSeries 0 (0,0)| := le_abs_self _
  linarith

end SteklovLean.Realization.Finite


