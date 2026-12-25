module

public import SteklovLean.Realization.Finite.GreenDirectRemainder
public import SteklovLean.Realization.Finite.InteriorGreenMeanCritical

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- On a far half-line the original radial potential has an exponentially
small Lipschitz constant, retaining the displacement factor. -/
theorem radialW_far_lipschitz {a t s : ℝ} (ht : a ≤ t) (hs : a ≤ s) :
    |radialW t - radialW s| ≤ (4 * Real.exp (-2*a))*|t-s| := by
  have hb : ∀ x ∈ Ici a, ‖deriv radialW x‖ ≤ 4 * Real.exp (-2*a) := by
    intro x hx
    have hx' : a ≤ x := hx
    have he : Real.exp (-2*x) ≤ Real.exp (-2*a) := Real.exp_le_exp.mpr (by linarith)
    have hw : 1 - radialW x^2 = radialSech x^2 := by nlinarith [radialSech_sq_add_radialW_sq x]
    rw [(radialW_derivative x).deriv, hw, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (radialSech_sq_exp_bound x).trans (by nlinarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := radialW) (s := Ici a) (fun x _ => (radialW_derivative x).differentiableAt)
    hb (convex_Ici a) hs ht
  simpa only [Real.norm_eq_abs] using h

/-- The actual direct remainder has cubic Fourier decay multiplied by
the common far-height exponential, including on the radial seam. -/
theorem greenDirectRemainder_far_cubic_bound {n : ℕ} (hn : 2 ≤ n) {a t s : ℝ}
    (ht : a ≤ t) (hs : a ≤ s) :
    |greenDirectRemainder n t s| ≤ (8 / (n : ℝ)^3) * Real.exp (-2*a) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hden := greenHigher_denominator_ge_cube hn
  have hdp : 0 < 2 * (n : ℝ) * ((n : ℝ)^2-1) := lt_of_lt_of_le (pow_pos hnp 3) hden
  have hdiff := radialW_far_lipschitz (a := a) (t := max t s) (s := min t s)
    (le_max_of_le_left ht) (le_min ht hs)
  have hdist : |max t s-min t s| = |t-s| := by simp [max_sub_min_eq_abs, abs_sub_comm]
  rw [hdist] at hdiff
  have hprod : |1-radialW t*radialW s| ≤ 4*Real.exp (-2*a) := by
    rw [abs_sub_comm]
    exact radialW_product_sub_one_bound hs ht
  have hA : |(n : ℝ)*(radialW (max t s)-radialW (min t s)) + 1-radialW t*radialW s| ≤
      (n : ℝ) * (4*Real.exp (-2*a)*|t-s|) + 4*Real.exp (-2*a) := by
    have hh := abs_add_le ((n : ℝ)*(radialW (max t s)-radialW (min t s))) (1-radialW t*radialW s)
    rw [abs_mul, abs_of_pos hnp] at hh
    have he : (n : ℝ)*(radialW (max t s)-radialW (min t s)) + 1-radialW t*radialW s =
        (n : ℝ)*(radialW (max t s)-radialW (min t s)) + (1-radialW t*radialW s) := by ring
    rw [he]
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hdiff hnp.le) hprod)
  have hE0 : 0 ≤ Real.exp (-(n : ℝ)*|t-s|) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(n : ℝ)*|t-s|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnp.le) (abs_nonneg _))
  have hweighted : Real.exp (-(n : ℝ)*|t-s|) *
      |(n : ℝ)*(radialW (max t s)-radialW (min t s)) + 1-radialW t*radialW s| ≤
      8*Real.exp (-2*a) := by
    calc
      _ ≤ Real.exp (-(n : ℝ)*|t-s|) * ((n : ℝ) * (4*Real.exp (-2*a)*|t-s|) + 4*Real.exp (-2*a)) := mul_le_mul_of_nonneg_left hA hE0
      _ = (4*Real.exp (-2*a)) * ((n : ℝ)*|t-s| *Real.exp (-(n : ℝ)*|t-s|) + Real.exp (-(n : ℝ)*|t-s|)) := by ring
      _ ≤ 8*Real.exp (-2*a) := by
        have hh := green_damped_displacement_bound (n : ℝ) |t-s|
        nlinarith [Real.exp_pos (-2*a)]
  unfold greenDirectRemainder
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hdp]
  calc
    _ ≤ (8*Real.exp (-2*a))/(2*(n : ℝ)*((n : ℝ)^2-1)) := div_le_div_of_nonneg_right hweighted hdp.le
    _ ≤ (8*Real.exp (-2*a))/(n : ℝ)^3 := div_le_div_of_nonneg_left (by positivity) (pow_pos hnp 3) hden
    _ = _ := by ring

end SteklovLean.Realization.Finite


