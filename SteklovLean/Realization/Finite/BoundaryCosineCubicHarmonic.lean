module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import SteklovLean.Realization.Finite.BoundaryCosinePowerRecurrence
public import SteklovLean.Realization.Finite.BoundarySquareAngularDerivative

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- The actual angular derivative of the inverse-cubic principal series,
 including the closed edge, is its absolutely convergent sine series. -/
theorem boundaryDampedCosinePowerSeries_three_angular_hasDerivAt {h : ℝ}
    (hh : 0 ≤ h) (φ : ℝ) :
    HasDerivAt (boundaryDampedCosinePowerSeries 3 h)
      (∑' k : ℕ, -Real.exp (-(((k+1:ℕ):ℝ))*h) *
        Real.sin (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)) φ := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ → ℝ := fun k t => Real.exp (-(n k)*h)*Real.cos ((n k)*t)/(n k)^3
  let g : ℕ → ℝ → ℝ := fun k t => -Real.exp (-(n k)*h)*Real.sin ((n k)*t)/(n k)^2
  let u : ℕ → ℝ := fun k => 1/(n k)^2
  have hu : Summable u := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hd (k : ℕ) (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : HasDerivAt (f k) (g k t) t := by
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    have hi := ((hasDerivAt_id t).const_mul (n k)).cos
    have hs := (hi.const_mul (Real.exp (-(n k)*h))).div_const ((n k)^3)
    convert hs using 1 <;> simp only [f,g,id_eq] <;> try rfl
    field_simp
  have hb (k : ℕ) (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : ‖g k t‖ ≤ u k := by
    have hn : 0 < n k := by dsimp [n]; positivity
    have he : Real.exp (-(n k)*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
    change |-Real.exp (-(n k)*h)*Real.sin ((n k)*t)/(n k)^2| ≤ 1/(n k)^2
    rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos (sq_pos_of_pos hn)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hs := Real.abs_sin_le_one ((n k)*t)
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.sin ((n k)*t)))]
  have hsum : Summable (fun k => f k φ) :=
    boundaryDampedCosinePowerSeries_summable (p := 3) (by norm_num) hh φ
  have hs := hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ hd hb
    (mem_univ φ) hsum (mem_univ φ)
  exact hs

/-- The second angular derivative of the genuine cubic principal series
 is the damped logarithm, with absolute summation for positive height. -/
theorem boundaryDampedCosinePowerSeries_three_angular_second {h : ℝ}
    (hh : 0 < h) (φ : ℝ) :
    HasDerivAt (deriv (boundaryDampedCosinePowerSeries 3 h)) (dampedLogKernel h φ) φ := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ → ℝ := fun k t => -Real.exp (-(n k)*h)*Real.sin ((n k)*t)/(n k)^2
  let g : ℕ → ℝ → ℝ := fun k t => -Real.exp (-(n k)*h)*Real.cos ((n k)*t)/(n k)
  let u : ℕ → ℝ := fun k => Real.exp (-h*(n k))
  have hu : Summable u := by
    have hs := (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hh)).comp_injective Nat.succ_injective
    have he : (fun k : ℕ => Real.exp (((k+1:ℕ):ℝ)*(-h))) = u := by
      funext k
      dsimp [u,n]
      congr 1
      ring
    simpa only [Function.comp_def,he] using hs
  have hd (k : ℕ) (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : HasDerivAt (f k) (g k t) t := by
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    have hi := ((hasDerivAt_id t).const_mul (n k)).sin
    have hs := (hi.const_mul (-Real.exp (-(n k)*h))).div_const ((n k)^2)
    convert hs using 1 <;> simp only [f,g,id_eq] <;> try rfl
    field_simp
  have hb (k : ℕ) (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : ‖g k t‖ ≤ u k := by
    have hn : 1 ≤ n k := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hn0 : 0 < n k := by linarith
    change |-Real.exp (-(n k)*h)*Real.cos ((n k)*t)/(n k)| ≤ Real.exp (-h*(n k))
    rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos hn0]
    calc
      _ ≤ Real.exp (-(n k)*h)/(n k) := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)) hn0.le
      _ ≤ Real.exp (-(n k)*h) := div_le_self (Real.exp_pos _).le hn
      _ = _ := by congr 1; ring
  have hf : Summable (fun k => f k φ) := by
    have hs : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^2)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    apply hs.of_norm_bounded
    intro k
    have hn : 0 < n k := by dsimp [n]; positivity
    have he : Real.exp (-(n k)*h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    change |-Real.exp (-(n k)*h)*Real.sin ((n k)*φ)/(n k)^2| ≤ 1/(n k)^2
    rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos (sq_pos_of_pos hn)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hs := Real.abs_sin_le_one ((n k)*φ)
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.sin ((n k)*φ)))]
  have hd' := hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ hd hb
    (mem_univ φ) hf (mem_univ φ)
  have heq : deriv (boundaryDampedCosinePowerSeries 3 h) = fun t => ∑' k, f k t := by
    funext t
    exact (boundaryDampedCosinePowerSeries_three_angular_hasDerivAt hh.le t).deriv
  have hg : (∑' k, g k φ) = dampedLogKernel h φ := by
    exact (hasSum_dampedCosine_log hh φ).tsum_eq
  rw [← heq,hg] at hd'
  exact hd'

/-- The whole genuine Frechet derivative of the radial derivative has
 the explicit real and imaginary logarithmic components. -/
theorem boundaryDampedCosinePowerSeries_three_radial_gradient {h φ : ℝ} (hh : 0 < h) :
    HasFDerivAt (fun q : ℝ × ℝ => deriv
      (fun t => boundaryDampedCosinePowerSeries 3 t q.2) q.1)
      (-(dampedLogKernel h φ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Complex.arg (1-(Real.exp (-h):ℂ)*Complex.exp ((φ:ℂ)*Complex.I)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) (h,φ) := by
  have he : (fun q : ℝ × ℝ => deriv
      (fun t => boundaryDampedCosinePowerSeries 3 t q.2) q.1) =ᶠ[𝓝 (h,φ)]
      (fun q => -boundaryDampedSquareSeries q.1 q.2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hh] with q hq
    exact (boundaryDampedCosinePowerSeries_three_radial_second hq q.2).1.deriv
  exact ((boundaryDampedSquareSeries_joint_hasFDerivAt hh).neg).congr_of_eventuallyEq he


end SteklovLean.Realization.Finite
