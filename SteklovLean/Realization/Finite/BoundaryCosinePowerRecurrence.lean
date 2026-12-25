module

public import SteklovLean.Realization.Finite.BoundaryCubicFourthMode
public import SteklovLean.Realization.Finite.BoundaryDampedSquareIntegral

@[expose] public section

noncomputable section
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- On the closed native half-plane, inverse-square power modes are exactly
 the universal square series already used in the boundary-pole expansion. -/
theorem boundaryDampedCosinePowerSeries_two (h φ : ℝ) :
    boundaryDampedCosinePowerSeries 2 h φ = boundaryDampedSquareSeries h φ := by
  rfl

/-- The entire family of inverse-power cosine sums is continuous up to
 the physical edge, including the marked point. -/
theorem boundaryDampedCosinePowerSeries_continuousWithinAt {p : ℕ} (hp : 2 ≤ p)
    {h φ : ℝ} (hh : 0 ≤ h) :
    ContinuousWithinAt (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries p q.1 q.2)
      {q : ℝ × ℝ | 0 ≤ q.1} (h,φ) := by
  have hu : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^p)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  have ht := tendsto_tsum_of_dominated_convergence
    (𝓕 := 𝓝[{q : ℝ × ℝ | 0 ≤ q.1}] (h,φ))
    (f := fun q : ℝ × ℝ => fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*q.1) *
      Real.cos (((k+1:ℕ):ℝ)*q.2) / (((k+1:ℕ):ℝ)^p))
    (g := fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h) *
      Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^p)) hu
    (fun k => by
      have hc : Continuous (fun q : ℝ × ℝ => Real.exp (-(((k+1:ℕ):ℝ))*q.1) *
          Real.cos (((k+1:ℕ):ℝ)*q.2) / (((k+1:ℕ):ℝ)^p)) := by fun_prop
      exact (hc.tendsto (h,φ)).mono_left nhdsWithin_le_nhds)
    (by
      filter_upwards [self_mem_nhdsWithin] with q hq k
      have hq' : 0 ≤ q.1 := hq
      have hn : 0 < (((k+1:ℕ):ℝ)) := by positivity
      have he : Real.exp (-(((k+1:ℕ):ℝ))*q.1) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hq')
      simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (pow_nonneg hn.le _)]
      apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
      have hc := Real.abs_cos_le_one (((k+1:ℕ):ℝ)*q.2)
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.cos (((k+1:ℕ):ℝ)*q.2)))])
  exact ht

/-- Differentiating a principal inverse-power mode in the normal direction
 produces the previous mode. The full absolutely convergent series is
 retained, including frequency one. -/
theorem boundaryDampedCosinePowerSeries_hasDerivAt_radial {p : ℕ} (hp : 2 ≤ p)
    {h : ℝ} (hh : 0 < h) (φ : ℝ) :
    HasDerivAt (fun t => boundaryDampedCosinePowerSeries (p+1) t φ)
      (-boundaryDampedCosinePowerSeries p h φ) h := by
  let f : ℕ → ℝ → ℝ := fun k t => Real.exp (-(((k+1:ℕ):ℝ))*t) *
    Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^(p+1))
  let f' : ℕ → ℝ → ℝ := fun k t => -(Real.exp (-(((k+1:ℕ):ℝ))*t) *
    Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^p))
  let u : ℕ → ℝ := fun k => 1/(((k+1:ℕ):ℝ)^p)
  have hu : Summable u :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  have hder (k : ℕ) (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : HasDerivAt (f k) (f' k t) t := by
    let n : ℝ := ((k+1:ℕ):ℝ)
    have hn : n ≠ 0 := by dsimp [n]; positivity
    have he := ((hasDerivAt_id t).const_mul (-n)).exp
    have hd := (he.mul_const (Real.cos (n*φ))).div_const (n^(p+1))
    convert hd using 1 <;> simp [f,f',n,pow_succ] <;> field_simp <;> ring
  have hbound (k : ℕ) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : ‖f' k t‖ ≤ u k := by
    have hn : 0 < (((k+1:ℕ):ℝ)) := by positivity
    have he : Real.exp (-(((k+1:ℕ):ℝ))*t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) (le_of_lt ht))
    change |-(Real.exp (-(((k+1:ℕ):ℝ))*t) * Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^p))| ≤ _
    rw [abs_neg,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (pow_pos hn _)]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
    have hc := Real.abs_cos_le_one (((k+1:ℕ):ℝ)*φ)
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.cos (((k+1:ℕ):ℝ)*φ)))]
  have hsum : Summable (fun k => f k h) :=
    boundaryDampedCosinePowerSeries_summable (by omega) hh.le φ
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi (0:ℝ)).isPreconnected
    (g := f) (g' := f') hder hbound hh hsum hh
  have hs : (∑' k, f' k h) = -boundaryDampedCosinePowerSeries p h φ := by
    simp only [f',tsum_neg,boundaryDampedCosinePowerSeries]
  rw [hs] at hd
  exact hd


/-- The leading inverse-cubic principal series is an actual second
 radial antiderivative of the damped logarithm. -/
theorem boundaryDampedCosinePowerSeries_three_radial_second {h : ℝ} (hh : 0 < h)
    (φ : ℝ) :
    HasDerivAt (fun t => boundaryDampedCosinePowerSeries 3 t φ)
      (-boundaryDampedSquareSeries h φ) h ∧
    HasDerivAt (fun t => -boundaryDampedSquareSeries t φ) (-dampedLogKernel h φ) h := by
  constructor
  · simpa only [boundaryDampedCosinePowerSeries_two] using
      (boundaryDampedCosinePowerSeries_hasDerivAt_radial (p := 2) (by norm_num) hh φ)
  · exact (boundaryDampedSquareSeries_hasDerivAt_radial hh φ).neg


end SteklovLean.Realization.Finite
