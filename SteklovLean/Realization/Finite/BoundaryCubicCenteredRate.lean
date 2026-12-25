module

public import SteklovLean.Realization.Finite.BoundaryCubicClosedSmooth
public import SteklovLean.Realization.Finite.BoundaryWeightedSquareAllJets
public import SteklovLean.Realization.Finite.NativeFiniteBoundaryQuadratic

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The normal Taylor defect of the literal cubic mode is the actual
 nonnegative sum of exponential defects, with every frequency retained. -/
theorem boundaryDampedCosinePowerSeries_three_normal_defect {h : ℝ} (hh : 0 ≤ h) :
    boundaryDampedCosinePowerSeries 3 h 0-boundaryDampedCosinePowerSeries 3 0 0 +
      h*boundaryDampedSquareSeries 0 0 =
    ∑' k : ℕ, (Real.exp (-(((k+1:ℕ):ℝ))*h)-1+(((k+1:ℕ):ℝ))*h)/
      (((k+1:ℕ):ℝ)^3) := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ := fun k => Real.exp (-(n k)*h)/(n k)^3
  let g : ℕ → ℝ := fun k => 1/(n k)^3
  let s : ℕ → ℝ := fun k => 1/(n k)^2
  have hf : Summable f := by
    simpa [f,n] using boundaryDampedCosinePowerSeries_summable (p := 3) (by norm_num) hh 0
  have hg : Summable g := by
    simpa [g,n] using boundaryDampedCosinePowerSeries_summable (p := 3) (by norm_num) (show (0:ℝ) ≤ 0 by norm_num) 0
  have hs : Summable s := by
    simpa [s,n] using boundaryDampedCosinePowerSeries_summable (p := 2) (by norm_num) (show (0:ℝ) ≤ 0 by norm_num) 0
  have he : (fun k : ℕ => f k-g k+h*s k) =
      (fun k : ℕ => (Real.exp (-(((k+1:ℕ):ℝ))*h)-1+(((k+1:ℕ):ℝ))*h)/(((k+1:ℕ):ℝ)^3)) := by
    funext k
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    dsimp [f,g,s,n]
    field_simp
  rw [← he, (hf.sub hg).tsum_add (hs.mul_left h),hf.tsum_sub hg,tsum_mul_left]
  simp [boundaryDampedCosinePowerSeries,boundaryDampedSquareSeries,f,g,s,n]

/-- The centered normal mode obeys the full quadratic-logarithmic rate. -/
theorem boundaryDampedCosinePowerSeries_three_normal_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      |boundaryDampedCosinePowerSeries 3 h 0-boundaryDampedCosinePowerSeries 3 0 0 +
        h*boundaryDampedSquareSeries 0 0| ≤ C*(1+|Real.log h|)*h^2 := by
  obtain ⟨C,hC,hbound⟩ := boundaryExponentialCubicDefect_quadratic_log
  refine ⟨C,hC,?_⟩
  intro h hh hh1
  rw [boundaryDampedCosinePowerSeries_three_normal_defect hh]
  rw [abs_of_nonneg]
  · exact hbound h hh hh1
  · apply tsum_nonneg
    intro k
    have hd := (exp_neg_linear_defect_bound (show 0 ≤ (((k+1:ℕ):ℝ))*h by positivity)).1
    rw [← neg_mul] at hd
    exact div_nonneg hd (by positivity)

/-- Angular variation of the exact cubic principal mode is dominated by
 the established nonnegative universal cubic correction. -/
theorem boundaryDampedCosinePowerSeries_three_angular_domination {h φ : ℝ} (hh : 0 ≤ h) :
    |boundaryDampedCosinePowerSeries 3 h φ-boundaryDampedCosinePowerSeries 3 h 0| ≤
      2*|boundaryKernelCubicCorrection 1 φ-boundaryKernelCubicCorrection 1 0| := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℝ → ℕ → ℝ := fun t k => Real.exp (-(n k)*h)*Real.cos ((n k)*t)/(n k)^3
  let g : ℝ → ℕ → ℝ := fun t k => ((1:ℝ)^2/((n k)^2*(n k+1)))*Real.cos ((n k)*t)
  have hf (t : ℝ) : Summable (f t) := boundaryDampedCosinePowerSeries_summable (p := 3) (by norm_num) hh t
  have hg (t : ℝ) : Summable (g t) := by
    simpa [g,n] using boundaryKernelCubicCorrection_summable (a := 1) (by norm_num) t
  have hpoint (k : ℕ) : ‖f φ k-f 0 k‖ ≤ 2*(g 0 k-g φ k) := by
    have hn : 1 ≤ n k := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hn0 : 0 < n k := by linarith
    have he : Real.exp (-(n k)*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn0.le) hh)
    have hcoef : 1/(n k)^3 ≤ 2*(1/((n k)^2*(n k+1))) := by
      apply (div_le_iff₀ (by positivity : 0 < (n k)^3)).2
      have heq : 2*(1/((n k)^2*(n k+1)))*(n k)^3 = 2*(n k)/(n k+1) := by field_simp
      rw [heq]
      apply (le_div_iff₀ (by linarith : 0 < n k+1)).2
      linarith
    have hdef : 0 ≤ 1-Real.cos ((n k)*φ) := sub_nonneg.mpr (Real.cos_le_one _)
    have hfexpr : f φ k-f 0 k = -(Real.exp (-(n k)*h)/(n k)^3)*(1-Real.cos ((n k)*φ)) := by
      dsimp [f]
      simp only [mul_zero,Real.cos_zero,mul_one]
      ring
    have hgexpr : g 0 k-g φ k = (1/((n k)^2*(n k+1)))*(1-Real.cos ((n k)*φ)) := by
      dsimp [g]
      simp only [mul_zero,Real.cos_zero,mul_one]
      ring
    rw [hfexpr,hgexpr,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hdef,
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le (pow_nonneg hn0.le _))]
    have hb : Real.exp (-(n k)*h)/(n k)^3 ≤ 2*(1/((n k)^2*(n k+1))) :=
      (div_le_div_of_nonneg_right he (pow_nonneg hn0.le _)).trans hcoef
    nlinarith [mul_le_mul_of_nonneg_right hb hdef]
  have hmajor : Summable (fun k => 2*(g 0 k-g φ k)) := ((hg 0).sub (hg φ)).mul_left 2
  have hbound := tsum_of_norm_bounded hmajor.hasSum hpoint
  have hnon : 0 ≤ boundaryKernelCubicCorrection 1 0-boundaryKernelCubicCorrection 1 φ := by
    unfold boundaryKernelCubicCorrection
    rw [← Summable.tsum_sub (hg 0) (hg φ)]
    apply tsum_nonneg
    intro k
    dsimp [g,n]
    simp only [one_pow,mul_zero,Real.cos_zero,mul_one]
    have hc := Real.cos_le_one (((k+1:ℕ):ℝ)*φ)
    have hp : 0 ≤ 1/((((k+1:ℕ):ℝ)^2)*(((k+1:ℕ):ℝ)+1)) := by positivity
    nlinarith
  rw [Summable.tsum_sub (hf φ) (hf 0),tsum_mul_left,Summable.tsum_sub (hg 0) (hg φ)] at hbound
  change ‖boundaryDampedCosinePowerSeries 3 h φ-boundaryDampedCosinePowerSeries 3 h 0‖ ≤
    2*(boundaryKernelCubicCorrection 1 0-boundaryKernelCubicCorrection 1 φ) at hbound
  rw [Real.norm_eq_abs] at hbound
  have hneg : boundaryKernelCubicCorrection 1 φ-boundaryKernelCubicCorrection 1 0 ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]
  linarith

/-- Uniform quadratic-logarithmic angular variation includes the edge. -/
theorem boundaryDampedCosinePowerSeries_three_angular_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ h φ : ℝ, 0 ≤ h → |φ| ≤ 1 →
      |boundaryDampedCosinePowerSeries 3 h φ-boundaryDampedCosinePowerSeries 3 h 0| ≤
        C*(1+|Real.log φ|)*φ^2 := by
  let C : ℝ := 1000*(1+|Real.log 2|)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro h φ hh hsmall
  by_cases hz : φ = 0
  · simp [hz]
  · have hφp : 0 < |φ| := abs_pos.mpr hz
    have hb := (boundaryDampedCosinePowerSeries_three_angular_domination (h := h) (φ := φ) hh).trans
      (mul_le_mul_of_nonneg_left (boundaryKernelCubic_one_quadratic_log hφp hsmall) (by norm_num : (0:ℝ) ≤ 2))
    have hlog : Real.log (2/|φ|) ≤ |Real.log 2|+|Real.log φ| := by
      rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) hφp.ne',Real.log_abs]
      exact (abs_sub (Real.log 2) (Real.log φ)).trans' (le_abs_self _)
    have hlog0 := abs_nonneg (Real.log φ)
    have hlog2 := abs_nonneg (Real.log 2)
    have hscale : 2*(φ^2/4 + 2*((3*φ^2/2)*(1+Real.log (2/|φ|)) + 6*φ^2)) ≤
        C*(1+|Real.log φ|)*φ^2 := by
      dsimp [C]
      nlinarith [mul_nonneg (sq_nonneg φ) (sub_nonneg.mpr hlog),
        mul_nonneg (sq_nonneg φ) hlog0,mul_nonneg (sq_nonneg φ) hlog2,
        mul_nonneg (sq_nonneg φ) (mul_nonneg hlog0 hlog2)]
    exact hb.trans hscale

/-- The centered actual cubic principal series has the full quadratic-log
 rate throughout the closed native half-disk. -/
theorem boundaryDampedCosinePowerSeries_three_centered_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ × ℝ, 0 ≤ q.1 → ‖q‖ ≤ 1 →
      |boundaryDampedCosinePowerSeries 3 q.1 q.2-boundaryDampedCosinePowerSeries 3 0 0 +
        q.1*boundaryDampedSquareSeries 0 0| ≤ C*(1+|Real.log ‖q‖|)*‖q‖^2 := by
  obtain ⟨A,hA,hangle⟩ := boundaryDampedCosinePowerSeries_three_angular_quadratic_log
  obtain ⟨B,hB,hradial⟩ := boundaryDampedCosinePowerSeries_three_normal_quadratic_log
  refine ⟨2*(A+B),by positivity,?_⟩
  intro q hside hq
  have h1 : q.1 ≤ ‖q‖ := by
    have hh := norm_fst_le q
    rw [Real.norm_eq_abs,abs_of_nonneg hside] at hh
    exact hh
  have h2 : |q.2| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le q
  have hhr := quadratic_log_coordinate_le hside h1 hq
  have hφr := quadratic_log_coordinate_le (abs_nonneg q.2) h2 hq
  rw [Real.log_abs,sq_abs] at hφr
  have ha := hangle q.1 q.2 hside (h2.trans hq)
  have hb := hradial q.1 hside (h1.trans hq)
  have ht := abs_add_le (boundaryDampedCosinePowerSeries 3 q.1 q.2-boundaryDampedCosinePowerSeries 3 q.1 0)
    (boundaryDampedCosinePowerSeries 3 q.1 0-boundaryDampedCosinePowerSeries 3 0 0 + q.1*boundaryDampedSquareSeries 0 0)
  have hid : boundaryDampedCosinePowerSeries 3 q.1 q.2-boundaryDampedCosinePowerSeries 3 0 0 +
      q.1*boundaryDampedSquareSeries 0 0 =
      (boundaryDampedCosinePowerSeries 3 q.1 q.2-boundaryDampedCosinePowerSeries 3 q.1 0) +
      (boundaryDampedCosinePowerSeries 3 q.1 0-boundaryDampedCosinePowerSeries 3 0 0 + q.1*boundaryDampedSquareSeries 0 0) := by ring
  rw [hid]
  nlinarith [mul_le_mul_of_nonneg_left hhr hB.le,mul_le_mul_of_nonneg_left hφr hA.le]

/-- The coefficient subtracted in the centered cubic expansion is its
 genuine first one-sided Frechet derivative at the pole. -/
theorem boundaryDampedCosinePowerSeries_three_center_hasFDerivWithinAt :
    HasFDerivWithinAt (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2)
      (-boundaryDampedSquareSeries 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ)
      {q : ℝ × ℝ | 0 ≤ q.1} 0 := by
  obtain ⟨C,hC,hbound⟩ := boundaryDampedCosinePowerSeries_three_centered_quadratic_log
  have hO : (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2-
      boundaryDampedCosinePowerSeries 3 0 0-(-boundaryDampedSquareSeries 0 0)*q.1-(0:ℝ)*q.2)
      =O[𝓝[{q : ℝ × ℝ | 0 ≤ q.1}] (0,0)] (fun q => (1+|Real.log ‖q‖|)*‖q‖^2) := by
    apply Asymptotics.IsBigO.of_bound C
    have hsmall : ∀ᶠ q : ℝ × ℝ in 𝓝 (0:ℝ × ℝ), ‖q‖ ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1)] with q hq
      simpa [Metric.mem_closedBall,dist_zero_right] using hq
    filter_upwards [self_mem_nhdsWithin,hsmall.filter_mono nhdsWithin_le_nhds] with q hq hq1
    have hh := hbound q hq hq1
    have hp : 0 ≤ (1+|Real.log ‖q‖|)*‖q‖^2 := by positivity
    simpa [Real.norm_eq_abs,abs_of_nonneg hp,sub_neg_eq_add,
      abs_of_nonneg (show 0 ≤ 1+|Real.log ‖q‖| by positivity),mul_comm,mul_left_comm,mul_assoc] using hh
  have h := halfChart_hasFDerivWithinAt_of_quadratic_log hO
  simpa using h

/-- The sine gradient is controlled by the actual square-series damping
 increment, uniformly over nonnegative height. -/
theorem boundaryDampedCubicAngular_le_square_increment {h φ : ℝ} (hh : 0 ≤ h) :
    |boundaryDampedCubicAngular h φ| ≤
      3*(boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries |φ| 0) := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ := fun k => -Real.exp (-(n k)*h)*Real.sin ((n k)*φ)/(n k)^2
  let g : ℕ → ℝ := fun k => (1-Real.exp (-(n k)*|φ|))/(n k)^2
  have hn (k : ℕ) : 0 < n k := by dsimp [n]; positivity
  have hf : Summable f := boundaryDampedCubicAngular_summable hh φ
  have hs0 := boundaryDampedCosinePowerSeries_summable (p := 2) (by norm_num) (show (0:ℝ) ≤ 0 by norm_num) 0
  have hsφ := boundaryDampedCosinePowerSeries_summable (p := 2) (by norm_num) (abs_nonneg φ) 0
  have hg : Summable g := by
    convert hs0.sub hsφ using 1
    funext k
    dsimp [g,n]
    simp only [mul_zero,Real.exp_zero,Real.cos_zero,one_mul]
    ring
  have hpoint (k : ℕ) : ‖f k‖ ≤ 3*g k := by
    have he : Real.exp (-(n k)*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hn k).le) hh)
    have harg : |(n k)*φ| = (n k)*|φ| := by rw [abs_mul,abs_of_pos (hn k)]
    have hs : |Real.sin ((n k)*φ)| ≤ min ((n k)*|φ|) 2 := by
      apply le_min
      · simpa only [harg] using (Real.abs_sin_le_abs (x := (n k)*φ))
      · linarith [Real.abs_sin_le_one ((n k)*φ)]
    have hm := min_two_le_three_exp_damping (mul_nonneg (hn k).le (abs_nonneg φ))
    rw [← neg_mul] at hm
    have hsin : |Real.sin ((n k)*φ)| ≤ 3*(1-Real.exp (-(n k)*|φ|)) := hs.trans hm
    change |-Real.exp (-(n k)*h)*Real.sin ((n k)*φ)/(n k)^2| ≤ 3*((1-Real.exp (-(n k)*|φ|))/(n k)^2)
    rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos (sq_pos_of_pos (hn k))]
    have hprod : Real.exp (-(n k)*h)*|Real.sin ((n k)*φ)| ≤ 3*(1-Real.exp (-(n k)*|φ|)) :=
      (mul_le_of_le_one_left (abs_nonneg _) he).trans hsin
    exact (div_le_div_of_nonneg_right hprod (sq_nonneg _)).trans (by ring_nf; rfl)
  have hmajor : Summable (fun k => 3*g k) := hg.mul_left 3
  have hb := tsum_of_norm_bounded hmajor.hasSum hpoint
  have hgsum : (∑' k, g k) = boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries |φ| 0 := by
    rw [← boundaryDampedCosinePowerSeries_two,← boundaryDampedCosinePowerSeries_two]
    change (∑' k, g k) = (∑' k, Real.exp (-(((k+1:ℕ):ℝ))*0)*Real.cos (((k+1:ℕ):ℝ)*0)/(((k+1:ℕ):ℝ)^2)) -
      (∑' k, Real.exp (-(((k+1:ℕ):ℝ))*|φ|)*Real.cos (((k+1:ℕ):ℝ)*0)/(((k+1:ℕ):ℝ)^2))
    rw [← hs0.tsum_sub hsφ]
    congr 1
    funext k
    dsimp [g,n]
    simp only [mul_zero,Real.exp_zero,Real.cos_zero,one_mul]
    ring
  rw [tsum_mul_left,hgsum,Real.norm_eq_abs] at hb
  exact hb

/-- Sharp logarithmic modulus for the actual angular derivative. -/
theorem boundaryDampedCubicAngular_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ h φ : ℝ, 0 ≤ h → |φ| ≤ 1 →
      |boundaryDampedCubicAngular h φ| ≤ C * |φ| *(1+|Real.log (|φ|)|) := by
  obtain ⟨C,hC,hinc⟩ := boundaryDampedSquareSeries_radial_increment_log
  refine ⟨3*C,by positivity,?_⟩
  intro h φ hh hφ
  have hb := boundaryDampedCubicAngular_le_square_increment (φ := φ) hh
  have hc := hinc |φ| (abs_nonneg φ) hφ
  nlinarith

/-- The linear logarithmic weight is monotone with the radius below one. -/
theorem linear_log_coordinate_le {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr1 : r ≤ 1) :
    x*(1+|Real.log x|) ≤ r*(1+|Real.log r|) := by
  by_cases hx0 : x = 0
  · have hr0 : 0 ≤ r := by linarith
    simp [hx0]
    positivity
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hr : 0 < r := hp.trans_le hxr
    have hlx : Real.log x ≤ 0 := Real.log_nonpos hp.le (hxr.trans hr1)
    have hlr : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr hp)
    rw [Real.log_div hr.ne' hp.ne'] at hlog
    rw [abs_of_nonpos hlx,abs_of_nonpos hlr]
    have hmul := mul_le_mul_of_nonneg_left hlog hx
    have he : x*(r/x-1) = r-x := by field_simp
    rw [he] at hmul
    nlinarith [mul_nonneg (neg_nonneg.mpr hlr) (sub_nonneg.mpr hxr)]

/-- The complete closed-side first jet is exactly the continuous extension
 of the genuine open gradient, even at the pole itself. -/
theorem boundaryDampedCosinePowerSeries_three_closed_hasFDerivWithinAt
    (q : ℝ × ℝ) (hq : 0 ≤ q.1) :
    HasFDerivWithinAt (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 x.1 x.2)
      (-boundaryDampedSquareSeries q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        boundaryDampedCubicAngular q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      {x : ℝ × ℝ | 0 ≤ x.1} q := by
  let U : Set (ℝ × ℝ) := {x | 0 < x.1}
  let H : Set (ℝ × ℝ) := {x | 0 ≤ x.1}
  let F : ℝ × ℝ → ℝ := fun x => boundaryDampedCosinePowerSeries 3 x.1 x.2
  let G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun x =>
    -boundaryDampedSquareSeries x.1 x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      boundaryDampedCubicAngular x.1 x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hUH : U ⊆ H := fun x hx => (show 0 < x.1 from hx).le
  have hcl : closure U = H := nativeOpenHalfPlane_closure
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hUconv : Convex ℝ U := by
    have he : U = (Ioi (0:ℝ)).prod (univ : Set ℝ) := by
      ext p
      change (0 < p.1) ↔ (0 < p.1 ∧ True)
      simp
    rw [he]
    exact (convex_Ioi _).prod convex_univ
  have hF : ContinuousOn F H := by
    intro p hp
    exact boundaryDampedCosinePowerSeries_continuousWithinAt (p := 3) (by norm_num) hp
  have hSQ : ContinuousOn (fun p : ℝ × ℝ => boundaryDampedSquareSeries p.1 p.2) H := by
    intro p hp
    exact boundaryDampedSquareSeries_continuousWithinAt hp
  have hG : ContinuousOn G H :=
    (hSQ.neg.smul continuousOn_const).add (boundaryDampedCubicAngular_continuousOn_closed.smul continuousOn_const)
  have hdiff : DifferentiableOn ℝ F U := by
    intro p hp
    exact (boundaryDampedCosinePowerSeries_three_joint_hasFDerivAt hp).differentiableAt.differentiableWithinAt
  have he : fderiv ℝ F =ᶠ[𝓝[U] q] G := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (boundaryDampedCosinePowerSeries_three_joint_hasFDerivAt hp).fderiv
  have hlim : Tendsto (fun p => fderiv ℝ F p) (𝓝[U] q) (𝓝 (G q)) := by
    exact ((hG q hq).tendsto.mono_left (nhdsWithin_mono q hUH)).congr' he.symm
  have hfcont : ∀ p ∈ closure U, ContinuousWithinAt F U p := by
    intro p hp
    rw [hcl] at hp
    exact (hF p hp).mono hUH
  have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hUconv hUopen hfcont hlim
  simpa [hcl,F,G,H] using hh

/-- The actual one-sided gradient of the cubic principal mode differs
 from its true pole gradient by O(r(1+|log r|)) uniformly to the edge. -/
theorem boundaryDampedCosinePowerSeries_three_centered_closed_gradient_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 ≤ q.1 →
      ‖fderivWithin ℝ (fun z : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 z.1 z.2)
          {z | 0 ≤ z.1} q -
        (-boundaryDampedSquareSeries 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤
        C*‖q‖*(1+|Real.log ‖q‖|) := by
  obtain ⟨A,hA,hSq⟩ := boundaryDampedSquareSeries_centered_native_log_bound
  obtain ⟨B,hB,hAng⟩ := boundaryDampedCubicAngular_log_bound
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hSq,Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1)] with q hSq' hq hside
  have hq1 : ‖q‖ ≤ 1 := by
    have hh : ‖q‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hq
    exact hh.le
  have hφ : |q.2| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le q
  have hlog := linear_log_coordinate_le (abs_nonneg q.2) hφ hq1
  have ha := hAng q.1 q.2 hside (hφ.trans hq1)
  have hs := hSq' hside
  have hAng' : |boundaryDampedCubicAngular q.1 q.2| ≤ B*‖q‖*(1+|Real.log ‖q‖|) := by
    have hm := mul_le_mul_of_nonneg_left hlog hB.le
    nlinarith
  have hd := (boundaryDampedCosinePowerSeries_three_closed_hasFDerivWithinAt q hside).fderivWithin (hH q hside)
  rw [hd]
  have he : (-boundaryDampedSquareSeries q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      boundaryDampedCubicAngular q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) -
      (-boundaryDampedSquareSeries 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ) =
      (-(boundaryDampedSquareSeries q.1 q.2-boundaryDampedSquareSeries 0 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      boundaryDampedCubicAngular q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    module
  rw [he]
  calc
    _ ≤ ‖(-(boundaryDampedSquareSeries q.1 q.2-boundaryDampedSquareSeries 0 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
        ‖boundaryDampedCubicAngular q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
    _ ≤ |boundaryDampedSquareSeries q.1 q.2-boundaryDampedSquareSeries 0 0| +
        |boundaryDampedCubicAngular q.1 q.2| := by
      simp only [norm_smul,Real.norm_eq_abs,abs_neg]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
        (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
    _ ≤ _ := by nlinarith


end SteklovLean.Realization.Finite
