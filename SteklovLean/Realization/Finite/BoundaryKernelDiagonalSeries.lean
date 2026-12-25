module

public import SteklovLean.Realization.Finite.BoundaryLogCurvature
public import SteklovLean.Realization.Finite.LogarithmicPoleRegularPart

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Finset MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Literal coefficient of the difference between the ORIGINAL shifted
kernel and K_0, with natural frequency k+1. -/
def boundaryKernelDiagonalTerm (a theta : ℝ) (k : ℕ) : ℝ :=
  a * Real.cos (((k + 1 : ℕ) : ℝ) * theta) /
    (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + a))

/-- The actual shifted denominator has a uniform positive multiple of n
as lower bound, for every frequency, including one. -/
theorem boundaryKernelDiagonal_denominator_lower {a : ℝ} (ha : -1 < a) (k : ℕ) :
    0 < min 1 (1 + a) ∧
      min 1 (1 + a) * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + a := by
  have hn : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  refine ⟨lt_min (by norm_num) (by linarith), ?_⟩
  by_cases ha0 : 0 ≤ a
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (1 + a)) (by linarith : 0 ≤ ((k + 1 : ℕ) : ℝ))]
  · have han : a * ((k + 1 : ℕ) : ℝ) ≤ a := by
      simpa using mul_le_mul_of_nonpos_left hn (le_of_not_ge ha0)
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (1 + a)) (by linarith : 0 ≤ ((k + 1 : ℕ) : ℝ))]

/-- A proved summable 1/n^2 majorant, UNIFORM in the original angle. -/
theorem boundaryKernelDiagonalTerm_norm_bound {a : ℝ} (ha : -1 < a) (theta : ℝ) (k : ℕ) :
    ‖boundaryKernelDiagonalTerm a theta k‖ ≤
      (|a| / min 1 (1 + a)) * (1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
  let n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hna : 0 < n + a := by have hk := Nat.cast_nonneg (α := ℝ) k; dsimp [n]; push_cast; linarith
  obtain ⟨hm,hl⟩ := boundaryKernelDiagonal_denominator_lower ha k
  have hden : min 1 (1 + a) * n ^ 2 ≤ n * (n + a) := by
    change min 1 (1 + a) * n ≤ n + a at hl
    nlinarith [mul_le_mul_of_nonneg_left hl hn.le]
  have hpos : 0 < min 1 (1 + a) * n ^ 2 := mul_pos hm (sq_pos_of_pos hn)
  calc
    ‖boundaryKernelDiagonalTerm a theta k‖ = |a| * |Real.cos (n * theta)| / (n * (n + a)) := by
      simp only [boundaryKernelDiagonalTerm, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hn, abs_of_pos hna, n]
    _ ≤ |a| / (n * (n + a)) := by
      exact div_le_div_of_nonneg_right (by nlinarith [Real.abs_cos_le_one (n * theta), abs_nonneg a]) (mul_pos hn hna).le
    _ ≤ |a| / (min 1 (1 + a) * n ^ 2) :=
      div_le_div_of_nonneg_left (abs_nonneg a) hpos hden
    _ = _ := by dsimp [n]; field_simp

/-- Absolute summability of the actual Fourier coefficient difference for
EVERY a>-1, including negative a. -/
theorem boundaryKernelDiagonalTerm_summable {a : ℝ} (ha : -1 < a) (theta : ℝ) :
    Summable (boundaryKernelDiagonalTerm a theta) := by
  have hs : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  exact (hs.mul_left (|a| / min 1 (1 + a))).of_norm_bounded
    (boundaryKernelDiagonalTerm_norm_bound ha theta)

/-- The absolutely convergent regular correction to the original kernel;
its equality to K_a-K_0 away from the pole is proved below. -/
def boundaryKernelRegularCorrection (a theta : ℝ) : ℝ :=
  ∑' k : ℕ, boundaryKernelDiagonalTerm a theta k

/-- The ACTUAL correction extends continuously through the angular pole. -/
theorem boundaryKernelRegularCorrection_continuous {a : ℝ} (ha : -1 < a) :
    Continuous (boundaryKernelRegularCorrection a) := by
  have hs : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply continuous_tsum (u := fun k : ℕ => (|a| / min 1 (1 + a)) * (1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))))
  · intro k
    unfold boundaryKernelDiagonalTerm
    fun_prop
  · exact hs.mul_left _
  · exact fun k theta => boundaryKernelDiagonalTerm_norm_bound ha theta k

/-- Equality with the difference of the ORIGINAL conditional kernels.
Only the coefficient DIFFERENCE is summed absolutely; conditional Fourier
kernels are kept in their source natural order. -/
theorem boundaryShiftKernel_sub_zero_eq_regular {a theta : ℝ} (ha : -1 < a)
    (hphase : Complex.exp ((theta : ℂ) * Complex.I) ≠ 1) :
    boundaryShiftKernel a theta - boundaryShiftKernel 0 theta = boundaryKernelRegularCorrection a theta := by
  have hs := (boundaryShiftKernel_hasSum ha hphase).sub
    (boundaryShiftKernel_hasSum (by norm_num : (-1 : ℝ) < 0) hphase)
  change Tendsto (fun J : Finset ℕ => ∑ k ∈ J,
    (-Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + a) -
      -Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + 0)))
    (SummationFilter.conditional ℕ).filter
    (𝓝 (boundaryShiftKernel a theta - boundaryShiftKernel 0 theta)) at hs
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hs
  have he : (fun N : ℕ => ∑ k ∈ range N,
    (-Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + a) -
      -Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + 0))) =
      (fun N : ℕ => ∑ k ∈ range N, boundaryKernelDiagonalTerm a theta k) := by
    funext N
    apply Finset.sum_congr rfl
    intro k _
    have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hna : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + a := by
      have hk := Nat.cast_nonneg (α := ℝ) k
      push_cast
      linarith
    unfold boundaryKernelDiagonalTerm
    field_simp
    ring
  simp only [Function.comp_def] at hs
  rw [he] at hs
  exact tendsto_nhds_unique hs (boundaryKernelDiagonalTerm_summable ha theta).hasSum.tendsto_sum_nat

/-- Actual regular diagonal after subtracting the ORIGINAL zero-index
logarithmic singular kernel, obtained by a genuine limit at the pole. -/
theorem boundaryShiftKernel_regular_diagonal_limit {a : ℝ} (ha : -1 < a) :
    Tendsto (fun theta : ℝ => boundaryShiftKernel a theta - boundaryShiftKernel 0 theta)
      (𝓝[>] (0 : ℝ)) (𝓝 (boundaryKernelRegularCorrection a 0)) := by
  have hh := ((boundaryKernelRegularCorrection_continuous ha).continuousAt (x := 0)).tendsto
  have hlim : Tendsto (boundaryKernelRegularCorrection a) (𝓝[>] (0 : ℝ))
      (𝓝 (boundaryKernelRegularCorrection a 0)) := hh.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 2 * Real.pi by positivity)).filter_mono nhdsWithin_le_nhds] with theta ht ht2
  exact (boundaryShiftKernel_sub_zero_eq_regular ha (boundary_phase_ne_one ht ht2)).symm

/-- The ORIGINAL zero-index logarithm has zero regular diagonal with
respect to the actual angular coordinate distance |theta|. -/
theorem boundaryShiftKernel_zero_log_diagonal_limit :
    Tendsto (fun theta : ℝ => boundaryShiftKernel 0 theta - Real.log |theta|)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hm : Continuous (fun theta : ℝ => (theta : ℂ) * Complex.I) := by fun_prop
  have hh : Tendsto (fun theta : ℝ => exponentialLogCorrection ((theta : ℂ) * Complex.I))
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hz : Tendsto (fun theta : ℝ => (theta : ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using (hm.continuousAt (x := 0)).tendsto
    simpa only [exponentialLogCorrection_zero, Function.comp_def] using exponentialLogCorrection_continuousAt_zero.tendsto.comp hz
  have hright : Tendsto (fun theta : ℝ => exponentialLogCorrection ((theta : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := hh.mono_left nhdsWithin_le_nhds
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 2 * Real.pi by positivity)).filter_mono nhdsWithin_le_nhds] with theta ht ht2
  have hphase := boundary_phase_ne_one ht ht2
  have hz : (theta : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have hd : dslope Complex.exp 0 ((theta : ℂ) * Complex.I) ≠ 0 := by
    intro he
    have hf := sub_smul_dslope Complex.exp 0 ((theta : ℂ) * Complex.I)
    have heq : Complex.exp ((theta : ℂ) * Complex.I) = 1 := by
      have hf0 : (0 : ℂ) = Complex.exp ((theta : ℂ) * Complex.I) - 1 := by
        simpa only [he, smul_zero, Complex.exp_zero] using hf
      exact sub_eq_zero.mp hf0.symm
    exact hphase heq
  have he := exponentialLogCorrection_eq_log_difference hz hd
  have hn : ‖(theta : ℂ) * Complex.I‖ = |theta| := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hn] at he
  rw [boundaryShiftKernel_zero hphase]
  exact he.symm

theorem boundaryShiftKernel_log_diagonal_limit_right {a : ℝ} (ha : -1 < a) :
    Tendsto (fun theta : ℝ => boundaryShiftKernel a theta - Real.log |theta|)
      (𝓝[>] (0 : ℝ)) (𝓝 (boundaryKernelRegularCorrection a 0)) := by
  have hh := (boundaryShiftKernel_regular_diagonal_limit ha).add boundaryShiftKernel_zero_log_diagonal_limit
  simpa only [sub_add_sub_cancel, add_zero] using hh

/-- Evenness of the ORIGINAL conditional kernel, proved on its literal
summands, transfers the one-sided regular value to the full punctured limit. -/
theorem boundaryShiftKernel_abs (a theta : ℝ) :
    boundaryShiftKernel a |theta| = boundaryShiftKernel a theta := by
  rcases le_or_gt 0 theta with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht]
    unfold boundaryShiftKernel
    apply tsum_congr
    intro k
    simp only [mul_neg, Real.cos_neg]

/-- The ACTUAL two-sided punctured regular diagonal of the ORIGINAL K_a,
with the source logarithmic coordinate singularity genuinely subtracted.
Its value is an absolutely convergent original coefficient-difference series. -/
theorem boundaryShiftKernel_log_diagonal_limit {a : ℝ} (ha : -1 < a) :
    Tendsto (fun theta : ℝ => boundaryShiftKernel a theta - Real.log |theta|)
      (𝓝[≠] (0 : ℝ)) (𝓝 (boundaryKernelRegularCorrection a 0)) := by
  have habs : Tendsto (abs : ℝ → ℝ) (𝓝[≠] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hh : Tendsto (abs : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with theta ht
      exact abs_pos.mpr ht
  have hh := (boundaryShiftKernel_log_diagonal_limit_right ha).comp habs
  simpa only [Function.comp_def, boundaryShiftKernel_abs, abs_abs] using hh

end SteklovLean.Realization.Finite


