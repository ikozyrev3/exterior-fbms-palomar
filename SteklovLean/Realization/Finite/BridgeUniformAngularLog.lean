module

public import SteklovLean.Realization.Finite.BridgeSelfAngularCutoff
public import SteklovLean.Realization.Finite.GreenDirectSeries

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The selected direct Fourier mode has both the quadratic low-frequency
and the summable high-frequency bound at any fixed target height. -/
theorem uniform_angular_mode_bounds {n : ℕ} (hn : 2 ≤ n) (s t φ : ℝ) :
    |greenDirectMode n s (t,φ) - greenDirectMode n s (t,0)| ≤
        3*φ^2/(2*(n : ℝ)) ∧
      |greenDirectMode n s (t,φ) - greenDirectMode n s (t,0)| ≤
        6/(n : ℝ)^3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcoeff := greenDirectRemainder_bound hn t s
  have hcos : |Real.cos ((n:ℝ)*φ)-1| ≤ ((n:ℝ)*φ)^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := (n:ℝ)*φ)]
  have hcos2 : |Real.cos ((n:ℝ)*φ)-1| ≤ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos ((n:ℝ)*φ)]
  have he : greenDirectMode n s (t,φ)-greenDirectMode n s (t,0) =
      greenDirectRemainder n t s*(Real.cos ((n:ℝ)*φ)-1) := by
    simp [greenDirectMode]
    ring
  rw [he,abs_mul]
  constructor
  · calc
      _ ≤ (3/(n:ℝ)^3)*(((n:ℝ)*φ)^2/2) :=
        mul_le_mul hcoeff hcos (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  · calc
      _ ≤ (3/(n:ℝ)^3)*2 := mul_le_mul hcoeff hcos2 (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- Low frequencies contribute a quadratic angular factor times the
finite harmonic sum. The bound is uniform in the pole height. -/
theorem uniform_angular_low_frequencies (N : ℕ) (s t φ : ℝ) :
    |∑ k ∈ Finset.range N, (greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0))| ≤
      (3*φ^2/2) * ∑ k ∈ Finset.range N, (1/((k+2 : ℕ):ℝ)) := by
  calc
    _ ≤ ∑ k ∈ Finset.range N, |greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, 3*φ^2/(2*((k+2 : ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      exact (uniform_angular_mode_bounds (by omega) s t φ).1
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring


/-- A finite high-frequency block of the angular series is bounded
uniformly in the pole height and the angular displacement. -/
theorem uniform_angular_high_frequency_block (N M : ℕ) (s t φ : ℝ) :
    |∑ k ∈ Finset.range M,
      (greenDirectMode (N+k+2) s (t,φ) - greenDirectMode (N+k+2) s (t,0))| ≤
      6 / ((N+1 : ℕ) : ℝ)^2 := by
  have hterm (k : ℕ) :
      6 / (((N+k+2 : ℕ) : ℝ)^3) ≤
      6 * (1 / (((N+k+1 : ℕ) : ℝ)^2) - 1 / (((N+k+2 : ℕ) : ℝ)^2)) := by
    have hp : (0:ℝ) < (N+k+1 : ℕ) := by positivity
    have hq : (0:ℝ) < (N+k+2 : ℕ) := by positivity
    have he : ((N+k+2 : ℕ) : ℝ) = ((N+k+1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [he] at hq ⊢
    field_simp
    nlinarith [sq_nonneg (((N+k+1 : ℕ) : ℝ) - 1)]
  calc
    _ ≤ ∑ k ∈ Finset.range M, 6 / (((N+k+2 : ℕ) : ℝ)^3) := by
      calc
        _ ≤ ∑ k ∈ Finset.range M, |greenDirectMode (N+k+2) s (t,φ) - greenDirectMode (N+k+2) s (t,0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro k _
          exact (uniform_angular_mode_bounds (by omega) s t φ).2
    _ ≤ ∑ k ∈ Finset.range M, 6 * (1 / (((N+k+1 : ℕ) : ℝ)^2) - 1 / (((N+k+2 : ℕ) : ℝ)^2)) := by
      exact Finset.sum_le_sum (fun k _ => hterm k)
    _ = 6 * (1 / (((N+1 : ℕ) : ℝ)^2) - 1 / (((N+M+1 : ℕ) : ℝ)^2)) := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, zero_add, one_add_one_eq_two] using
        (Finset.sum_range_sub' (fun k : ℕ => 1 / (((N+k+1 : ℕ) : ℝ)^2)) M)
    _ ≤ _ := by
      have : (0:ℝ) ≤ 1 / (((N+M+1 : ℕ) : ℝ)^2) := by positivity
      calc
        _ ≤ 6 * (1 / (((N+1 : ℕ) : ℝ)^2)) := by nlinarith
        _ = _ := by ring

/-- The infinite angular tail decays quadratically in the frequency cutoff. -/
theorem uniform_angular_high_frequency_tail (N : ℕ) (s t φ : ℝ) :
    |∑' k : ℕ, (greenDirectMode (N+k+2) s (t,φ) -
      greenDirectMode (N+k+2) s (t,0))| ≤ 6 / ((N+1 : ℕ) : ℝ)^2 := by
  have hs1 : Summable (fun k : ℕ => greenDirectMode (N+k+2) s (t,φ)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).2 (greenDirectMode_summable_norm s (t,φ)).of_norm
  have hs2 : Summable (fun k : ℕ => greenDirectMode (N+k+2) s (t,0)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).2 (greenDirectMode_summable_norm s (t,0)).of_norm
  exact le_of_tendsto (hs1.sub hs2).hasSum.tendsto_sum_nat.abs
    (Filter.Eventually.of_forall (fun M => uniform_angular_high_frequency_block N M s t φ))


/-- Splitting at any cutoff gives a logarithmic low-frequency term and
an inverse-square high-frequency term, uniformly in the pole height. -/
theorem uniform_angular_series_cutoff (N : ℕ) (s t φ : ℝ) :
    |∑' k : ℕ, (greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0))| ≤
      (3*φ^2/2) * (1 + Real.log N) + 6 / ((N+1 : ℕ) : ℝ)^2 := by
  have hs : Summable (fun k : ℕ => greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0)) :=
    (greenDirectMode_summable_norm s (t,φ)).of_norm.sub (greenDirectMode_summable_norm s (t,0)).of_norm
  rw [← hs.sum_add_tsum_nat_add N]
  calc
    _ ≤ |∑ k ∈ Finset.range N, (greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0))| +
        |∑' k : ℕ, (greenDirectMode (N+k+2) s (t,φ) - greenDirectMode (N+k+2) s (t,0))| := by
      simpa [Nat.add_comm] using abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · exact (uniform_angular_low_frequencies N s t φ).trans
          (mul_le_mul_of_nonneg_left (self_angular_harmonic_bound N) (by positivity))
      · exact uniform_angular_high_frequency_tail N s t φ


/-- Optimizing the cutoff yields the quadratic-logarithmic angular bound
uniformly in both the target and source heights. -/
theorem uniform_angular_series_quadratic_log (s t φ : ℝ) (hφ : 0 < |φ|) (hsmall : |φ| ≤ 1) :
    |∑' k : ℕ, (greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0))| ≤
      (3*φ^2/2) * (1 + Real.log (2 / |φ|)) + 6*φ^2 := by
  let N : ℕ := ⌈1 / |φ|⌉₊
  have hrec : (0:ℝ) < 1 / |φ| := by positivity
  have hNlo : 1 / |φ| ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) < 1 / |φ| + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrec1 : (1:ℝ) ≤ 1 / |φ| := by
    apply (le_div_iff₀ hφ).2
    linarith
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le hrec hNlo
  have hNbound : (N : ℝ) ≤ 2 / |φ| := by
    have : (2:ℝ) / |φ| = 2 * (1 / |φ|) := by ring
    rw [this]
    linarith
  have hlog : Real.log N ≤ Real.log (2 / |φ|) := Real.log_le_log hNpos hNbound
  have hrecN : 1 / ((N+1 : ℕ) : ℝ) ≤ |φ| := by
    have hx : 1 / ((N+1 : ℕ) : ℝ) ≤ 1 / (1 / |φ|) := by
      apply one_div_le_one_div_of_le hrec
      push_cast
      linarith
    simpa using hx
  have htail : 6 / ((N+1 : ℕ) : ℝ)^2 ≤ 6*φ^2 := by
    have hsq : (1 / ((N+1 : ℕ) : ℝ))^2 ≤ |φ|^2 :=
      (sq_le_sq₀ (by positivity) (abs_nonneg φ)).2 hrecN
    rw [sq_abs] at hsq
    have hid : 6 / ((N+1 : ℕ) : ℝ)^2 = 6 * (1 / ((N+1 : ℕ) : ℝ))^2 := by ring
    rw [hid]
    nlinarith
  exact (uniform_angular_series_cutoff N s t φ).trans (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N ≤ 1 + Real.log (2 / |φ|)) (by positivity)) htail)


/-- The bound applies directly to the actual summed direct remainder, at
arbitrary target and source heights. -/
theorem green_direct_series_angular_quadratic_log (s t φ : ℝ)
    (hφ : 0 < |φ|) (hsmall : |φ| ≤ 1) :
    |greenDirectSeries s (t,φ) - greenDirectSeries s (t,0)| ≤
      (3*φ^2/2) * (1 + Real.log (2 / |φ|)) + 6*φ^2 := by
  unfold greenDirectSeries
  rw [← Summable.tsum_sub (greenDirectMode_summable_norm s (t,φ)).of_norm
    (greenDirectMode_summable_norm s (t,0)).of_norm]
  exact uniform_angular_series_quadratic_log s t φ hφ hsmall

end SteklovLean.Realization.Finite.BridgeScale


