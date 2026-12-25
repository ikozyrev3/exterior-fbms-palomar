module

public import SteklovLean.Realization.Finite.BridgeFarAngularMode
public import SteklovLean.Realization.Finite.BridgeSelfAngularCutoff

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The far-height angular tail has both inverse-square cutoff decay and
the exponential factor of the actual source coefficient. -/
theorem far_angular_high_frequency_block (N M : ℕ) (a s t φ : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) :
    |∑ k ∈ Finset.range M, (greenDirectMode (N+k+2) s (t,φ) -
      greenDirectMode (N+k+2) s (t,0))| ≤
      (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 := by
  let C := 16*Real.exp (-2*a)
  have hC : 0 ≤ C := by positivity
  have hterm (k : ℕ) :
      C / (((N+k+2 : ℕ) : ℝ)^3) ≤
      C * (1 / (((N+k+1 : ℕ) : ℝ)^2) - 1 / (((N+k+2 : ℕ) : ℝ)^2)) := by
    have hp : (0:ℝ) < (N+k+1 : ℕ) := by positivity
    have he : ((N+k+2 : ℕ) : ℝ) = ((N+k+1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hh : 1 / (((N+k+2 : ℕ) : ℝ)^3) ≤
      1 / (((N+k+1 : ℕ) : ℝ)^2) - 1 / (((N+k+2 : ℕ) : ℝ)^2) := by
      rw [he]
      field_simp
      nlinarith [sq_nonneg (((N+k+1 : ℕ) : ℝ)-1)]
    have := mul_le_mul_of_nonneg_left hh hC
    simpa only [mul_one_div] using this
  calc
    _ ≤ ∑ k ∈ Finset.range M, C / (((N+k+2 : ℕ) : ℝ)^3) := by
      calc
        _ ≤ ∑ k ∈ Finset.range M, |greenDirectMode (N+k+2) s (t,φ) - greenDirectMode (N+k+2) s (t,0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro k _
          exact (far_angular_mode_bounds (by omega) a s t φ ht hs).2
    _ ≤ ∑ k ∈ Finset.range M, C * (1 / (((N+k+1 : ℕ) : ℝ)^2) - 1 / (((N+k+2 : ℕ) : ℝ)^2)) :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ = C * (1 / (((N+1 : ℕ) : ℝ)^2) - 1 / (((N+M+1 : ℕ) : ℝ)^2)) := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, zero_add, one_add_one_eq_two] using
        (Finset.sum_range_sub' (fun k : ℕ => 1 / (((N+k+1 : ℕ) : ℝ)^2)) M)
    _ ≤ _ := by
      have hh : (0:ℝ) ≤ 1 / (((N+M+1 : ℕ) : ℝ)^2) := by positivity
      have := mul_nonneg hC hh
      calc
        _ ≤ C * (1 / (((N+1 : ℕ) : ℝ)^2)) := by nlinarith
        _ = _ := by dsimp [C]; ring

/-- The infinite angular tail retains the far-height factor. -/
theorem far_angular_high_frequency_tail (N : ℕ) (a s t φ : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) :
    |∑' k : ℕ, (greenDirectMode (N+k+2) s (t,φ) - greenDirectMode (N+k+2) s (t,0))| ≤
      (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 := by
  have hs1 : Summable (fun k : ℕ => greenDirectMode (N+k+2) s (t,φ)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).2 (greenDirectMode_summable_norm s (t,φ)).of_norm
  have hs2 : Summable (fun k : ℕ => greenDirectMode (N+k+2) s (t,0)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).2 (greenDirectMode_summable_norm s (t,0)).of_norm
  exact le_of_tendsto (hs1.sub hs2).hasSum.tendsto_sum_nat.abs
    (Filter.Eventually.of_forall (fun M => far_angular_high_frequency_block N M a s t φ ht hs))

/-- Splitting the actual angular series retains the far-height exponential
in both low- and high-frequency terms. -/
theorem far_angular_series_cutoff (N : ℕ) (a s t φ : ℝ) (ht : a ≤ t) (hs : a ≤ s) :
    |∑' k : ℕ, (greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0))| ≤
      (4*Real.exp (-2*a)*φ^2) * (1 + Real.log N) +
        (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 := by
  have hsum : Summable (fun k : ℕ => greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0)) :=
    (greenDirectMode_summable_norm s (t,φ)).of_norm.sub (greenDirectMode_summable_norm s (t,0)).of_norm
  rw [← hsum.sum_add_tsum_nat_add N]
  calc
    _ ≤ |∑ k ∈ Finset.range N, (greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0))| +
        |∑' k : ℕ, (greenDirectMode (N+k+2) s (t,φ) - greenDirectMode (N+k+2) s (t,0))| := by
      simpa [Nat.add_comm] using abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · exact (far_angular_low_frequencies N a s t φ ht hs).trans
          (mul_le_mul_of_nonneg_left (self_angular_harmonic_bound N) (by positivity))
      · exact far_angular_high_frequency_tail N a s t φ ht hs

/-- The angular direct-series increment is quadratic-logarithmic with the
source and target common far-height exponential factor. -/
theorem far_angular_series_quadratic_log (a s t φ : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) (hφ : 0 < |φ|) (hsmall : |φ| ≤ 1) :
    |greenDirectSeries s (t,φ) - greenDirectSeries s (t,0)| ≤
      (4*Real.exp (-2*a)*φ^2) * (1 + Real.log (2 / |φ|)) +
        16*Real.exp (-2*a)*φ^2 := by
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
  have hsq : (1 / ((N+1 : ℕ) : ℝ))^2 ≤ |φ|^2 :=
    (sq_le_sq₀ (by positivity) (abs_nonneg φ)).2 hrecN
  rw [sq_abs] at hsq
  have htail : (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 ≤ 16*Real.exp (-2*a)*φ^2 := by
    have hid : (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 =
        (16*Real.exp (-2*a)) * (1 / ((N+1 : ℕ) : ℝ))^2 := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have h := (far_angular_series_cutoff N a s t φ ht hs).trans (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N ≤ 1 + Real.log (2 / |φ|)) (by positivity)) htail)
  unfold greenDirectSeries
  rw [← Summable.tsum_sub (greenDirectMode_summable_norm s (t,φ)).of_norm
    (greenDirectMode_summable_norm s (t,0)).of_norm]
  exact h

end SteklovLean.Realization.Finite.BridgeScale


