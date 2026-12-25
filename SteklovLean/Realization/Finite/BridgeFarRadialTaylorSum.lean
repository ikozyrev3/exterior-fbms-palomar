module

public import SteklovLean.Realization.Finite.BridgeFarRadialTaylorMode
public import SteklovLean.Realization.Finite.BridgeRadialTaylorSum
public import SteklovLean.Realization.Finite.BridgeSelfAngularCutoff

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Low-frequency radial Taylor remainders are quadratic times a harmonic sum. -/
theorem far_radial_taylor_low_frequencies (N : ℕ) (a t s : ℝ) (ht : a ≤ t) (hs : a ≤ s) :
    |∑ k ∈ Finset.range N, (greenDirectRemainder (k+2) t s - greenDirectRemainder (k+2) s s -
      greenDirectDerivative (k+2) s s * (t-s))| ≤
      (12*Real.exp (-2*a)*|t-s|^2) * ∑ k ∈ Finset.range N, (1/((k+2 : ℕ):ℝ)) := by
  calc
    _ ≤ ∑ k ∈ Finset.range N, |greenDirectRemainder (k+2) t s - greenDirectRemainder (k+2) s s -
      greenDirectDerivative (k+2) s s * (t-s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, 12*Real.exp (-2*a)*|t-s|^2/(((k+2 : ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      exact far_radial_mode_taylor_remainder (by omega) a t s ht hs
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- Finite high-frequency radial Taylor blocks admit cubic and square
majorants, with both tails telescoped. -/
theorem far_radial_taylor_high_frequency_block (N M : ℕ) (a t s : ℝ) (ht : a ≤ t) (hs : a ≤ s) :
    |∑ k ∈ Finset.range M, (greenDirectRemainder (N+k+2) t s - greenDirectRemainder (N+k+2) s s -
      greenDirectDerivative (N+k+2) s s * (t-s))| ≤
      (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 + (12*Real.exp (-2*a))*|t-s| / ((N+1 : ℕ) : ℝ) := by
  have hterm (k : ℕ) :
      |greenDirectRemainder (N+k+2) t s - greenDirectRemainder (N+k+2) s s -
      greenDirectDerivative (N+k+2) s s * (t-s)| ≤
      (16*Real.exp (-2*a)) * (1 / (((N+k+1 : ℕ) : ℝ)^2) - 1 / (((N+k+2 : ℕ) : ℝ)^2)) +
      (12*Real.exp (-2*a))*|t-s| * (1 / (((N+k+1 : ℕ) : ℝ)) - 1 / (((N+k+2 : ℕ) : ℝ))) := by
    have hp : (0:ℝ) < (N+k+1 : ℕ) := by positivity
    have he : ((N+k+2 : ℕ) : ℝ) = ((N+k+1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hn : 2 ≤ N+k+2 := by omega
    have h1 : |greenDirectRemainder (N+k+2) t s| ≤ (8*Real.exp (-2*a)) / (((N+k+2 : ℕ) : ℝ)^3) := by
      convert greenDirectRemainder_far_cubic_bound hn ht hs using 1 <;> ring
    have h2 : |greenDirectRemainder (N+k+2) s s| ≤ (8*Real.exp (-2*a)) / (((N+k+2 : ℕ) : ℝ)^3) := by
      convert greenDirectRemainder_far_cubic_bound hn hs hs using 1 <;> ring
    have h3 := green_direct_derivative_far_bound hn a s s hs hs
    have ht := abs_sub (greenDirectRemainder (N+k+2) t s - greenDirectRemainder (N+k+2) s s)
      (greenDirectDerivative (N+k+2) s s * (t-s))
    have hu := abs_sub (greenDirectRemainder (N+k+2) t s) (greenDirectRemainder (N+k+2) s s)
    rw [abs_mul] at ht
    have hmajor : |greenDirectRemainder (N+k+2) t s - greenDirectRemainder (N+k+2) s s -
      greenDirectDerivative (N+k+2) s s * (t-s)| ≤
      (16*Real.exp (-2*a)) / (((N+k+2 : ℕ) : ℝ)^3) + ((12*Real.exp (-2*a)) / (((N+k+2 : ℕ) : ℝ)^2))*|t-s| := by
      calc
        _ ≤ _ := ht
        _ ≤ ((8*Real.exp (-2*a)) / (((N+k+2 : ℕ) : ℝ)^3) + (8*Real.exp (-2*a)) / (((N+k+2 : ℕ) : ℝ)^3)) +
          ((12*Real.exp (-2*a)) / (((N+k+2 : ℕ) : ℝ)^2))*|t-s| := by
            exact add_le_add (hu.trans (add_le_add h1 h2)) (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
        _ = _ := by ring
    apply hmajor.trans
    rw [he]
    field_simp
    nlinarith [abs_nonneg (t-s), sq_nonneg (((N+k+1 : ℕ) : ℝ)-1),
      mul_nonneg (abs_nonneg (t-s)) (show 0 ≤ ((N+k+1 : ℕ) : ℝ) by positivity)]
  calc
    _ ≤ ∑ k ∈ Finset.range M, ((16*Real.exp (-2*a)) * (1 / (((N+k+1 : ℕ) : ℝ)^2) - 1 / (((N+k+2 : ℕ) : ℝ)^2)) +
      (12*Real.exp (-2*a))*|t-s| * (1 / (((N+k+1 : ℕ) : ℝ)) - 1 / (((N+k+2 : ℕ) : ℝ)))) := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => hterm k))
    _ = (16*Real.exp (-2*a)) * (1 / (((N+1 : ℕ) : ℝ)^2) - 1 / (((N+M+1 : ℕ) : ℝ)^2)) +
        (12*Real.exp (-2*a))*|t-s| * (1 / (((N+1 : ℕ) : ℝ)) - 1 / (((N+M+1 : ℕ) : ℝ))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      · congr 1
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, zero_add, one_add_one_eq_two] using
          (Finset.sum_range_sub' (fun k : ℕ => 1 / (((N+k+1 : ℕ) : ℝ)^2)) M)
      · congr 1
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, zero_add, one_add_one_eq_two] using
          (Finset.sum_range_sub' (fun k : ℕ => 1 / (((N+k+1 : ℕ) : ℝ))) M)
    _ ≤ _ := by
      have h1 : (0:ℝ) ≤ 1 / (((N+M+1 : ℕ) : ℝ)^2) := by positivity
      have h2 : (0:ℝ) ≤ 1 / (((N+M+1 : ℕ) : ℝ)) := by positivity
      have h3 : 0 ≤ ((12*Real.exp (-2*a))*|t-s|) * (1 / (((N+M+1 : ℕ) : ℝ))) := by positivity
      have hr : (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 = (16*Real.exp (-2*a))*(1 / ((N+1 : ℕ) : ℝ)^2) := by ring
      have hr' : (12*Real.exp (-2*a))*|t-s| / ((N+1 : ℕ) : ℝ) = (12*Real.exp (-2*a))*|t-s| *(1 / ((N+1 : ℕ) : ℝ)) := by ring
      rw [hr, hr']
      have hh : 0 ≤ (16*Real.exp (-2*a)) * (1 / (((N+M+1 : ℕ) : ℝ)^2)) := by positivity
      nlinarith


/-- The infinite radial Taylor tail has explicit inverse-square and
inverse-linear cutoff decay. -/
theorem far_radial_taylor_high_frequency_tail (N : ℕ) (a t s : ℝ) (ht : a ≤ t) (hs : a ≤ s) :
    |∑' k : ℕ, (greenDirectRemainder (N+k+2) t s - greenDirectRemainder (N+k+2) s s -
      greenDirectDerivative (N+k+2) s s * (t-s))| ≤
      (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 + (12*Real.exp (-2*a))*|t-s| / ((N+1 : ℕ) : ℝ) := by
  have hsum : Summable (fun k : ℕ => greenDirectRemainder (N+k+2) t s - greenDirectRemainder (N+k+2) s s -
      greenDirectDerivative (N+k+2) s s * (t-s)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).2 (radial_taylor_summable t s)
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat.abs
    (Filter.Eventually.of_forall (fun M => far_radial_taylor_high_frequency_block N M a t s ht hs))

/-- A cutoff estimate for the summed radial Taylor remainder. -/
theorem far_radial_taylor_series_cutoff (N : ℕ) (a t s : ℝ) (ht : a ≤ t) (hs : a ≤ s) :
    |∑' k : ℕ, (greenDirectRemainder (k+2) t s - greenDirectRemainder (k+2) s s -
      greenDirectDerivative (k+2) s s * (t-s))| ≤
      (12*Real.exp (-2*a)*|t-s|^2) * (1 + Real.log N) +
      ((16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 + (12*Real.exp (-2*a))*|t-s| / ((N+1 : ℕ) : ℝ)) := by
  have hsum := radial_taylor_summable t s
  rw [← hsum.sum_add_tsum_nat_add N]
  calc
    _ ≤ |∑ k ∈ Finset.range N, (greenDirectRemainder (k+2) t s - greenDirectRemainder (k+2) s s -
          greenDirectDerivative (k+2) s s * (t-s))| +
        |∑' k : ℕ, (greenDirectRemainder (N+k+2) t s - greenDirectRemainder (N+k+2) s s -
          greenDirectDerivative (N+k+2) s s * (t-s))| := by
      simpa [Nat.add_comm] using abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · exact (far_radial_taylor_low_frequencies N a t s ht hs).trans
          (mul_le_mul_of_nonneg_left (self_angular_harmonic_bound N) (by positivity))
      · exact far_radial_taylor_high_frequency_tail N a t s ht hs


/-- The actual summed radial Taylor remainder is quadratic-logarithmic,
uniformly in the pole height. -/
theorem far_radial_taylor_series_quadratic_log (a t s : ℝ)
    (ht : a ≤ t) (hs : a ≤ s)
    (hpos : 0 < |t-s|) (hsmall : |t-s| ≤ 1) :
    |∑' k : ℕ, (greenDirectRemainder (k+2) t s - greenDirectRemainder (k+2) s s -
      greenDirectDerivative (k+2) s s * (t-s))| ≤
      (12*Real.exp (-2*a)*|t-s|^2) * (1 + Real.log (2 / |t-s|)) + 28*Real.exp (-2*a)*|t-s|^2 := by
  let N : ℕ := ⌈1 / |t-s|⌉₊
  have hrec : (0:ℝ) < 1 / |t-s| := by positivity
  have hNlo : 1 / |t-s| ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) < 1 / |t-s| + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrec1 : (1:ℝ) ≤ 1 / |t-s| := by
    apply (le_div_iff₀ hpos).2
    linarith
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le hrec hNlo
  have hNbound : (N : ℝ) ≤ 2 / |t-s| := by
    have : (2:ℝ) / |t-s| = 2 * (1 / |t-s|) := by ring
    rw [this]
    linarith
  have hlog : Real.log N ≤ Real.log (2 / |t-s|) := Real.log_le_log hNpos hNbound
  have hrecN : 1 / ((N+1 : ℕ) : ℝ) ≤ |t-s| := by
    have hx : 1 / ((N+1 : ℕ) : ℝ) ≤ 1 / (1 / |t-s|) := by
      apply one_div_le_one_div_of_le hrec
      push_cast
      linarith
    simpa using hx
  have hsq : (1 / ((N+1 : ℕ) : ℝ))^2 ≤ |t-s|^2 :=
    (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 hrecN
  have htail : (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 + (12*Real.exp (-2*a))*|t-s| / ((N+1 : ℕ) : ℝ) ≤ 28*Real.exp (-2*a)*|t-s|^2 := by
    have hid : (16*Real.exp (-2*a)) / ((N+1 : ℕ) : ℝ)^2 = (16*Real.exp (-2*a)) * (1 / ((N+1 : ℕ) : ℝ))^2 := by ring
    have hid' : (12*Real.exp (-2*a))*|t-s| / ((N+1 : ℕ) : ℝ) = (12*Real.exp (-2*a))*|t-s| * (1 / ((N+1 : ℕ) : ℝ)) := by ring
    rw [hid, hid']
    have hh := mul_nonneg (abs_nonneg (t-s)) (sub_nonneg.mpr hrecN)
    have hE := (Real.exp_pos (-2*a)).le
    nlinarith [mul_nonneg hE (sub_nonneg.mpr hsq), mul_nonneg hE hh]
  exact (far_radial_taylor_series_cutoff N a t s ht hs).trans (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N ≤ 1 + Real.log (2 / |t-s|)) (by positivity)) htail)


/-- Quadratic-logarithmic radial Taylor control for the actual direct series. -/
theorem green_direct_series_radial_far_quadratic_log (a t s : ℝ)
    (ht : a ≤ t) (hs : a ≤ s)
    (hpos : 0 < |t-s|) (hsmall : |t-s| ≤ 1) :
    |greenDirectSeries s (t,0) - greenDirectSeries s (s,0) -
      (∑' k : ℕ, greenDirectDerivative (k+2) s s) * (t-s)| ≤
      (12*Real.exp (-2*a)*|t-s|^2) * (1 + Real.log (2 / |t-s|)) + 28*Real.exp (-2*a)*|t-s|^2 := by
  have h1 : Summable (fun k : ℕ => greenDirectRemainder (k+2) t s) := by
    simpa [greenDirectMode] using (greenDirectMode_summable_norm s (t,0)).of_norm
  have h2 : Summable (fun k : ℕ => greenDirectRemainder (k+2) s s) := by
    simpa [greenDirectMode] using (greenDirectMode_summable_norm s (s,0)).of_norm
  have hd := radial_derivative_summable s s
  have h := far_radial_taylor_series_quadratic_log a t s ht hs hpos hsmall
  rw [(h1.sub h2).tsum_sub (hd.mul_right (t-s)), h1.tsum_sub h2, tsum_mul_right] at h
  simpa [greenDirectSeries, greenDirectMode] using h

end SteklovLean.Realization.Finite.BridgeScale


