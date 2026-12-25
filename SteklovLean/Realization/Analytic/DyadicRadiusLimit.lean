module

public import Mathlib
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The dyadic summation in (eq:monopole). If a quantity depending on the cut radius changes by at most
`A R (1 + |log R|)²` between `R` and any `S ∈ [R/2, R]`, then it has a limit as `R → 0`, with the rate
`12 A R (1 + |log R|)²`. -/

noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic
open Filter Set

/-- The auxiliary quadratic polynomial, evaluated at `1 + |log R|`. -/
def dyadicRate (x : ℝ) : ℝ := 2 * x ^ 2 + 4 * x + 6

theorem dyadicRate_step {x l : ℝ} (hx : 1 ≤ x) (hl0 : 0 ≤ l) (hl : l ≤ 1) :
    x ^ 2 + dyadicRate (x + l) / 2 ≤ dyadicRate x := by
  unfold dyadicRate
  nlinarith

theorem sq_le_dyadicRate {x : ℝ} (hx : 1 ≤ x) : x ^ 2 ≤ dyadicRate x := by unfold dyadicRate; nlinarith

theorem dyadicRate_le {x : ℝ} (hx : 1 ≤ x) : dyadicRate x ≤ 12 * x ^ 2 := by unfold dyadicRate; nlinarith

theorem dyadicRate_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ dyadicRate x := by unfold dyadicRate; positivity

theorem abs_log_half {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) : 1 + |Real.log (R / 2)| = 1 + |Real.log R| + Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.log_nonpos hR.le hR1
  rw [Real.log_div hR.ne' (by norm_num), abs_of_nonpos h1, abs_of_nonpos (by linarith)]
  ring

section
variable {X : Type*} [PseudoMetricSpace X] {F : ℝ → X} {A : ℝ}

theorem dist_le_dyadicRate (hA : 0 ≤ A)
    (hF : ∀ R S : ℝ, 0 < S → S ≤ R → R ≤ 2 * S → R ≤ 1 → dist (F R) (F S) ≤ A * (R * (1 + |Real.log R|) ^ 2)) (n : ℕ) :
    ∀ R S : ℝ, 0 < S → S ≤ R → R ≤ 2 ^ n * S → R ≤ 1 →
      dist (F R) (F S) ≤ A * (R * dyadicRate (1 + |Real.log R|)) := by
  induction n with
  | zero =>
    intro R S hS hSR hRS hR1
    rw [pow_zero, one_mul] at hRS
    rw [le_antisymm hRS hSR, dist_self]
    exact mul_nonneg hA (mul_nonneg hS.le (dyadicRate_nonneg (le_add_of_nonneg_right (abs_nonneg _))))
  | succ n ih =>
    intro R S hS hSR hRS hR1
    have hR : 0 < R := hS.trans_le hSR
    have hx : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
    by_cases h : R ≤ 2 * S
    · exact (hF R S hS hSR h hR1).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sq_le_dyadicRate hx) hR.le) hA)
    · have h1 := hF R (R / 2) (by linarith) (by linarith) (by linarith) hR1
      have h2 := ih (R / 2) S hS (by linarith) (by rw [pow_succ] at hRS; linarith) (by linarith)
      rw [abs_log_half hR hR1] at h2
      have h3 := dyadicRate_step hx (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        (Real.log_two_lt_d9.le.trans (by norm_num))
      calc dist (F R) (F S) ≤ dist (F R) (F (R / 2)) + dist (F (R / 2)) (F S) := dist_triangle _ _ _
        _ ≤ A * (R * (1 + |Real.log R|) ^ 2) +
            A * (R / 2 * dyadicRate (1 + |Real.log R| + Real.log 2)) := add_le_add h1 h2
        _ = A * (R * ((1 + |Real.log R|) ^ 2 + dyadicRate (1 + |Real.log R| + Real.log 2) / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hR.le) hA

/-- All smaller radii, not only comparable ones. -/
theorem dist_le_of_dyadic (hA : 0 ≤ A)
    (hF : ∀ R S : ℝ, 0 < S → S ≤ R → R ≤ 2 * S → R ≤ 1 → dist (F R) (F S) ≤ A * (R * (1 + |Real.log R|) ^ 2))
    {R S : ℝ} (hS : 0 < S) (hSR : S ≤ R) (hR1 : R ≤ 1) :
    dist (F R) (F S) ≤ 12 * A * (R * (1 + |Real.log R|) ^ 2) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / S) (by norm_num : (1 : ℝ) < 2)
  have h := dist_le_dyadicRate hA hF n R S hS hSR ((div_le_iff₀ hS).mp hn.le) hR1
  refine h.trans ?_
  have h1 := dyadicRate_le (le_add_of_nonneg_right (abs_nonneg (Real.log R)) : 1 ≤ 1 + |Real.log R|)
  calc A * (R * dyadicRate (1 + |Real.log R|)) ≤ A * (R * (12 * (1 + |Real.log R|) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hS.le.trans hSR)) hA
    _ = _ := by ring

theorem tendsto_mul_one_add_abs_log_sq (A : ℝ) :
    Tendsto (fun R : ℝ => A * (R * (1 + |Real.log R|) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun R : ℝ => R) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun R : ℝ => |Real.log R| * R ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).abs
    rw [abs_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hR) _)]
  have h2 : Tendsto (fun R : ℝ => R ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := ((h2.add h1).pow 2).const_mul A
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  have h4 : R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
    rw [← Real.rpow_add hR]; norm_num
  linear_combination A * (1 + |Real.log R|) ^ 2 * h4

/-- **The dyadic limit.** -/
theorem exists_limit_of_dyadic [CompleteSpace X] (hA : 0 ≤ A)
    (hF : ∀ R S : ℝ, 0 < S → S ≤ R → R ≤ 2 * S → R ≤ 1 → dist (F R) (F S) ≤ A * (R * (1 + |Real.log R|) ^ 2)) :
    ∃ l : X, Tendsto F (𝓝[>] 0) (𝓝 l) ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 → dist (F R) l ≤ 12 * A * (R * (1 + |Real.log R|) ^ 2) := by
  have hcauchy : Cauchy (map F (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have h := (tendsto_mul_one_add_abs_log_sq (12 * A)).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨R, hR, hR0, hR1⟩ := (h.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    refine ⟨F '' Ioc 0 R, image_mem_map (Ioc_mem_nhdsGT hR0), ?_⟩
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    have h1 := dist_le_of_dyadic hA hF hS.1 hS.2 hR1.le
    have h2 := dist_le_of_dyadic hA hF hT.1 hT.2 hR1.le
    rw [dist_comm] at h1
    linarith [dist_triangle (F S) (F R) (F T)]
  obtain ⟨l, hl⟩ := CompleteSpace.complete hcauchy
  refine ⟨l, hl, fun R hR hR1 => ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.dist hl) ?_
  filter_upwards [Ioc_mem_nhdsGT hR] with S hS
  exact dist_le_of_dyadic hA hF hS.1 hS.2 hR1

/-- Without the factor `R` in the dyadic step the quantity grows at most like one more power of the logarithm. -/
theorem dist_one_le_of_dyadic_log (hA : 0 ≤ A)
    (hF : ∀ R S : ℝ, 0 < S → S ≤ R → R ≤ 2 * S → R ≤ 1 → dist (F R) (F S) ≤ A * (1 + |Real.log R|) ^ 2) {S : ℝ}
    (hS : 0 < S) (hS1 : S ≤ 1) : dist (F 1) (F S) ≤ 3 * A * (1 + |Real.log S|) ^ 3 := by
  have key : ∀ n : ℕ, ∀ R : ℝ, S ≤ R → R ≤ 2 ^ n * S → R ≤ 1 →
      dist (F R) (F S) ≤ n * (A * (1 + |Real.log S|) ^ 2) := by
    intro n
    induction n with
    | zero =>
      intro R hSR hRS _
      rw [pow_zero, one_mul] at hRS
      rw [le_antisymm hRS hSR, dist_self]
      simp
    | succ n ih =>
      intro R hSR hRS hR1
      have hR : 0 < R := hS.trans_le hSR
      have hlog : A * (1 + |Real.log R|) ^ 2 ≤ A * (1 + |Real.log S|) ^ 2 := by
        have h1 : |Real.log R| ≤ |Real.log S| := by
          rw [abs_of_nonpos (Real.log_nonpos hR.le hR1), abs_of_nonpos (Real.log_nonpos hS.le hS1)]
          linarith [Real.log_le_log hS hSR]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hA
      have h0 : 0 ≤ A * (1 + |Real.log S|) ^ 2 := by positivity
      push_cast
      by_cases h : R ≤ 2 * S
      · have h1 := (hF R S hS hSR h hR1).trans hlog
        have h2 : 0 ≤ (n : ℝ) * (A * (1 + |Real.log S|) ^ 2) := by positivity
        linarith
      · have h1 := (hF R (R / 2) (by linarith) (by linarith) (by linarith) hR1).trans hlog
        have h2 := ih (R / 2) (by linarith) (by rw [pow_succ] at hRS; linarith) (by linarith)
        linarith [dist_triangle (F R) (F (R / 2)) (F S)]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set n := ⌈|Real.log S| / Real.log 2⌉₊ with hn
  have hn1 : |Real.log S| / Real.log 2 ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < |Real.log S| / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : (1 : ℝ) ≤ 2 ^ n * S := by
    rw [← Real.log_nonneg_iff (by positivity), Real.log_mul (by positivity) hS.ne', Real.log_pow]
    rw [div_le_iff₀ h2, abs_of_nonpos (Real.log_nonpos hS.le hS1)] at hn1
    linarith
  have h3 : (n : ℝ) ≤ 3 * (1 + |Real.log S|) := by
    have h4 : |Real.log S| / Real.log 2 ≤ 2 * |Real.log S| := by
      rw [div_le_iff₀ h2]
      nlinarith [abs_nonneg (Real.log S), Real.log_two_gt_d9]
    linarith [abs_nonneg (Real.log S)]
  calc dist (F 1) (F S) ≤ n * (A * (1 + |Real.log S|) ^ 2) := key n 1 hS1 hpow le_rfl
    _ ≤ 3 * (1 + |Real.log S|) * (A * (1 + |Real.log S|) ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

end


end Steklov.Realization.Analytic
