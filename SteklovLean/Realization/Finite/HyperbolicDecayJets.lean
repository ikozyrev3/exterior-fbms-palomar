module

public import SteklovLean.Realization.Finite.SelfForceFarHeight

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Polynomial recurrence derived from genuine differentiation of
sech(t)^2*Q(tanh(t)); it does not define a proposed derivative of a kernel. -/
def radialHyperbolicJetPolynomial : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => (1 - Polynomial.X ^ 2) * (radialHyperbolicJetPolynomial n).derivative -
      2 * Polynomial.X * radialHyperbolicJetPolynomial n

/-- The recurrence is an ACTUAL derivative identity for the original
hyperbolic profiles, with the polynomial chain rule proved. -/
theorem radialHyperbolicJetPolynomial_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => radialSech s ^ 2 * (radialHyperbolicJetPolynomial n).eval (radialW s))
      (radialSech t ^ 2 * (radialHyperbolicJetPolynomial (n + 1)).eval (radialW t)) t := by
  have hQ := ((radialHyperbolicJetPolynomial n).hasDerivAt (radialW t)).comp t (radialW_derivative t)
  have hh := ((radialSech_derivative t).pow 2).mul hQ
  change HasDerivAt (fun s => radialSech s ^ 2 * (radialHyperbolicJetPolynomial n).eval (radialW s)) _ t at hh
  apply hh.congr_deriv
  simp [radialHyperbolicJetPolynomial]
  ring

/-- EVERY actual iterated derivative of the ORIGINAL sech-squared profile. -/
theorem radialSech_sq_iteratedDeriv (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => radialSech s ^ 2) t =
      radialSech t ^ 2 * (radialHyperbolicJetPolynomial n).eval (radialW t) := by
  induction n generalizing t with
  | zero => simp [radialHyperbolicJetPolynomial]
  | succ n ih =>
    have he : iteratedDeriv n (fun s => radialSech s ^ 2) =
        (fun s => radialSech s ^ 2 * (radialHyperbolicJetPolynomial n).eval (radialW s)) := funext ih
    rw [iteratedDeriv_succ, he]
    exact (radialHyperbolicJetPolynomial_hasDerivAt n t).deriv

/-- EVERY positive-order actual derivative of the original w=tanh profile
is the corresponding actual derivative of sech-squared. -/
theorem radialW_iteratedDeriv_succ (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 1) radialW t =
      radialSech t ^ 2 * (radialHyperbolicJetPolynomial n).eval (radialW t) := by
  have he : deriv radialW = (fun s => radialSech s ^ 2) := by
    funext s
    rw [(radialW_derivative s).deriv]
    linarith [radialSech_sq_add_radialW_sq s]
  rw [iteratedDeriv_succ', he]
  exact radialSech_sq_iteratedDeriv n t

/-- Compactness gives a PROVED bound for each genuine recurrence polynomial
on the ENTIRE original tanh range [-1,1]. -/
theorem radialHyperbolicJetPolynomial_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Icc (-1 : ℝ) 1, |(radialHyperbolicJetPolynomial n).eval z| ≤ C := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image
    (radialHyperbolicJetPolynomial n).continuous.abs.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _), ?_⟩
  intro z hz
  exact (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)

/-- ALL finite actual derivatives of the ORIGINAL sech-squared amplitude
have exponential decay, with a derived constant depending only on the order. -/
theorem radialSech_sq_iteratedDeriv_exp_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      |iteratedDeriv n (fun s => radialSech s ^ 2) t| ≤ C * Real.exp (-2 * t) := by
  obtain ⟨C,hC,hbound⟩ := radialHyperbolicJetPolynomial_bound n
  refine ⟨4 * C, by positivity, ?_⟩
  intro t
  have hw : radialW t ∈ Icc (-1 : ℝ) 1 := abs_le.mp (radialW_abs_le_one t)
  rw [radialSech_sq_iteratedDeriv, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (4 * Real.exp (-2 * t)) * C :=
      mul_le_mul (radialSech_sq_exp_bound t) (hbound _ hw) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Positive-order actual w derivatives have the SAME genuine exponential
rate; no smoothness or derivative decay is a hypothesis. -/
theorem radialW_iteratedDeriv_succ_exp_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |iteratedDeriv (n + 1) radialW t| ≤ C * Real.exp (-2 * t) := by
  obtain ⟨C,hC,hbound⟩ := radialSech_sq_iteratedDeriv_exp_bound n
  refine ⟨C,hC, ?_⟩
  intro t
  rw [radialW_iteratedDeriv_succ]
  have hh := hbound t
  rw [radialSech_sq_iteratedDeriv] at hh
  exact hh

/-- Every order of the ORIGINAL decaying profile 1-w has a proved global
exponential bound, including order zero. -/
theorem one_sub_radialW_iteratedDeriv_exp_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      |iteratedDeriv n (fun s => 1 - radialW s) t| ≤ C * Real.exp (-2 * t) := by
  cases n with
  | zero => exact ⟨2, by norm_num, fun t => one_sub_radialW_exp_bound t⟩
  | succ n =>
    obtain ⟨C,hC,hbound⟩ := radialW_iteratedDeriv_succ_exp_bound n
    refine ⟨C,hC, ?_⟩
    intro t
    rw [iteratedDeriv_const_sub (by omega : 0 < n + 1) (1 : ℝ), iteratedDeriv_neg]
    simpa only [abs_neg] using hbound t

/-- Positive-order ACTUAL derivatives of the original reflected-mode
amplitude, after the exact source hyperbolic identity is used. -/
theorem radialModeAmplitude_iteratedDeriv_pos (m : ℕ) (hm : 0 < m) (n t : ℝ) :
    iteratedDeriv m (fun s => (n + radialW s) ^ 2) t =
      (2 * n) * iteratedDeriv m radialW t - iteratedDeriv m (fun s => radialSech s ^ 2) t := by
  have he : (fun s => (n + radialW s) ^ 2) =
      (fun s => (n ^ 2 + 1) + ((2 * n) * radialW s - radialSech s ^ 2)) := by
    funext s
    nlinarith [radialSech_sq_add_radialW_sq s]
  rw [he, iteratedDeriv_const_add hm]
  change iteratedDeriv m ((fun s => (2 * n) * radialW s) - (fun s => radialSech s ^ 2)) t = _
  have hW : ContDiff ℝ ∞ (fun s => (2 * n) * radialW s) := by fun_prop
  have hS : ContDiff ℝ ∞ (fun s => radialSech s ^ 2) := by fun_prop
  rw [iteratedDeriv_sub (hW.contDiffAt.of_le (by simp))
    (hS.contDiffAt.of_le (by simp)), iteratedDeriv_const_mul_field]

/-- For EVERY derivative order, the ORIGINAL reflected-mode amplitude
has a PROVED frequency-uniform O(n^2) bound on t>=0. The constant depends
only on the order, not on frequency, height, or an annulus parameter. -/
theorem radialModeAmplitude_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv m (fun s => ((n : ℝ) + radialW s) ^ 2) t| ≤ C * (n : ℝ) ^ 2 := by
  cases m with
  | zero =>
    refine ⟨4, by norm_num, ?_⟩
    intro n hn t _
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simpa only [iteratedDeriv_zero, ← sq] using
      greenModeProduct_bound hnreal (radialW_abs_le_one t) (radialW_abs_le_one t)
  | succ m =>
    obtain ⟨A,hA,hAbound⟩ := radialW_iteratedDeriv_succ_exp_bound m
    obtain ⟨B,hB,hBbound⟩ := radialSech_sq_iteratedDeriv_exp_bound (m + 1)
    refine ⟨2 * A + B, by positivity, ?_⟩
    intro n hn t ht
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hW : |iteratedDeriv (m + 1) radialW t| ≤ A :=
      (hAbound t).trans (by nlinarith [Real.exp_pos (-2 * t)])
    have hS : |iteratedDeriv (m + 1) (fun s => radialSech s ^ 2) t| ≤ B :=
      (hBbound t).trans (by nlinarith [Real.exp_pos (-2 * t)])
    rw [radialModeAmplitude_iteratedDeriv_pos (m + 1) (by omega)]
    calc
      _ ≤ |(2 * (n : ℝ)) * iteratedDeriv (m + 1) radialW t| +
          |iteratedDeriv (m + 1) (fun s => radialSech s ^ 2) t| := abs_sub _ _
      _ ≤ (2 * (n : ℝ)) * A + B := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
        nlinarith [mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
      _ ≤ _ := by
        have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hnn hA.le, mul_le_mul_of_nonneg_left hn1 hB.le]

end SteklovLean.Realization.Finite


