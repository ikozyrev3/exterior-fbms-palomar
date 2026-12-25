module

public import SteklovLean.Realization.Finite.HyperbolicDecayJets
public import SteklovLean.Realization.Finite.SelfForceDifferentiation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual iterated derivatives of the ORIGINAL shifted radial exponential. -/
theorem radialModeExponential_iteratedDeriv_abs (m n : ℕ) (a t : ℝ) :
    |iteratedDeriv m (fun s : ℝ => Real.exp (-2 * (n : ℝ) * (s - a))) t| =
      (2 * (n : ℝ)) ^ m * Real.exp (-2 * (n : ℝ) * (t - a)) := by
  change |iteratedDeriv m (fun s : ℝ => (fun y => Real.exp ((-2 * (n : ℝ)) * y)) (s - a)) t| = _
  rw [iteratedDeriv_comp_sub_const (n := m) (f := fun y : ℝ => Real.exp ((-2 * (n : ℝ)) * y)) (s := a),
    iteratedDeriv_exp_const_mul]
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    show -2 * (n : ℝ) = -(2 * (n : ℝ)) by ring, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]

/-- The ORIGINAL reflection coefficient, including its frequency denominator,
has a proved uniform n^-2 bound on the entire source annulus range. -/
theorem selfForceReflectionCoefficient_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    |greenModeReflection c n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))| ≤ 5 / (n : ℝ) ^ 2 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hk : |greenModeReflection c n| ≤ 5 := by
    have hh := greenModeReflection_bound hc hc1 hn
    have h8 : 8 / (n : ℝ) ≤ 4 := (div_le_iff₀ hnpos).mpr (by linarith)
    have htri := abs_add_le (greenModeReflection c n - 1) (1 : ℝ)
    rw [sub_add_cancel, abs_one] at htri
    linarith
  have hden : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := mul_pos hnpos (by nlinarith)
  have hlow : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
    have hh : (n : ℝ) ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh hnpos.le]
  rw [abs_div, abs_of_pos hden]
  exact (div_le_div_of_nonneg_right hk hden.le).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5) (sq_pos_of_pos hnpos) hlow)

/-- Leibniz's formula and PROVED amplitude estimates yield a frequency-
uniform bound for EVERY actual derivative of the ORIGINAL exponential
amplitude product. The bound is independent of the shift a. -/
theorem radialModeExponentialAmplitude_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ a t : ℝ, 0 ≤ t →
      |iteratedDeriv m (fun s => Real.exp (-2 * (n : ℝ) * (s - a)) * ((n : ℝ) + radialW s) ^ 2) t| ≤
        C * (n : ℝ) ^ (m + 2) * Real.exp (-2 * (n : ℝ) * (t - a)) := by
  have hAll := radialModeAmplitude_iteratedDeriv_bound
  choose A hA hAbound using hAll
  let B := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (2 : ℝ) ^ i * A (m - i)
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro i _
    have hh := hA (m - i)
    positivity
  refine ⟨B + 1, by linarith, ?_⟩
  intro n hn a t ht
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : ContDiff ℝ ∞ (fun s : ℝ => Real.exp (-2 * (n : ℝ) * (s - a))) := by fun_prop
  have hF : ContDiff ℝ ∞ (fun s : ℝ => ((n : ℝ) + radialW s) ^ 2) := by fun_prop
  change |iteratedDeriv m ((fun s : ℝ => Real.exp (-2 * (n : ℝ) * (s - a))) *
    (fun s : ℝ => ((n : ℝ) + radialW s) ^ 2)) t| ≤ _
  rw [iteratedDeriv_mul (hE.contDiffAt.of_le (by simp)) (hF.contDiffAt.of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), |(m.choose i : ℝ) *
        iteratedDeriv i (fun s : ℝ => Real.exp (-2 * (n : ℝ) * (s - a))) t *
        iteratedDeriv (m - i) (fun s : ℝ => ((n : ℝ) + radialW s) ^ 2) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * (2 : ℝ) ^ i * A (m - i)) *
        ((n : ℝ) ^ (m + 2) * Real.exp (-2 * (n : ℝ) * (t - a))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hAi := hA (m - i)
      have hN : (n : ℝ) ^ i ≤ (n : ℝ) ^ m := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) hi'
      have hN' : (n : ℝ) ^ i * (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) * (t - a)) ≤
          (n : ℝ) ^ (m + 2) * Real.exp (-2 * (n : ℝ) * (t - a)) := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (sq_nonneg _)) (Real.exp_pos _).le
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), radialModeExponential_iteratedDeriv_abs]
      calc
        _ ≤ (m.choose i : ℝ) * ((2 * (n : ℝ)) ^ i * Real.exp (-2 * (n : ℝ) * (t - a))) * (A (m - i) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hAbound (m - i) n hn t ht) (by positivity)
        _ = ((m.choose i : ℝ) * (2 : ℝ) ^ i * A (m - i)) *
            ((n : ℝ) ^ i * (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) * (t - a))) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)
    _ = B * (n : ℝ) ^ (m + 2) * Real.exp (-2 * (n : ℝ) * (t - a)) := by
      rw [← Finset.sum_mul]
      dsimp [B]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) (by positivity)) (Real.exp_pos _).le

/-- EVERY actual height derivative of each ORIGINAL reflected R1 summand
has a PROVED C_m*n^m exponential bound, uniform in all 0<c<1. -/
theorem selfForceReflectionTerm_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv m (selfForceReflectionTerm c n) t| ≤
        C * (n : ℝ) ^ m * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c)) := by
  obtain ⟨C,hC,hbound⟩ := radialModeExponentialAmplitude_iteratedDeriv_bound m
  refine ⟨5 * C, by positivity, ?_⟩
  intro c hc hc1 n hn t ht
  have he : selfForceReflectionTerm c n = (fun s =>
      (greenModeReflection c n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) *
        (Real.exp (-2 * (n : ℝ) * (s - Real.artanh c)) * ((n : ℝ) + radialW s) ^ 2)) := by
    funext s
    unfold selfForceReflectionTerm
    ring
  rw [he, iteratedDeriv_const_mul_field, abs_mul]
  have hnpos : (0 : ℝ) < n := by
    have hh : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc
    _ ≤ (5 / (n : ℝ) ^ 2) * (C * (n : ℝ) ^ (m + 2) * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c))) :=
      mul_le_mul (selfForceReflectionCoefficient_bound hc hc1 hn) (hbound n hn _ t ht) (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

/-- A PROVED summable majorant for each ACTUAL derivative order, common
to ALL source annulus parameters and the ENTIRE original tail t>=t0+1. -/
theorem selfForceReflectionTerm_iteratedDeriv_uniform_majorant (m : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ k : ℕ, ∀ t : ℝ,
      Real.artanh c + 1 ≤ t → ‖iteratedDeriv m (selfForceReflectionTerm c (k + 2)) t‖ ≤ b k := by
  obtain ⟨C,hC,hbound⟩ := selfForceReflectionTerm_iteratedDeriv_bound m
  let b := fun k : ℕ => C * (((k + 2 : ℕ) : ℝ) ^ m) * Real.exp (-2 * ((k + 2 : ℕ) : ℝ))
  have hq : ‖Real.exp (-2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := (summable_pow_mul_geometric_of_norm_lt_one m hq).mul_left C
  have hsub := hs.comp_injective (show Function.Injective (fun k : ℕ => k + 2) from fun i j h => Nat.add_right_cancel h)
  have hb : Summable b := by
    convert hsub using 1 <;> first | rfl |
      (funext k; dsimp [b, Function.comp_def];
        rw [show -2 * ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * (-2) by ring, Real.exp_nat_mul]; ring)
  refine ⟨b,hb, ?_⟩
  intro c hc hc1 k t ht
  have ht0 : 0 ≤ t := by have hh := Real.artanh_nonneg hc.le; linarith
  have he : Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * (t - Real.artanh c)) ≤
      Real.exp (-2 * ((k + 2 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 2))
      (show 0 ≤ t - Real.artanh c - 1 by linarith)
    nlinarith
  rw [Real.norm_eq_abs]
  exact (hbound c hc hc1 (k + 2) (by omega) t ht0).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

/-- Actual absolute summability of EVERY differentiated original series
on the full far-height tail; no summability assumption is supplied. -/
theorem selfForceReflectionTerm_iteratedDeriv_summable_norm (m : ℕ) {c t : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) :
    Summable (fun k : ℕ => ‖iteratedDeriv m (selfForceReflectionTerm c (k + 2)) t‖) := by
  obtain ⟨b,hb,hbound⟩ := selfForceReflectionTerm_iteratedDeriv_uniform_majorant m
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hbound c hc hc1 k t ht) hb

/-- Sums of genuine differentiated ORIGINAL summands; their equality to
derivatives of the actual original reflection series is proved below. -/
def selfForceReflectionJetSeries (m : ℕ) (c t : ℝ) : ℝ :=
  ∑' k : ℕ, iteratedDeriv m (selfForceReflectionTerm c (k + 2)) t

/-- Actual differentiation of EVERY differentiated original reflection
series, justified by the proved common majorant at the next order. -/
theorem selfForceReflectionJetSeries_hasDerivAt (m : ℕ) {c t : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 < t) :
    HasDerivAt (selfForceReflectionJetSeries m c) (selfForceReflectionJetSeries (m + 1) c t) t := by
  obtain ⟨b,hb,hbound⟩ := selfForceReflectionTerm_iteratedDeriv_uniform_majorant (m + 1)
  have hd (k : ℕ) (y : ℝ) : HasDerivAt (iteratedDeriv m (selfForceReflectionTerm c (k + 2)))
      (iteratedDeriv (m + 1) (selfForceReflectionTerm c (k + 2)) y) y := by
    rw [iteratedDeriv_succ]
    exact (ContDiff.differentiable_iteratedDeriv' m
      ((selfForceReflectionTerm_contDiff c (k + 2)).of_le (by simp)) y).hasDerivAt
  change HasDerivAt (fun y => ∑' k : ℕ, iteratedDeriv m (selfForceReflectionTerm c (k + 2)) y)
    (∑' k : ℕ, iteratedDeriv (m + 1) (selfForceReflectionTerm c (k + 2)) t) t
  apply hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioi (convex_Ioi (Real.artanh c + 1)).isPreconnected
    (fun k y _ => hd k y) _ ht
    (Summable.of_norm (selfForceReflectionTerm_iteratedDeriv_summable_norm m hc hc1 ht.le)) ht
  intro k y hy
  exact hbound c hc hc1 k y hy.le

/-- ALL-ORDERS actual infinite-series exchange for the ORIGINAL reflected
R1 series. Every local derivative identity is proved by induction; the
series is not replaced by a formal family of assigned derivative values. -/
theorem selfForceReflectionSeries_iteratedDeriv_eq (m : ℕ) {c t : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 < t) :
    iteratedDeriv m (selfForceReflectionSeries c) t = selfForceReflectionJetSeries m c t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    have he : iteratedDeriv m (selfForceReflectionSeries c) =ᶠ[𝓝 t] selfForceReflectionJetSeries m c := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact ih hy
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (selfForceReflectionJetSeries_hasDerivAt m hc hc1 ht).deriv

/-- The ACTUAL original reflection series decays at EVERY derivative order,
with a PROVED constant independent of c and t on the original far tail. -/
theorem selfForceReflectionSeries_iteratedDeriv_far_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ t : ℝ,
      Real.artanh c + 1 < t → |iteratedDeriv m (selfForceReflectionSeries c) t| ≤
        C * Real.exp (-4 * (t - Real.artanh c)) := by
  obtain ⟨C,hC,hbound⟩ := selfForceReflectionTerm_iteratedDeriv_bound m
  let b := fun k : ℕ => C * (((k + 2 : ℕ) : ℝ) ^ m) * Real.exp (-2 * (k : ℝ))
  have hq : ‖Real.exp (-2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one m hq).mul_left C).comp_injective
    (show Function.Injective (fun k : ℕ => k + 2) from fun i j h => Nat.add_right_cancel h)
  have hb : Summable b := by
    have heq : b = (fun k : ℕ => Real.exp 4 * (C *
        ((((k + 2 : ℕ) : ℝ) ^ m) * Real.exp (-2) ^ (k + 2)))) := by
      funext k
      dsimp [b]
      rw [← Real.exp_nat_mul]
      have he : Real.exp (-2 * (k : ℝ)) = Real.exp 4 * Real.exp (((k + 2 : ℕ) : ℝ) * (-2)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      ring
    rw [heq]
    exact hs.mul_left (Real.exp 4)
  have hb0 : 0 ≤ ∑' k : ℕ, b k := tsum_nonneg (fun k => by dsimp [b]; positivity)
  refine ⟨(∑' k : ℕ, b k) + 1, by linarith, ?_⟩
  intro c hc hc1 t ht
  have ht0 : 0 ≤ t := by have hh := Real.artanh_nonneg hc.le; linarith
  have hS := selfForceReflectionTerm_iteratedDeriv_summable_norm m hc hc1 ht.le
  have hterm (k : ℕ) : ‖iteratedDeriv m (selfForceReflectionTerm c (k + 2)) t‖ ≤
      Real.exp (-4 * (t - Real.artanh c)) * b k := by
    have he : Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * (t - Real.artanh c)) ≤
        Real.exp (-4 * (t - Real.artanh c)) * Real.exp (-2 * (k : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (show 0 ≤ t - Real.artanh c - 1 by linarith)
      push_cast
      nlinarith
    rw [Real.norm_eq_abs]
    calc
      _ ≤ C * (((k + 2 : ℕ) : ℝ) ^ m) *
          Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * (t - Real.artanh c)) := hbound c hc hc1 (k + 2) (by omega) t ht0
      _ ≤ C * (((k + 2 : ℕ) : ℝ) ^ m) *
          (Real.exp (-4 * (t - Real.artanh c)) * Real.exp (-2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp [b]; ring
  rw [selfForceReflectionSeries_iteratedDeriv_eq m hc hc1 ht]
  calc
    _ ≤ ∑' k : ℕ, ‖iteratedDeriv m (selfForceReflectionTerm c (k + 2)) t‖ := norm_tsum_le_tsum_norm hS
    _ ≤ ∑' k : ℕ, Real.exp (-4 * (t - Real.artanh c)) * b k :=
      hS.tsum_le_tsum hterm (hb.mul_left _)
    _ = Real.exp (-4 * (t - Real.artanh c)) * (∑' k : ℕ, b k) := tsum_mul_left
    _ ≤ _ := by nlinarith [Real.exp_pos (-4 * (t - Real.artanh c))]

end SteklovLean.Realization.Finite


