module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.CylinderGreenField

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology Distributions
namespace SteklovLean.Realization.Finite

theorem integer_cosine_full_turn_integral (n : ℤ) :
    (∫ φ : ℝ in 0..2 * Real.pi, Real.cos ((n : ℝ) * φ)) =
      if n = 0 then 2 * Real.pi else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [ite_eq_right hn, intervalIntegral.integral_comp_mul_left Real.cos hn', integral_cos]
    have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      simpa only [sub_zero, Real.sin_zero, neg_zero] using Real.sin_int_mul_two_pi_sub 0 n
    simp only [mul_zero, Real.sin_zero, hs, sub_self, smul_zero]

/-- Actual full-turn orthogonality, with the positive-mode π normalization. -/
theorem positive_cosine_product_integral (m n : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi,
      Real.cos (((m + 1 : ℕ) : ℝ) * φ) * Real.cos (((n + 1 : ℕ) : ℝ) * φ)) =
      if m = n then Real.pi else 0 := by
  let a : ℤ := (m + 1 : ℕ)
  let b : ℤ := (n + 1 : ℕ)
  have he : (fun φ : ℝ => Real.cos (((m + 1 : ℕ) : ℝ) * φ) *
      Real.cos (((n + 1 : ℕ) : ℝ) * φ)) = fun φ : ℝ =>
        (Real.cos (((a + b : ℤ) : ℝ) * φ) + Real.cos (((a - b : ℤ) : ℝ) * φ)) / 2 := by
    funext φ
    dsimp only [a, b]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  have hp : a + b ≠ 0 := by dsimp [a, b]; omega
  have hd : a - b = 0 ↔ m = n := by dsimp [a, b]; omega
  have hcont (k : ℤ) : IntervalIntegrable (fun φ : ℝ => Real.cos ((k : ℝ) * φ))
      volume 0 (2 * Real.pi) := by
    have h : Continuous (fun φ : ℝ => Real.cos ((k : ℝ) * φ)) := by fun_prop
    exact h.intervalIntegrable _ _
  rw [he, intervalIntegral.integral_div, intervalIntegral.integral_add (hcont (a + b)) (hcont (a - b)),
    integer_cosine_full_turn_integral, integer_cosine_full_turn_integral, ite_eq_right hp]
  simp only [hd]
  split_ifs <;> ring

/-- Exact Fourier projection of the COMPLETE actual naturally ordered
nonzero Green field, not a projection of a finite partial sum. -/
theorem greenAngleNonzeroSum_cosine_projection {c t s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) (hne : t ≠ s) (n : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi, greenAngleNonzeroSum c t s (φ : Real.Angle) *
      Real.cos (((n + 1 : ℕ) : ℝ) * φ)) = 2 * Real.pi * robinGreenCoefficient c (n + 1) t s := by
  let F : ℕ → ℝ → ℝ := fun k φ =>
    (2 * robinGreenCoefficient c (k + 1) t s * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) *
      Real.cos (((n + 1 : ℕ) : ℝ) * φ)
  let b : ℕ → ℝ := fun k => 2 * |robinGreenCoefficient c (k + 1) t s|
  have hb : Summable b := by
    have ha : Summable (fun k : ℕ => |robinGreenCoefficient c k t s|) := by
      simpa only [mul_zero, Real.cos_zero, mul_one] using
        greenFourier_modes_absolutely_summable hc hc1 ht hs hne 0
    exact (ha.comp_injective Nat.succ_injective).mul_left 2
  have hbound : ∀ k φ, ‖F k φ‖ ≤ b k := by
    intro k φ
    rw [Real.norm_eq_abs]
    dsimp only [F, b]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  have hactual : ∀ φ : ℝ, HasSum (fun k => F k φ)
      (greenAngleNonzeroSum c t s (φ : Real.Angle) * Real.cos (((n + 1 : ℕ) : ℝ) * φ)) := by
    intro φ
    have hs' : HasSum (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
        Real.cos (((k + 1 : ℕ) : ℝ) * φ)) (greenAngleNonzeroSum c t s (φ : Real.Angle)) := by
      have ha : Summable (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
          Real.cos (((k + 1 : ℕ) : ℝ) * φ)) := by
        apply hb.of_norm_bounded
        intro k
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      have hcnd : HasSum (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
          Real.cos (((k + 1 : ℕ) : ℝ) * φ)) (∑' k : ℕ, 2 * robinGreenCoefficient c (k + 1) t s *
          Real.cos (((k + 1 : ℕ) : ℝ) * φ)) (SummationFilter.conditional ℕ) :=
        ha.hasSum.mono_left (SummationFilter.le_atTop (L := SummationFilter.conditional ℕ))
      have hsource := greenAngleNonzeroSum_hasSum hc hc1 ht hs (φ : Real.Angle) (Or.inl hne)
      have he : (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
          Real.Angle.cos ((k + 1) • (φ : Real.Angle))) = fun k : ℕ =>
            2 * robinGreenCoefficient c (k + 1) t s * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
        funext k
        rw [angle_harmonic_cos_coe]
      rw [he] at hsource
      rw [← hcnd.unique hsource]
      exact ha.hasSum
    exact hs'.mul_right _
  have hi : HasSum (fun k => ∫ φ : ℝ in 0..2 * Real.pi, F k φ)
      (∫ φ : ℝ in 0..2 * Real.pi, greenAngleNonzeroSum c t s (φ : Real.Angle) *
        Real.cos (((n + 1 : ℕ) : ℝ) * φ)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => b k)
    · intro k
      exact ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall (fun φ _ => hbound k φ)
    · exact Filter.Eventually.of_forall (fun _ _ => hb)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall (fun φ _ => hactual φ)
  have he : (fun k => ∫ φ : ℝ in 0..2 * Real.pi, F k φ) =
      fun k : ℕ => if k = n then 2 * Real.pi * robinGreenCoefficient c (n + 1) t s else 0 := by
    funext k
    dsimp only [F]
    conv_lhs =>
      arg 1
      ext φ
      rw [mul_assoc (2 * robinGreenCoefficient c (k + 1) t s)]
    change (∫ φ : ℝ in 0..2 * Real.pi, (2 * robinGreenCoefficient c (k + 1) t s) *
      (Real.cos (((k + 1 : ℕ) : ℝ) * φ) * Real.cos (((n + 1 : ℕ) : ℝ) * φ))) = _
    rw [intervalIntegral.integral_const_mul, positive_cosine_product_integral]
    split_ifs with hk
    · subst k
      ring
    · ring
  rw [he] at hi
  simpa only [tsum_ite_eq] using hi.tsum_eq.symm


end SteklovLean.Realization.Finite


