module

public import SteklovLean.Realization.Finite.BridgeRadialDerivative
public import SteklovLean.Realization.Finite.GreenDirectFarCubic

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite

/-- The radial potential term carries far-height decay even after taking
a difference, with a retained displacement factor. -/
theorem radialW_potential_increment_far_bound {a t s : ℝ} (ht : a ≤ t) (hs : a ≤ s) :
    |radialW s * (1 - radialW t ^ 2) - radialW s * (1 - radialW s ^ 2)| ≤
      8 * Real.exp (-2*a) * |t-s| := by
  have hsum : |radialW t + radialW s| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [radialW_abs_le_one t, radialW_abs_le_one s])
  have hid : radialW s * (1 - radialW t ^ 2) - radialW s * (1 - radialW s ^ 2) =
      -radialW s * (radialW t-radialW s) * (radialW t+radialW s) := by ring
  rw [hid, abs_mul, abs_mul, abs_neg]
  have h1 : |radialW s| * |radialW t-radialW s| ≤ 4*Real.exp (-2*a)*|t-s| := by
    calc
      _ ≤ 1 * (4*Real.exp (-2*a)*|t-s|) := mul_le_mul (radialW_abs_le_one s) (radialW_far_lipschitz ht hs) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hh := mul_le_mul h1 hsum (abs_nonneg _) (by positivity : 0 ≤ 4*Real.exp (-2*a)*|t-s|)
  nlinarith

/-- The potential factor itself has the same common far-height decay. -/
theorem radialW_potential_far_bound {a t s : ℝ} (ht : a ≤ t) :
    |radialW s * (1-radialW t^2)| ≤ 4*Real.exp (-2*a) := by
  have hp : 1-radialW t^2 = radialSech t^2 := by nlinarith [radialSech_sq_add_radialW_sq t]
  have he : Real.exp (-2*t) ≤ Real.exp (-2*a) := Real.exp_le_exp.mpr (by linarith)
  have hh : |1-radialW t^2| ≤ 4*Real.exp (-2*a) := by
    rw [hp,abs_of_nonneg (sq_nonneg _)]
    exact (radialSech_sq_exp_bound t).trans (by nlinarith)
  rw [abs_mul]
  calc
    _ ≤ 1*(4*Real.exp (-2*a)) := mul_le_mul (radialW_abs_le_one s) hh (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _

theorem green_direct_derivative_far_increment {n : ℕ} (hn : 2 ≤ n) (a t s : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) :
    |greenDirectDerivative n t s - greenDirectDerivative n s s| ≤
      12 * Real.exp (-2*a) * |t-s| / (n : ℝ) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  let E := Real.exp (-(n : ℝ) * |t-s|)
  let A := (n : ℝ) * ((n : ℝ) + (if t ≤ s then -radialW t else radialW t)) * (radialW t-radialW s)
  let B := radialW s * (1-radialW t^2)
  let C := radialW s * (1-radialW s^2)
  let D := 2 * (n : ℝ) * ((n : ℝ)^2-1)
  have hden : (n : ℝ)^3 ≤ D := greenHigher_denominator_ge_cube hn
  have hdp : 0 < D := lt_of_lt_of_le (pow_pos hnp 3) hden
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnp.le) (abs_nonneg _))
  have hEinc : |E-1| ≤ (n : ℝ)*|t-s| := by
    dsimp [E]
    simpa only [neg_mul] using (exp_neg_increment_bound (x := (n : ℝ)*|t-s|) (by positivity))
  have hv : |(if t ≤ s then -radialW t else radialW t)| ≤ 1 := by
    split_ifs <;> simpa only [abs_neg] using radialW_abs_le_one t
  have hfac : |(n : ℝ) + (if t ≤ s then -radialW t else radialW t)| ≤ 2 * (n : ℝ) := by
    have hh := abs_add_le (n : ℝ) (if t ≤ s then -radialW t else radialW t)
    rw [abs_of_pos hnp] at hh
    linarith
  have hA : |A| ≤ 8*(n : ℝ)^2*Real.exp (-2*a)*|t-s| := by
    dsimp [A]
    rw [abs_mul, abs_mul, abs_of_pos hnp]
    calc
      _ ≤ ((n : ℝ)*(2*(n : ℝ)))*(4*Real.exp (-2*a)*|t-s|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac hnp.le) (radialW_far_lipschitz ht hs)
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hBC : |B-C| ≤ 8*Real.exp (-2*a)*|t-s| := radialW_potential_increment_far_bound ht hs
  have hC : |C| ≤ 4*Real.exp (-2*a) := radialW_potential_far_bound hs
  have hid : E*(A+B)-C = E*A + E*(B-C) + (E-1)*C := by ring
  have hnum : |E*(A+B)-C| ≤ (8*(n : ℝ)^2 + 8 + 4*(n : ℝ))*Real.exp (-2*a)*|t-s| := by
    rw [hid]
    have hEA : |E*A| ≤ 8*(n : ℝ)^2*Real.exp (-2*a)*|t-s| := by
      rw [abs_mul, abs_of_nonneg hE0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hE1).trans hA
    have hEB : |E*(B-C)| ≤ 8*Real.exp (-2*a)*|t-s| := by
      rw [abs_mul, abs_of_nonneg hE0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hE1).trans hBC
    have hEC : |(E-1)*C| ≤ (4*(n : ℝ))*Real.exp (-2*a)*|t-s| := by
      rw [abs_mul]
      have hh := mul_le_mul hEinc hC (abs_nonneg _) (by positivity : 0 ≤ (n : ℝ)*|t-s|)
      nlinarith
    have ht := (abs_add_le (E*A + E*(B-C)) ((E-1)*C)).trans
      (add_le_add (abs_add_le (E*A) (E*(B-C))) le_rfl)
    nlinarith
  have heq : greenDirectDerivative n t s - greenDirectDerivative n s s = (E*(A+B)-C)/D := by
    dsimp [greenDirectDerivative, E, A, B, C, D]
    simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, one_mul, zero_add, sub_div]
  rw [heq, abs_div, abs_of_pos hdp]
  calc
    _ ≤ ((8*(n : ℝ)^2 + 8 + 4*(n : ℝ))*Real.exp (-2*a)*|t-s|) / D := div_le_div_of_nonneg_right hnum hdp.le
    _ ≤ ((12*(n : ℝ)^2)*Real.exp (-2*a)*|t-s|) / (n : ℝ)^3 := by
      apply (div_le_div_of_nonneg_right _ hdp.le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hnp 3) hden)
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith
    _ = _ := by field_simp <;> ring

/-- The actual radial derivative has square frequency decay together with
the common far-height exponential. -/
theorem green_direct_derivative_far_bound {n : ℕ} (hn : 2 ≤ n) (a t s : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) :
    |greenDirectDerivative n t s| ≤ 12*Real.exp (-2*a)/(n : ℝ)^2 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hden := greenHigher_denominator_ge_cube hn
  have hdp : 0 < 2 * (n : ℝ) * ((n : ℝ)^2-1) := lt_of_lt_of_le (pow_pos hnp 3) hden
  have hv : |(if t ≤ s then -radialW t else radialW t)| ≤ 1 := by
    split_ifs <;> simpa only [abs_neg] using radialW_abs_le_one t
  have hfac : |(n : ℝ) + (if t ≤ s then -radialW t else radialW t)| ≤ 2 * (n : ℝ) := by
    have hh := abs_add_le (n : ℝ) (if t ≤ s then -radialW t else radialW t)
    rw [abs_of_pos hnp] at hh
    linarith
  have hmain : |(n : ℝ) * ((n : ℝ) + (if t ≤ s then -radialW t else radialW t)) *
      (radialW t-radialW s)| ≤ 8*(n : ℝ)^2*Real.exp (-2*a)*|t-s| := by
    rw [abs_mul, abs_mul, abs_of_pos hnp]
    calc
      _ ≤ ((n : ℝ)*(2*(n : ℝ)))*(4*Real.exp (-2*a)*|t-s|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac hnp.le) (radialW_far_lipschitz ht hs)
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hpot := radialW_potential_far_bound (s := s) ht
  have hAmp : |(n : ℝ)*((n : ℝ)+(if t ≤ s then -radialW t else radialW t))*(radialW t-radialW s) +
      radialW s*(1-radialW t^2)| ≤ 8*(n : ℝ)^2*Real.exp (-2*a)*|t-s| + 4*Real.exp (-2*a) :=
    (abs_add_le _ _).trans (add_le_add hmain hpot)
  have hE0 : 0 ≤ Real.exp (-(n : ℝ)*|t-s|) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(n : ℝ)*|t-s|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnp.le) (abs_nonneg _))
  have hweighted : Real.exp (-(n : ℝ)*|t-s|) *
      |(n : ℝ)*((n : ℝ)+(if t ≤ s then -radialW t else radialW t))*(radialW t-radialW s) +
        radialW s*(1-radialW t^2)| ≤ 12*(n : ℝ)*Real.exp (-2*a) := by
    calc
      _ ≤ Real.exp (-(n : ℝ)*|t-s|) * (8*(n : ℝ)^2*Real.exp (-2*a)*|t-s| + 4*Real.exp (-2*a)) :=
        mul_le_mul_of_nonneg_left hAmp hE0
      _ = (Real.exp (-2*a)) * (8*(n : ℝ)*((n : ℝ)*|t-s| *Real.exp (-(n : ℝ)*|t-s|)) + 4*Real.exp (-(n : ℝ)*|t-s|)) := by ring
      _ ≤ _ := by
        have hh := green_damped_displacement_bound (n : ℝ) |t-s|
        have hb : 8*(n : ℝ)*((n : ℝ)*|t-s| *Real.exp (-(n : ℝ)*|t-s|)) + 4*Real.exp (-(n : ℝ)*|t-s|) ≤ 12*(n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*(n : ℝ) by positivity)
          nlinarith
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb (Real.exp_pos (-2*a)).le
  unfold greenDirectDerivative
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hdp]
  calc
    _ ≤ (12*(n : ℝ)*Real.exp (-2*a))/(2*(n : ℝ)*((n : ℝ)^2-1)) := div_le_div_of_nonneg_right hweighted hdp.le
    _ ≤ (12*(n : ℝ)*Real.exp (-2*a))/(n : ℝ)^3 := div_le_div_of_nonneg_left (by positivity) (pow_pos hnp 3) hden
    _ = _ := by field_simp

end SteklovLean.Realization.Finite


