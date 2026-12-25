module

public import SteklovLean.Realization.Analytic.FilledGreenSingularDecomposition

@[expose] public section

/-! A real hyperbolic formula for the cylindrical logarithmic singularity.
It exposes the precise denominator needed for quantitative variation bounds. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Filter Set Topology

theorem filledGreenLogSingularReal_argument_sq_eq_hyperbolic
    (t s θ : ℝ) :
    ‖1 - Complex.exp (⟨-|t-s|, θ⟩ : ℂ)‖ ^ 2 =
      2 * Real.exp (-|t-s|) * (Real.cosh (t-s) - Real.cos θ) := by
  let h := |t-s|
  have hnormSq : ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ ^ 2 =
      1 + Real.exp (-h) ^ 2 - 2 * Real.exp (-h) * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    have hexp : Complex.normSq (Complex.exp (⟨-h, θ⟩ : ℂ)) = Real.exp (-h) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    have hcross : (1 * starRingEnd ℂ (Complex.exp (⟨-h, θ⟩ : ℂ))).re =
        Real.exp (-h) * Real.cos θ := by
      simp [Complex.exp_re]
    rw [Complex.normSq_one, hexp, hcross]
    ring
  have hexp : Real.exp h * Real.exp (-h) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = 1 + Real.exp (-h) ^ 2 - 2 * Real.exp (-h) * Real.cos θ := hnormSq
    _ = 2 * Real.exp (-h) * (Real.cosh h - Real.cos θ) := by
      rw [Real.cosh_eq]
      nlinarith [hexp]
    _ = 2 * Real.exp (-|t-s|) * (Real.cosh (t-s) - Real.cos θ) := by
      simp [h, Real.cosh_abs]


/-- The chord lower bound remains uniform on any fixed bounded radial range.
The constant records that range instead of silently restricting the radial
gap to at most one. -/
theorem log_argument_coordinate_lower_height {h H θ : ℝ}
    (hh : 0 ≤ h) (hhH : h ≤ H)
    (hθ : |θ| ≤ Real.pi) :
    max h |θ| ≤ (Real.exp H + Real.pi) *
      ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := by
  have hr := log_argument_radial_lower (θ := θ) hh
  have ha := log_argument_angle_lower (h := h) hh hθ
  have hEH : 0 < Real.exp H := Real.exp_pos H
  have hexp : 1 ≤ Real.exp (H - h) :=
    Real.one_le_exp_iff.mpr (sub_nonneg.mpr hhH)
  have hexpEq : Real.exp H * Real.exp (-h) = Real.exp (H - h) := by
    rw [← Real.exp_add]
    congr 1
  have hrad : h ≤ Real.exp H *
      ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := by
    have hm := mul_le_mul_of_nonneg_left hr hEH.le
    have hm' : h * Real.exp (H - h) ≤ Real.exp H *
        ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := by
      calc
        h * Real.exp (H - h) = h * (Real.exp H * Real.exp (-h)) := by
          rw [hexpEq]
        _ = Real.exp H * (h * Real.exp (-h)) := by ring
        _ ≤ _ := hm
    calc
      h = h * 1 := by ring
      _ ≤ h * Real.exp (H - h) := mul_le_mul_of_nonneg_left hexp hh
      _ ≤ _ := hm'
  have hangle : |θ| ≤ Real.pi *
      ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := by
    simpa only [mul_comm] using (div_le_iff₀ Real.pi_pos).mp ha
  have hnonneg : 0 ≤ ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := norm_nonneg _
  apply max_le
  · calc
      h ≤ Real.exp H * ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := hrad
      _ ≤ (Real.exp H + Real.pi) *
          ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := by
        exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hnonneg
  · calc
      |θ| ≤ Real.pi * ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := hangle
      _ ≤ (Real.exp H + Real.pi) *
          ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ := by
        exact mul_le_mul_of_nonneg_right (by linarith [hEH]) hnonneg

/-- A denominator lower bound on a fixed-height strip, derived from the
physical chord and valid for every `0 ≤ h ≤ H`. -/
theorem filledGreenLogSingularReal_hyperbolic_denominator_lower_height
    {h H θ : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H)
    (hθ : |θ| ≤ Real.pi) :
    (max h |θ|) ^ 2 ≤
      2 * (Real.exp H + Real.pi) ^ 2 * (Real.cosh h - Real.cos θ) := by
  let δ := max h |θ|
  let C := Real.exp H + Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; exact le_trans hh (le_max_left _ _)
  have hD : 0 ≤ Real.cosh h - Real.cos θ := by
    have hc := Real.one_le_cosh h
    linarith [Real.cos_le_one θ]
  have hArg := log_argument_coordinate_lower_height hh hhH hθ
  have hArgSq : δ ^ 2 ≤ (C *
      ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖) ^ 2 := by
    dsimp [δ, C] at hArg ⊢
    have hm : 0 ≤ max h |θ| := le_trans hh (le_max_left _ _)
    nlinarith [mul_self_le_mul_self hm hArg]
  have hnormSq : ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ ^ 2 =
      2 * Real.exp (-h) * (Real.cosh h - Real.cos θ) := by
    simpa [abs_of_nonneg hh] using
      filledGreenLogSingularReal_argument_sq_eq_hyperbolic h 0 θ
  have hexp : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    (max h |θ|) ^ 2 ≤ (C *
        ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖) ^ 2 := by
      simpa [δ] using hArgSq
    _ = C ^ 2 * ‖1 - Complex.exp (⟨-h, θ⟩ : ℂ)‖ ^ 2 := by ring
    _ = C ^ 2 * (2 * Real.exp (-h) *
        (Real.cosh h - Real.cos θ)) := by rw [hnormSq]
    _ ≤ 2 * C ^ 2 * (Real.cosh h - Real.cos θ) := by
      nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) hD,
        mul_nonneg (sq_nonneg C)
          (mul_nonneg (sub_nonneg.mpr hexp) hD)]


/-- The exact cylindrical chord is bounded above by twice the maximum of its
radial and angular coordinates. -/
theorem filledGreenLogSingularReal_chord_le_two_radial_angle_gap
    {h θ : ℝ} (hh : 0 ≤ h) :
    ‖(1 : ℂ) - Complex.exp (⟨-h, θ⟩ : ℂ)‖ ≤ 2 * max h |θ| := by
  have hExp : Real.exp (-h) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hrad : |1 - Real.exp (-h)| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hExp)]
    have h := Real.one_sub_le_exp_neg h
    linarith
  have hpair : (⟨-h, θ⟩ : ℂ) = Complex.ofReal (-h) + Complex.I * θ := by
    apply Complex.ext <;> simp
  have hExpPair : Complex.exp (⟨-h, θ⟩ : ℂ) =
      (Real.exp (-h) : ℂ) * Complex.exp (Complex.I * θ) := by
    rw [hpair, Complex.exp_add]
    simp
  calc
    ‖(1 : ℂ) - Complex.exp (⟨-h, θ⟩ : ℂ)‖ =
        ‖(1 - Real.exp (-h) : ℂ) +
          (Real.exp (-h) : ℂ) * (1 - Complex.exp (Complex.I * θ))‖ := by
      rw [hExpPair]
      congr 1
      push_cast
      ring
    _ ≤ ‖(1 - Real.exp (-h) : ℂ)‖ +
        ‖(Real.exp (-h) : ℂ) * (1 - Complex.exp (Complex.I * θ))‖ := norm_add_le _ _
    _ = |1 - Real.exp (-h)| + Real.exp (-h) *
        ‖1 - Complex.exp (Complex.I * θ)‖ := by
      have hnormR : ‖(1 : ℂ) - (Real.exp (-h) : ℂ)‖ = |1-Real.exp (-h)| := by
        have heq : (1 : ℂ) - (Real.exp (-h) : ℂ) =
            ((1-Real.exp (-h) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [heq, Complex.norm_real]
        simp [Real.norm_eq_abs]
      rw [hnormR, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_pos _).le]
    _ ≤ h + |θ| := by
      have ht : ‖1 - Complex.exp (Complex.I * θ)‖ ≤ |θ| := by
        simpa [norm_sub_rev, Real.norm_eq_abs] using
          Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      apply add_le_add hrad
      calc
        Real.exp (-h) * ‖1 - Complex.exp (Complex.I * θ)‖ ≤
            Real.exp (-h) * |θ| := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
        _ ≤ 1 * |θ| := mul_le_mul_of_nonneg_right hExp (abs_nonneg θ)
        _ = |θ| := one_mul _
    _ ≤ 2 * max h |θ| := by
      have h1 := le_max_left h |θ|
      have h2 := le_max_right h |θ|
      linarith

/-- Near the diagonal, the logarithm of the exact cylindrical chord differs
from the logarithm of the max-coordinate distance by an explicit bounded
constant. The lower chord bound comes from the hyperbolic formula, so the
cylindrical exponential kernel is retained. -/
theorem filledGreenLogSingularReal_abs_le_log_radial_angle_distance_local
    {h θ : ℝ} (hh : 0 ≤ h) (hhπ : h ≤ Real.pi)
    (hθ : |θ| ≤ Real.pi) (hsep : max h |θ| ≠ 0) :
    |filledGreenLogSingularReal h 0 θ| ≤
      |Real.log (max h |θ|)| +
        (Real.log (Real.exp Real.pi + Real.pi) + Real.pi/2 + Real.log 2) := by
  let δ : ℝ := max h |θ|
  let C : ℝ := Real.exp Real.pi + Real.pi
  let N : ℝ := ‖(1 : ℂ) - Complex.exp (⟨-h, θ⟩ : ℂ)‖
  have hδnonneg : 0 ≤ δ := le_trans hh (le_max_left _ _)
  have hδpos : 0 < δ := lt_of_le_of_ne hδnonneg (Ne.symm hsep)
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hCge : 1 ≤ C := by
    dsimp [C]
    have := Real.one_le_exp (le_of_lt Real.pi_pos)
    linarith [Real.pi_pos]
  have hDpos : 0 < Real.cosh h - Real.cos θ := by
    have hden := filledGreenLogSingularReal_hyperbolic_denominator_lower_height
      (h := h) (H := Real.pi) (θ := θ) hh hhπ hθ
    have hC' : 0 < Real.exp Real.pi + Real.pi := by positivity
    nlinarith [hden, sq_pos_of_pos hδpos, sq_pos_of_pos hC']
  have hnormSq : N ^ 2 =
      2 * Real.exp (-h) * (Real.cosh h - Real.cos θ) := by
    simpa [N, abs_of_nonneg hh] using
      filledGreenLogSingularReal_argument_sq_eq_hyperbolic h 0 θ
  have hNpos : 0 < N := by
    have hs : 0 < N ^ 2 := by rw [hnormSq]; positivity
    dsimp [N]
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (⟨-h, θ⟩ : ℂ))]
  have hupperN : N ≤ 2 * δ := by
    dsimp [N, δ]
    exact filledGreenLogSingularReal_chord_le_two_radial_angle_gap hh
  have hden := filledGreenLogSingularReal_hyperbolic_denominator_lower_height
    (h := h) (H := Real.pi) (θ := θ) hh hhπ hθ
  have hExpUpper : Real.exp h ≤ Real.exp Real.pi := Real.exp_le_exp.mpr hhπ
  have hnormLowerSq : δ^2 ≤ C^2 * Real.exp Real.pi * N^2 := by
    have hexpcancel : Real.exp h * Real.exp (-h) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hscale : C^2 * Real.exp h *
        (2 * Real.exp (-h) * (Real.cosh h - Real.cos θ)) =
        2 * C^2 * (Real.cosh h - Real.cos θ) := by
      calc
        _ = 2 * C^2 * (Real.cosh h - Real.cos θ) *
            (Real.exp h * Real.exp (-h)) := by ring
        _ = _ := by rw [hexpcancel, mul_one]
    calc
      δ^2 ≤ 2 * C^2 * (Real.cosh h - Real.cos θ) := by simpa [δ, C] using hden
      _ = C^2 * Real.exp h * N^2 := by
        rw [hnormSq]
        exact hscale.symm
      _ ≤ C^2 * Real.exp Real.pi * N^2 := by
        calc
          C^2 * Real.exp h * N^2 = C^2 * (Real.exp h * N^2) := by ring
          _ ≤ C^2 * (Real.exp Real.pi * N^2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hExpUpper (sq_nonneg N)) (sq_nonneg C)
          _ = C^2 * Real.exp Real.pi * N^2 := by ring
  have hexpHalf : Real.exp (Real.pi/2)^2 = Real.exp Real.pi := by
    calc
      Real.exp (Real.pi/2)^2 = Real.exp (Real.pi/2) * Real.exp (Real.pi/2) := by ring
      _ = Real.exp (Real.pi/2 + Real.pi/2) := (Real.exp_add _ _).symm
      _ = Real.exp Real.pi := by congr 1 <;> ring
  have hprodnonneg : 0 ≤ C * Real.exp (Real.pi/2) * N := by positivity
  have hprod : δ ≤ C * Real.exp (Real.pi/2) * N := by
    have hsq : δ^2 ≤ (C * Real.exp (Real.pi/2) * N)^2 := by
      rw [show (C * Real.exp (Real.pi/2) * N)^2 =
        C^2 * Real.exp (Real.pi/2)^2 * N^2 by ring, hexpHalf]
      exact hnormLowerSq
    nlinarith [hδnonneg, hprodnonneg, hsq]
  have hloglower : Real.log δ - (Real.log C + Real.pi/2) ≤ Real.log N := by
    have h := Real.log_le_log hδpos hprod
    rw [Real.log_mul (ne_of_gt (mul_pos hCpos (Real.exp_pos _))) hNpos.ne',
      Real.log_mul hCpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  have hlogupper : Real.log N ≤ Real.log 2 + Real.log δ := by
    have h := Real.log_le_log hNpos hupperN
    rw [Real.log_mul (by norm_num) hδpos.ne'] at h
    linarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hCge
  have hlogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogdiff : |Real.log N - Real.log δ| ≤ Real.log C + Real.pi/2 + Real.log 2 := by
    rw [abs_le]
    constructor <;> linarith [hloglower, hlogupper, hlogC, hlogTwo]
  have hK : filledGreenLogSingularReal h 0 θ = Real.log N := by
    simp [N, filledGreenLogSingularReal, abs_of_nonneg hh]
  rw [hK]
  calc
    |Real.log N| = |(Real.log N - Real.log δ) + Real.log δ| := by congr 1 <;> ring
    _ ≤ |Real.log N - Real.log δ| + |Real.log δ| := abs_add_le _ _
    _ ≤ |Real.log δ| + (Real.log C + Real.pi/2 + Real.log 2) := by
      linarith [hlogdiff]
    _ = _ := by simp [C]; ring

/-- Extend the logarithmic comparison to every radial gap. Beyond height `π`
the exact cylindrical chord stays uniformly separated from zero, so its
logarithm is bounded independently of the radial coordinate. -/
theorem filledGreenLogSingularReal_abs_le_log_radial_angle_distance
    {h θ : ℝ} (hh : 0 ≤ h) (hθ : |θ| ≤ Real.pi)
    (hsep : max h |θ| ≠ 0) :
    |filledGreenLogSingularReal h 0 θ| ≤
      |Real.log (max h |θ|)| +
        (Real.log (Real.exp Real.pi + Real.pi) + Real.pi/2 + Real.log 2) +
        (-Real.log (1-Real.exp (-Real.pi)) + Real.log 2) := by
  let δ : ℝ := max h |θ|
  let N : ℝ := ‖(1 : ℂ) - Complex.exp (⟨-h, θ⟩ : ℂ)‖
  have hlocal : h ≤ Real.pi → |filledGreenLogSingularReal h 0 θ| ≤
      |Real.log δ| + (Real.log (Real.exp Real.pi + Real.pi)+Real.pi/2+Real.log 2) := by
    intro hhπ
    exact filledGreenLogSingularReal_abs_le_log_radial_angle_distance_local
      hh hhπ hθ hsep
  have hfar : Real.pi ≤ h →
      |filledGreenLogSingularReal h 0 θ| ≤
        |Real.log δ| + (-Real.log (1-Real.exp (-Real.pi)) + Real.log 2) := by
    intro hπ
    have hdeltaPos : 0 < δ := by
      dsimp [δ]
      exact lt_of_lt_of_le Real.pi_pos (le_max_of_le_left hπ)
    have hExpPi : Real.exp (-Real.pi) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [Real.pi_pos]
    have hbasepos : 0 < 1-Real.exp (-Real.pi) := by linarith
    have hExpH : Real.exp (-h) ≤ Real.exp (-Real.pi) :=
      Real.exp_le_exp.mpr (by linarith)
    have hNlower : 1-Real.exp (-Real.pi) ≤ N := by
      have hnorm := abs_norm_sub_norm_le (1:ℂ) (Complex.exp (⟨-h,θ⟩:ℂ))
      rw [norm_one, Complex.norm_exp] at hnorm
      have hsub : 1-Real.exp (-h) ≤ |1-Real.exp (-h)| := le_abs_self _
      dsimp [N]
      linarith
    have hNupper : N ≤ 2 := by
      have hnorm := norm_sub_le (1:ℂ) (Complex.exp (⟨-h,θ⟩:ℂ))
      rw [norm_one, Complex.norm_exp] at hnorm
      dsimp [N]
      have he : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hNpos : 0 < N := lt_of_lt_of_le hbasepos hNlower
    have hloglower : Real.log (1-Real.exp (-Real.pi)) ≤ Real.log N :=
      Real.log_le_log hbasepos hNlower
    have hlogupper : Real.log N ≤ Real.log 2 := Real.log_le_log hNpos hNupper
    have hbasele : 1-Real.exp (-Real.pi) ≤ 1 := by
      linarith [Real.exp_pos (-Real.pi)]
    have hlogbase : Real.log (1-Real.exp (-Real.pi)) ≤ 0 := by
      simpa using Real.log_le_log hbasepos hbasele
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have habsN : |Real.log N| ≤ -Real.log (1-Real.exp (-Real.pi))+Real.log 2 := by
      rw [abs_le]
      constructor <;> linarith [hloglower,hlogupper,hlogbase,hlog2]
    have hδone : 1 ≤ δ := by
      have hpi1 : 1 ≤ Real.pi := by nlinarith [Real.one_le_pi_div_two]
      exact le_trans hpi1 (le_trans hπ (le_max_left h |θ|))
    have hlogδ : 0 ≤ Real.log δ := Real.log_nonneg hδone
    have hK : filledGreenLogSingularReal h 0 θ = Real.log N := by
      simp [N, filledGreenLogSingularReal, abs_of_nonneg hh]
    rw [hK]
    rw [abs_of_nonneg hlogδ]
    linarith [habsN]
  have hnearNonneg :
      0 ≤ Real.log (Real.exp Real.pi + Real.pi) + Real.pi/2 + Real.log 2 := by
    have hCge : 1 ≤ Real.exp Real.pi + Real.pi := by
      have := Real.one_le_exp (le_of_lt Real.pi_pos)
      linarith [Real.pi_pos]
    have hlogC := Real.log_nonneg hCge
    have hlog2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    positivity
  have hfarNonneg :
      0 ≤ -Real.log (1-Real.exp (-Real.pi)) + Real.log 2 := by
    have hbase : 0 < 1-Real.exp (-Real.pi) := by
      have hExpPi : Real.exp (-Real.pi) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith [Real.pi_pos]
      linarith
    have hbasele : 1-Real.exp (-Real.pi) ≤ 1 := by
      linarith [Real.exp_pos (-Real.pi)]
    have hlogbase : Real.log (1-Real.exp (-Real.pi)) ≤ 0 := by
      simpa using Real.log_le_log hbase hbasele
    have hlog2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    linarith
  rcases le_total h Real.pi with hhπ | hπ
  · have hlocal' : |filledGreenLogSingularReal h 0 θ| ≤
      |Real.log (max h |θ|)| +
        (Real.log (Real.exp Real.pi + Real.pi) + Real.pi/2 + Real.log 2) := by
      simpa [δ] using hlocal hhπ
    exact hlocal'.trans (by linarith [hfarNonneg])
  · have hfarBound := hfar hπ
    have hfar' : |filledGreenLogSingularReal h 0 θ| ≤
        |Real.log (max h |θ|)| +
          (-Real.log (1-Real.exp (-Real.pi)) + Real.log 2) := by
      simpa [δ] using hfarBound
    linarith [hfar', hnearNonneg]

/-- The radial arguments of the cylindrical logarithmic singularity enter
only through their absolute separation. -/
theorem filledGreenLogSingularReal_eq_radialGap (t s θ : ℝ) :
    filledGreenLogSingularReal t s θ =
      filledGreenLogSingularReal |t-s| 0 θ := by
  simp [filledGreenLogSingularReal]


/-- Compare the exact cylindrical logarithmic singularity with the logarithm
of the quotient-cylinder distance. The angular representative is chosen by
the quotient itself, so the estimate also covers pairs whose representatives
lie on opposite sides of the angular seam. At the diagonal this uses Lean's
totalized value `Real.log 0 = 0`. -/
theorem filledGreenLogSingularOnCircle_abs_le_quotient_log_distance
    (t s : ℝ) (θ φ : AddCircle (2 * Real.pi)) :
    |filledGreenLogSingularOnCircle t s (θ - φ)| ≤
      |Real.log (dist (t, θ) (s, φ))| +
        (Real.log (Real.exp Real.pi + Real.pi) + Real.pi/2 + Real.log 2) +
        (-Real.log (1-Real.exp (-Real.pi)) + Real.log 2) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hC1 : 0 ≤ Real.log (Real.exp Real.pi + Real.pi) + Real.pi/2 + Real.log 2 := by
    have ha : 1 ≤ Real.exp Real.pi + Real.pi := by
      have h := Real.one_le_exp (le_of_lt Real.pi_pos)
      linarith [Real.pi_pos]
    have hlog := Real.log_nonneg ha
    have hlog2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    linarith [Real.pi_pos]
  have hExpPi : Real.exp (-Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hbasePos : 0 < 1-Real.exp (-Real.pi) := by linarith
  have hbaseLe : 1-Real.exp (-Real.pi) ≤ 1 := by linarith [Real.exp_pos (-Real.pi)]
  have hlogBase : Real.log (1-Real.exp (-Real.pi)) ≤ 0 := by
    simpa using Real.log_le_log hbasePos hbaseLe
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  have hC2 : 0 ≤ -Real.log (1-Real.exp (-Real.pi)) + Real.log 2 := by linarith
  have hC : 0 ≤ (Real.log (Real.exp Real.pi + Real.pi) + Real.pi/2 + Real.log 2) +
      (-Real.log (1-Real.exp (-Real.pi)) + Real.log 2) := by linarith
  by_cases hne : (t, θ) ≠ (s, φ)
  · let u := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (θ - φ)).val
    have huLow : -Real.pi < u := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (θ-φ)).property.1
    have huHigh : u ≤ -Real.pi + 2*Real.pi := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (θ-φ)).property.2
    have huAbs : |u| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> dsimp [u] at * <;> linarith [Real.pi_pos]
    have hucoe : (u : AddCircle (2*Real.pi)) = θ-φ := AddCircle.coe_equivIoc
    have huAbs' : |u| ≤ |2*Real.pi| / 2 := by
      rw [abs_of_pos (by positivity : 0 < 2*Real.pi)]
      nlinarith [huAbs]
    have hunorm : ‖(u : AddCircle (2*Real.pi))‖=|u| :=
      (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity : 2*Real.pi≠0)).mpr huAbs'
    have hdist : dist (t,θ) (s,φ)=max |t-s| |u| := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, ← hucoe, hunorm]
    have hdistpos : 0 < dist (t,θ) (s,φ) := dist_pos.mpr hne
    have hδpos : 0 < max |t-s| |u| := by rw [← hdist]; exact hdistpos
    have hkernel : filledGreenLogSingularOnCircle t s (θ-φ) =
        filledGreenLogSingularReal |t-s| 0 u := by
      rw [← hucoe, filledGreenLogSingularOnCircle_coe, filledGreenLogSingularReal_eq_radialGap]
    have hglobal := filledGreenLogSingularReal_abs_le_log_radial_angle_distance
      (abs_nonneg (t-s)) huAbs (ne_of_gt hδpos)
    calc
      |filledGreenLogSingularOnCircle t s (θ-φ)| = |filledGreenLogSingularReal |t-s| 0 u| := by rw [hkernel]
      _ ≤ |Real.log (max |t-s| |u|)| +
          (Real.log (Real.exp Real.pi + Real.pi) + Real.pi/2 + Real.log 2) +
          (-Real.log (1-Real.exp (-Real.pi)) + Real.log 2) := hglobal
      _ = _ := by rw [← hdist]
  · have hEq : (t, θ) = (s, φ) := by
      by_contra hneq
      exact hne hneq
    have hts : t = s := congrArg Prod.fst hEq
    have hθ : θ = φ := congrArg Prod.snd hEq
    subst s
    subst φ
    have hK0 : filledGreenLogSingularReal t t 0 = 0 := by
      unfold filledGreenLogSingularReal
      have harg : (⟨-|t-t|, (0:ℝ)⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
      rw [harg, Complex.exp_zero]
      simp
    have hc : ((0:ℝ) : AddCircle (2*Real.pi)) = (0 : AddCircle (2*Real.pi)) := by simp
    have hz : filledGreenLogSingularOnCircle t t (0 : AddCircle (2*Real.pi)) = 0 := by
      rw [← hc, filledGreenLogSingularOnCircle_coe, hK0]
    simp only [sub_self]
    rw [hz]
    simp only [dist_self, Real.log_zero, abs_zero, zero_add]
    exact hC


end Steklov.Realization.Analytic
