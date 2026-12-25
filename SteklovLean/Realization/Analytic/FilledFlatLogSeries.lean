module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import SteklovLean.Realization.Analytic.FilledGreenAngularRemainder
public import SteklovLean.Realization.Analytic.Holder.HigherCircleHolder
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection

@[expose] public section

/-! The logarithmic flat high-frequency series, with modes zero and one
removed explicitly. The open disk hypothesis corresponds to distinct
radial coordinates; no boundary convergence is asserted here. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem hasSum_complex_high_log {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => z^(n+2)/((n+2 : ℕ) : ℂ)) (-Complex.log (1-z)-z) := by
  have h := Complex.hasSum_taylorSeries_neg_log hz
  apply (hasSum_nat_add_iff 2 (f := fun n : ℕ => z^n/(n : ℂ))
    (g := -Complex.log (1-z)-z)).mpr
  simpa [Finset.sum_range_succ] using h

theorem hasSum_real_high_log {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => (z^(n+2)).re/((n+2 : ℕ) : ℝ))
      (-Real.log ‖1-z‖-z.re) := by
  have h := Complex.reCLM.hasSum (hasSum_complex_high_log hz)
  simpa only [Complex.reCLM_apply, Complex.sub_re, Complex.neg_re, Complex.log_re,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re] using h

theorem hasSum_exp_cos_high_log {h θ : ℝ} (hh : 0<h) :
    HasSum (fun n : ℕ => Real.exp (-((n+2 : ℕ) : ℝ)*h)*
      Real.cos (((n+2 : ℕ) : ℝ)*θ)/((n+2 : ℕ) : ℝ))
      (-Real.log ‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖-Real.exp (-h)*Real.cos θ) := by
  have hz : ‖Complex.exp (⟨-h,θ⟩ : ℂ)‖<1 := by
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr (by change -h<0; linarith)
  have he (n : ℕ) : ((Complex.exp (⟨-h,θ⟩ : ℂ))^(n+2)).re=
      Real.exp (-((n+2 : ℕ) : ℝ)*h)*Real.cos (((n+2 : ℕ) : ℝ)*θ) := by
    rw [← Complex.exp_nat_mul,Complex.exp_re]
    congr 2 <;> simp <;> ring
  simpa only [he,Complex.exp_re] using hasSum_real_high_log hz

theorem hasSum_flat_direct_reflected_high_log {h j θ : ℝ} (hh : 0<h) (hj : 0<j) :
    HasSum (fun n : ℕ =>
      -(Real.exp (-((n+2 : ℕ) : ℝ)*h)+Real.exp (-((n+2 : ℕ) : ℝ)*j))/
        (2*((n+2 : ℕ) : ℝ))*Real.cos (((n+2 : ℕ) : ℝ)*θ))
      ((Real.log ‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖+
        Real.log ‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖+
        (Real.exp (-h)+Real.exp (-j))*Real.cos θ)/2) := by
  have H := ((hasSum_exp_cos_high_log (θ := θ) hh).add
    (hasSum_exp_cos_high_log (θ := θ) hj)).mul_left (-1/2 : ℝ)
  convert! H using 1 <;> (try funext n) <;> ring

theorem circleCosine_nat_real (n : ℕ) (θ : ℝ) :
    Holder.circleCosine (2*Real.pi) (n : ℤ) (θ : AddCircle (2*Real.pi))=
      Real.cos ((n : ℝ)*θ) := by
  rw [Holder.circleCosine_nat_eq_first]
  have he : n • (θ : AddCircle (2*Real.pi))=((n : ℝ)*θ : ℝ) := by
    rw [← AddCircle.coe_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
  rw [he,Neck.circleFirstCosine_real]

theorem hasSum_filledHigherGreen_log_decomposition {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (hts : t≠s) (θ : ℝ) :
    HasSum (fun n : ℕ => filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      Real.cos (((n+2 : ℕ) : ℝ)*θ))
      (filledGreenAngularRemainder c d a t s (θ : AddCircle (2*Real.pi))+
        (Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖+
          Real.log ‖1-Complex.exp (⟨-(t+s-2*a),θ⟩ : ℂ)‖+
          (Real.exp (-|t-s|)+Real.exp (-(t+s-2*a)))*Real.cos θ)/2) := by
  have hj : 0<t+s-2*a := by
    rcases lt_or_gt_of_ne hts with h | h <;> linarith
  have hf := hasSum_flat_direct_reflected_high_log (θ := θ) (abs_pos.mpr (sub_ne_zero.mpr hts)) hj
  have hr := (Summable.of_norm (summable_norm_filledGreenAngularRemainder hc hc1 hd ht hs
    (θ : AddCircle (2*Real.pi)))).hasSum
  have H := hr.add hf
  change HasSum _ (filledGreenAngularRemainder c d a t s (θ : AddCircle (2*Real.pi))+_) at H
  convert! H using 1
  funext n
  have he := circleCosine_nat_real (n+2) θ
  simp only [Nat.cast_add,Nat.cast_ofNat] at he ⊢
  rw [he]
  unfold filledGreenRemainderCoefficient
  ring

theorem abs_tsum_filledHigherGreen_log_bound {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (hts : t≠s) (θ : ℝ) :
    |∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      Real.cos (((n+2 : ℕ) : ℝ)*θ)|≤
      (∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
        (|Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖|+
          |Real.log ‖1-Complex.exp (⟨-(t+s-2*a),θ⟩ : ℂ)‖|+2)/2 := by
  rw [(hasSum_filledHigherGreen_log_decomposition hc hc1 hd ht hs hts θ).tsum_eq]
  have hE : Real.exp (-|t-s|)≤1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (t-s)])
  have hF : Real.exp (-(t+s-2*a))≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm : |(Real.exp (-|t-s|)+Real.exp (-(t+s-2*a)))*Real.cos θ|≤2 := by
    rw [abs_mul,abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have h := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ)
      (add_pos (Real.exp_pos (-|t-s|)) (Real.exp_pos (-(t+s-2*a)))).le
    nlinarith
  have hr := abs_filledGreenAngularRemainder_le hc hc1 hd ht hs (θ : AddCircle (2*Real.pi))
  have hl := abs_add_le (Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖)
    (Real.log ‖1-Complex.exp (⟨-(t+s-2*a),θ⟩ : ℂ)‖)
  have hlm := abs_add_le
    (Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖+
      Real.log ‖1-Complex.exp (⟨-(t+s-2*a),θ⟩ : ℂ)‖)
    ((Real.exp (-|t-s|)+Real.exp (-(t+s-2*a)))*Real.cos θ)
  have hall := abs_add_le (filledGreenAngularRemainder c d a t s (θ : AddCircle (2*Real.pi)))
    ((Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖+
      Real.log ‖1-Complex.exp (⟨-(t+s-2*a),θ⟩ : ℂ)‖+
      (Real.exp (-|t-s|)+Real.exp (-(t+s-2*a)))*Real.cos θ)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)] at hall
  linarith

end Steklov.Realization.Analytic
