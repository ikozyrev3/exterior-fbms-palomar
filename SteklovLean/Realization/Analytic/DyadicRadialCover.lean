module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! A concrete admissible annular cover with logarithmically many scales. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

theorem dyadic_radial_interval_cover {R r : ℝ} (hR : 0<R) (n : ℕ)
    (hr0 : R≤r) (hr1 : r≤(2:ℝ)^(n+1)*R) :
    ∃ i : ℕ, i≤n ∧ (2:ℝ)^i*R≤r ∧ r≤2*((2:ℝ)^i*R) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using hr0,by simpa using hr1⟩
  | succ n ih =>
    by_cases hr : r≤(2:ℝ)^(n+1)*R
    · obtain ⟨i,hi,h0,h1⟩ := ih hr
      exact ⟨i,hi.trans (Nat.le_succ n),h0,h1⟩
    · refine ⟨n+1,le_rfl,le_of_not_ge hr,?_⟩
      convert hr1 using 1 <;> rw [pow_succ] <;> ring

theorem exists_logarithmic_admissible_radial_cover {R : ℝ} (hR : 0<R) (hR1 : R≤1) :
    ∃ n : ℕ, (n : ℝ)≤|Real.log R|/Real.log 2 ∧
      ∃ s : Option (Fin (n+1)) → Icc R 1,
        ∀ r : ℝ, R≤r → r≤2 → ∃ i, (s i).val≤r ∧ r≤2*(s i).val := by
  obtain ⟨n,hn0,hn1⟩ := exists_nat_pow_near ((one_le_div hR).mpr hR1) (by norm_num : (1:ℝ)<2)
  have hnlo : (2:ℝ)^n*R≤1 := (le_div_iff₀ hR).mp hn0
  have hnhi : 1<(2:ℝ)^(n+1)*R := (div_lt_iff₀ hR).mp hn1
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hnlog : (n : ℝ)≤|Real.log R|/Real.log 2 := by
    have hp : 0<(2:ℝ)^n*R := mul_pos (by positivity) hR
    have hl := Real.log_nonpos hp.le hnlo
    rw [Real.log_mul (by positivity : (2:ℝ)^n≠0) hR.ne',Real.log_pow] at hl
    apply (le_div_iff₀ hlog2).mpr
    rw [abs_of_nonpos (Real.log_nonpos hR.le hR1)]
    linarith
  let s : Option (Fin (n+1)) → Icc R 1 := fun i => match i with
    | none => ⟨1,hR1,le_rfl⟩
    | some i => ⟨(2:ℝ)^i.val*R,
        (le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))),
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
          (Nat.le_of_lt_succ i.isLt)) hR.le).trans hnlo⟩
  refine ⟨n,hnlog,s,?_⟩
  intro r hr0 hr1
  by_cases hr : 1≤r
  · exact ⟨none,hr,by simpa only [s,mul_one] using hr1⟩
  · obtain ⟨i,hi,h0,h1⟩ := dyadic_radial_interval_cover hR n hr0 (by linarith)
    exact ⟨some ⟨i,Nat.lt_succ_of_le hi⟩,h0,h1⟩

end Steklov.Realization.Analytic
