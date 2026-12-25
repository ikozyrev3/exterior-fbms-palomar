module

public import SteklovLean.Realization.Analytic.FilledDoublingCollarThirdDerivative
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalSecondDerivative

@[expose] public section

/-! Actual third chain derivative of the global logarithmic weight. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingGlobalLogWeight_second_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (deriv (deriv (filledDoublingGlobalLogWeight d)))
      (deriv (deriv (deriv articleOmegaLogProfile)) (filledDoublingLogRadius d t)*
        (filledDoublingLogRadiusFirst d t)^3+
      3*deriv (deriv articleOmegaLogProfile) (filledDoublingLogRadius d t)*
        filledDoublingLogRadiusFirst d t*filledDoublingLogRadiusSecond d t+
      deriv articleOmegaLogProfile (filledDoublingLogRadius d t)*filledDoublingLogRadiusThird d t) t := by
  have hF1 := (contDiff_infty_iff_deriv.mp contDiff_articleOmegaLogProfile).2
  have hF2 := (contDiff_infty_iff_deriv.mp hF1).2
  have h1 : HasDerivAt (deriv articleOmegaLogProfile)
      (deriv (deriv articleOmegaLogProfile) (filledDoublingLogRadius d t)) (filledDoublingLogRadius d t) :=
    (hF1.differentiable (by simp)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (deriv (deriv articleOmegaLogProfile))
      (deriv (deriv (deriv articleOmegaLogProfile)) (filledDoublingLogRadius d t)) (filledDoublingLogRadius d t) :=
    (hF2.differentiable (by simp)).differentiableAt.hasDerivAt
  have hs := filledDoublingLogRadius_hasDerivAt hd0 hd t
  have hs1 := filledDoublingLogRadiusFirst_hasDerivAt hd0 hd t
  have hs2 := filledDoublingLogRadiusSecond_hasDerivAt hd0 hd t
  have h := ((h2.comp t hs).mul (hs1.pow 2)).add ((h1.comp t hs).mul hs2)
  have he : deriv (deriv (filledDoublingGlobalLogWeight d))=
      (fun s => deriv (deriv articleOmegaLogProfile) (filledDoublingLogRadius d s)*(filledDoublingLogRadiusFirst d s)^2+
        deriv articleOmegaLogProfile (filledDoublingLogRadius d s)*filledDoublingLogRadiusSecond d s) :=
    funext (fun s => (filledDoublingGlobalLogWeight_deriv_hasDerivAt hd0 hd s).deriv)
  rw [he]
  simp only [Function.comp_def,Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at h
  exact h.congr_deriv (by ring)

theorem abs_third_chain_expression_le {a b c x y z A B C : ℝ}
    (ha : |a|≤A) (hb : |b|≤B) (hc : |c|≤C)
    (hx : |x|≤1) (hy : |y|≤2) (hz : |z|≤24) :
    |a*x^3+3*b*x*y+c*z|≤A+6*B+24*C := by
  have hA : 0≤A := (abs_nonneg a).trans ha
  have hB : 0≤B := (abs_nonneg b).trans hb
  have hC : 0≤C := (abs_nonneg c).trans hc
  have hx3 : |x^3|≤1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg x) hx 3
  have hax := mul_le_mul ha hx3 (abs_nonneg (x^3)) hA
  have hbx := mul_le_mul hb hx (abs_nonneg x) hB
  have hbxy := mul_le_mul hbx hy (abs_nonneg y) (by simpa using hB)
  have hcz := mul_le_mul hc hz (abs_nonneg z) hC
  have hterm : |3*b*x*y|≤6*B := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    nlinarith [hbxy]
  have hfirst : |a*x^3|≤A := by rw [abs_mul]; simpa using hax
  have hthird : |c*z|≤24*C := by rw [abs_mul]; nlinarith [hcz]
  exact (abs_add_le (a*x^3+3*b*x*y) (c*z)).trans
    (add_le_add ((abs_add_le (a*x^3) (3*b*x*y)).trans (add_le_add hfirst hterm)) hthird)

theorem abs_third_deriv_filledDoublingGlobalLogWeight_le {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    |deriv (deriv (deriv (filledDoublingGlobalLogWeight d))) t|≤
      articleOmegaLogProfileBound 3+6*articleOmegaLogProfileBound 2+24*articleOmegaLogProfileBound 1 := by
  have hs := filledDoublingLogRadius_nonneg_on_end hd0 hd ht
  have h1 : |deriv articleOmegaLogProfile (filledDoublingLogRadius d t)|≤articleOmegaLogProfileBound 1 := by
    simpa only [iteratedDeriv_one] using abs_articleOmegaLogProfile_iteratedDeriv_le 1 hs
  have h2 : |deriv (deriv articleOmegaLogProfile) (filledDoublingLogRadius d t)|≤articleOmegaLogProfileBound 2 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using abs_articleOmegaLogProfile_iteratedDeriv_le 2 hs
  have h3 : |deriv (deriv (deriv articleOmegaLogProfile)) (filledDoublingLogRadius d t)|≤articleOmegaLogProfileBound 3 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using abs_articleOmegaLogProfile_iteratedDeriv_le 3 hs
  rw [(filledDoublingGlobalLogWeight_second_hasDerivAt hd0 hd t).deriv]
  exact abs_third_chain_expression_le h3 h2 h1
    (abs_filledDoublingLogRadiusFirst_le hd0 hd t) (abs_filledDoublingLogRadiusSecond_le hd0 hd t)
    (abs_filledDoublingLogRadiusThird_le hd0 hd t)

end Steklov.Realization.Analytic
