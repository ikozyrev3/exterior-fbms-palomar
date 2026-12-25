module

public import SteklovLean.Realization.Analytic.FilledZeroAsymptotic
public import SteklovLean.Realization.Analytic.FilledZeroPrimitiveSolution
public import SteklovLean.Realization.Analytic.HalfLineTailTranslation

@[expose] public section

/-! Exact equality of the primitive and renormalized zero-mode formulas,
under explicit integrability of the two scalar field/source products. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set Neck

theorem filledZeroEndConstant_eq_absolute (c d t₀ : ℝ) (q : ℝ → ℝ) :
    filledZeroEndConstant c d t₀ q =
      (∫ s : ℝ in Ioi t₀, filledRadialField c d t₀ s*q s)/d := by
  unfold filledZeroEndConstant
  rw [integral_halfLine_translation (fun s => (filledRadialField c d t₀ s/d)*q s) t₀]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]

theorem filledZeroTail_eq_absolute {c d t₀ t : ℝ} (hd : d≠0)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hU : IntegrableOn (fun s => filledRadialField c d t₀ s*q s) (Ioi t))
    (hW : IntegrableOn (fun s => zeroField s*q s) (Ioi t)) :
    (∫ x : ℝ in Ioi 0, filledZeroTailKernel t x*q (t+x)) =
      (filledRadialField c d t₀ t/d)*(∫ s : ℝ in Ioi t, zeroField s*q s)-
      (zeroField t/d)*(∫ s : ℝ in Ioi t, filledRadialField c d t₀ s*q s) := by
  have hiU := (integrable_halfLine_translation ((continuous_filledRadialField c d t₀).mul hq) t).mpr hU
  have hiW := (integrable_halfLine_translation (continuous_filledZeroField.mul hq) t).mpr hW
  simp only [Pi.mul_apply] at hiU hiW
  have he : (fun x => filledZeroTailKernel t x*q (t+x)) =
      (fun x => (filledRadialField c d t₀ t/d)*(zeroField (t+x)*q (t+x))-
        (zeroField t/d)*(filledRadialField c d t₀ (t+x)*q (t+x))) := by
    funext x
    have h := filledRadialField_tail_identity c d t₀ t x
    change _ = (_ / d)*(Real.tanh (t+x)*q (t+x))-(Real.tanh t/d)*(_*q (t+x))
    field_simp
    nlinarith only [congrArg (fun z : ℝ => z*q (t+x)) h]
  rw [he,integral_sub (hiW.const_mul (filledRadialField c d t₀ t/d))
    (hiU.const_mul (zeroField t/d)),integral_const_mul,integral_const_mul,
    integral_halfLine_translation (fun s => zeroField s*q s) t,
    integral_halfLine_translation (fun s => filledRadialField c d t₀ s*q s) t]

theorem filledZeroCandidate_eq_primitive {c d t₀ t : ℝ} (hd : d≠0) (htt : t₀≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hU : IntegrableOn (fun s => filledRadialField c d t₀ s*q s) (Ioi t₀))
    (hW : IntegrableOn (fun s => zeroField s*q s) (Ioi t₀)) :
    filledZeroCandidate c d t₀ q t =
      filledZeroPrimitiveSolution c d t₀ (∫ s : ℝ in Ioi t₀, zeroField s*q s) q t := by
  have hu := intervalIntegral.integral_interval_add_Ioi hU (hU.mono_set (Ioi_subset_Ioi htt))
  have hw := intervalIntegral.integral_interval_add_Ioi hW (hW.mono_set (Ioi_subset_Ioi htt))
  unfold filledZeroCandidate filledZeroPrimitiveSolution
  rw [filledZeroEndConstant_eq_absolute,filledZeroTail_eq_absolute hd hq
    (hU.mono_set (Ioi_subset_Ioi htt)) (hW.mono_set (Ioi_subset_Ioi htt))]
  change zeroField t*((∫ s : ℝ in Ioi t₀, filledRadialField c d t₀ s*q s)/d)+_=_
  field_simp
  nlinarith only [congrArg (fun z : ℝ => zeroField t*z) hu,
    congrArg (fun z : ℝ => filledRadialField c d t₀ t*z) hw]

end Steklov.Realization.Analytic
