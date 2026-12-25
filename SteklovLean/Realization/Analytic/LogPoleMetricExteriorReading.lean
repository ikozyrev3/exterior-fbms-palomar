module

public import SteklovLean.Realization.Analytic.LogPoleJointMetricResidual

@[expose] public section

/-! Exact metric residual reading at EVERY closed half-exterior point,
using the genuine polar representation rather than an assumed chart. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_30f4a79a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem logPoleContinuedMetricResidualSource_exterior {d R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1) (z : halfClosedExterior R) :
    values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) z.val =
      logPoleNativeMetricResidual hd0 hd t θ0 (Complex.equivRealProdCLM z.val) := by
  have hz : 0 < ‖z.val‖ := hR.trans_le z.property.2
  let x : Icc (1 : ℝ) 2 := ⟨1,by constructor <;> norm_num⟩
  have he : holePolarPoint ‖z.val‖ x.val (z.val.arg : AddCircle (2*Real.pi)) = z.val := by
    apply Complex.ext
    · change ‖z.val‖*1*circleCosine (2*Real.pi) 1 (z.val.arg : AddCircle (2*Real.pi)) = z.val.re
      rw [circleFirstCosine_real,mul_one]
      exact Complex.norm_mul_cos_arg _
    · change ‖z.val‖*1*circleSine (2*Real.pi) 1 (z.val.arg : AddCircle (2*Real.pi)) = z.val.im
      rw [circleFirstSine_real,mul_one]
      exact Complex.norm_mul_sin_arg _
  have hp : realPolarPoint (‖z.val‖*x.val) z.val.arg = Complex.equivRealProdCLM z.val := by
    change realPolarPoint (‖z.val‖*1) z.val.arg = _
    rw [mul_one]
    exact Prod.ext (Complex.norm_mul_cos_arg _) (Complex.norm_mul_sin_arg _)
  have hend : filledDoublingA d ≤ holeDyadicProfileMap t.val
      (‖z.val‖/filledDoublingScale d t.val) (x,(z.val.arg : AddCircle (2*Real.pi))) := by
    have hk := filledDoublingScale_pos hd0 hd t.property
    have hr : ‖z.val‖*Real.cos z.val.arg = z.val.re := Complex.norm_mul_cos_arg _
    change filledDoublingA d ≤ t.val+(‖z.val‖/filledDoublingScale d t.val)*
      (1*circleCosine (2*Real.pi) 1 (z.val.arg : AddCircle (2*Real.pi)))
    rw [circleFirstCosine_real,one_mul]
    have hid : (‖z.val‖/filledDoublingScale d t.val)*Real.cos z.val.arg =
        z.val.re/filledDoublingScale d t.val := by rw [← hr]; ring
    rw [hid]
    exact t.property.trans (le_add_of_nonneg_right (div_nonneg z.property.1 hk.le))
  have h := logPoleContinuedMetricResidualSource_native hd0 hd t θ0 hz hα1 hR hR1 x z.val.arg
    (by change R ≤ ‖z.val‖*1; simpa only [mul_one] using z.property.2)
    (by rw [he]; exact z.property.1) hend
  rw [he,hp] at h
  exact h

end Steklov.Realization.Analytic
