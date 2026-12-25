module

public import SteklovLean.Realization.Analytic.LogPoleNativeResidual
public import SteklovLean.Realization.Analytic.NativeGlobalJacobiAngularShift

@[expose] public section

/-! Native residual of every genuinely translated logarithmic summand. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Set

theorem logPoleNativeMetricResidual_shifted_seed {d : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (p : ℝ×ℝ) (c : ℝ)
    (hz : (⟨filledDoublingScale d t0.val*(p.1-t0.val),
      filledDoublingScale d t0.val*(p.2+c-θ0)⟩ : ℂ) ≠ 0) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q => logPoleCartesianSeed
        (filledDoublingCentreCoordinates (filledDoublingScale d t0.val) (t0.val,θ0) (q.1,q.2+c))) p =
    logPoleNativeMetricResidual hd0 hd t0 θ0
      (filledDoublingScale d t0.val*(p.1-t0.val),filledDoublingScale d t0.val*(p.2+c-θ0)) := by
  let k := filledDoublingScale d t0.val
  let base := (t0.val,θ0)
  let z : ℂ := ⟨k*(p.1-t0.val),k*(p.2+c-θ0)⟩
  let U := fun q => logPoleCartesianSeed (filledDoublingCentreCoordinates k base q)
  have hk : k ≠ 0 := (filledDoublingScale_pos hd0 hd t0.property).ne'
  have hcover : filledDoublingCentreCover k base (Complex.equivRealProdCLM z) = (p.1,p.2+c) := by
    apply Prod.ext
    · change t0.val+(k*(p.1-t0.val))/k = p.1
      rw [mul_div_cancel_left₀ _ hk]
      ring
    · change θ0+(k*(p.2+c-θ0))/k = p.2+c
      rw [mul_div_cancel_left₀ _ hk]
      ring
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpolar : realPolarPoint ‖z‖ z.arg = Complex.equivRealProdCLM z :=
    Prod.ext (Complex.norm_mul_cos_arg _) (Complex.norm_mul_sin_arg _)
  have hc := contDiffAt_logPoleCartesianSeed hr z.arg
  rw [hpolar] at hc
  have he : filledDoublingCentreCoordinates k base (p.1,p.2+c) = Complex.equivRealProdCLM z := rfl
  rw [← he] at hc
  have hreg : ContDiffAt ℝ 2 U (p.1,p.2+c) :=
    hc.comp _ (contDiff_filledDoublingCentreCoordinates k base).contDiffAt
  change filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun q => U (q.1,q.2+c)) p =
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd U
      (filledDoublingCentreCover k base (Complex.equivRealProdCLM z))
  rw [hcover]
  exact filledDoublingNativeGlobalConjugatedJacobi_angular_shift hd0 hd U p c hreg

end Steklov.Realization.Analytic
