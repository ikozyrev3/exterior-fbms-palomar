module

public import SteklovLean.Realization.Analytic.LogPoleJointFlatResidual
public import SteklovLean.Realization.Analytic.LogPoleNativeResidual

@[expose] public section

/-! Exact identification of the joint continuation with the native FLAT
physical operator on admissible half-exterior polar points. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f208584f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem logPoleContinuedFlatResidualSource_native {d s R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hs : 0 < s) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (hR : 0 < R) (hR1 : R ≤ 1) (x : Icc (1 : ℝ) 2) (θ : ℝ)
    (hcut : R ≤ s*x.val)
    (hhalf : 0 ≤ (holePolarPoint s x.val (θ : AddCircle (2*Real.pi))).re)
    (hend : filledDoublingA d ≤ holeDyadicProfileMap t.val (s/filledDoublingScale d t.val)
      (x,(θ : AddCircle (2*Real.pi)))) :
    values (logPoleContinuedFlatResidualSource hd0 hd hα1 t.val
      (filledDoublingScale_pos hd0 hd t.property) hR hR1)
        (holePolarPoint s x.val (θ : AddCircle (2*Real.pi))) =
    filledDoublingCentreNativeGlobalPhysicalOperator (k := filledDoublingScale d t.val) hd0 hd
      (t.val,θ0) logPoleCartesianSeed (realPolarPoint (s*x.val) θ) := by
  have hx : 0 ≤ x.val := by linarith [x.property.1]
  have hr : 0 < s*x.val := hR.trans_le hcut
  have hnorm := holePolarPoint_norm hs.le hx (θ : AddCircle (2*Real.pi))
  let z : halfClosedExterior R :=
    ⟨holePolarPoint s x.val (θ : AddCircle (2*Real.pi)),hhalf,by rw [hnorm]; exact hcut⟩
  have hext := logPoleContinuedFlatResidualSource_on_exterior hd0 hd hα1 t.val
    (filledDoublingScale_pos hd0 hd t.property) hR hR1 z
  have hv := logPoleExteriorFlatResidualSource_values hd0 hd hα1 t.val
    (filledDoublingScale_pos hd0 hd t.property) hR hR1 t.property z
  have hn := logPoleNativeCircularResidualSource_actual hd0 hd t hs hα1 θ0 x θ hend
  have hb := filledDoublingGlobalCentreRadialDriftSource_values hd0 hd t hs.le hα1
    (x,(θ : AddCircle (2*Real.pi))) hend
  have hV := filledDoublingGlobalCentrePotentialSource_values hd0 hd t hs.le hα1
    (x,(θ : AddCircle (2*Real.pi))) hend
  change _ = logPoleRadialFlatResidual (s*x.val) +
    logPoleRadialFirst (s*x.val) *
      values (filledDoublingGlobalCentreRadialDriftSource hd0 hd t hs.le hα1)
        (x,(θ : AddCircle (2*Real.pi))) +
    logPoleRadialSeed (s*x.val) *
      values (filledDoublingGlobalCentrePotentialSource hd0 hd t hs.le hα1)
        (x,(θ : AddCircle (2*Real.pi))) at hn
  rw [hb,hV,circleFirstCosine_real] at hn
  have hre : z.val.re = s*x.val*Real.cos θ := by
    change s*x.val*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)) = _
    rw [circleFirstCosine_real]
  have hz : ‖z.val‖ = s*x.val := hnorm
  have ht : t.val+z.val.re/filledDoublingScale d t.val =
      holeDyadicProfileMap t.val (s/filledDoublingScale d t.val)
        (x,(θ : AddCircle (2*Real.pi))) := by
    change t.val+z.val.re/filledDoublingScale d t.val =
      t.val+(s/filledDoublingScale d t.val)*(x.val*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)))
    rw [hre,circleFirstCosine_real]
    ring
  have hdir : z.val.re/‖z.val‖ = Real.cos θ := by
    rw [hre,hz]
    exact mul_div_cancel_left₀ _ hr.ne'
  rw [hdir,hz,ht] at hv
  exact hext.trans (hv.trans hn.symm)

end Steklov.Realization.Analytic
