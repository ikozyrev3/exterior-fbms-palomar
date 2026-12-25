module

public import SteklovLean.Realization.Analytic.PoissonAllClosedHessianBounds

@[expose] public section

/-! Actual Cartesian Hessian bounds at arbitrary physical observations,
with source-radius cubic decay and no normalized-annulus input. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_58548826_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePoisson_closed_hessian_point_bound {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (z : ℂ) (hz : R≤‖z‖) :
    ‖holePoissonClosedHessian R f (Complex.equivRealProdCLM z)‖≤
      3145728*poissonC2HolderConstant α*(R/‖z‖^3)*‖f‖ := by
  have hr := hR.trans_le hz
  let one : HoleClosedRadialInterval := ⟨1,by norm_num⟩
  have he : ‖z‖ • realPolarPoint one.val z.arg=Complex.equivRealProdCLM z := by
    apply Prod.ext
    · change ‖z‖*(1*Real.cos z.arg)=z.re
      simpa only [one_mul] using Complex.norm_mul_cos_arg z
    · change ‖z‖*(1*Real.sin z.arg)=z.im
      simpa only [one_mul] using Complex.norm_mul_sin_arg z
  have hh := holePoisson_all_closed_hessian_sup hR hz hα hα1 f hf one z.arg
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
  have hbound : ‖holePoissonClosedHessian R f (Complex.equivRealProdCLM z)‖≤
      (3145728*poissonC2HolderConstant α*(R/‖z‖)*‖f‖)/‖z‖^2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa only [mul_comm] using hh)
  exact hbound.trans_eq (by ring)

theorem holePoisson_closed_hessian_exterior_bound {R b : ℝ} (hR : 0<R) (hb : R≤b)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (z : ℂ) (hz : b≤‖z‖) :
    ‖holePoissonClosedHessian R f (Complex.equivRealProdCLM z)‖≤
      3145728*poissonC2HolderConstant α*(R/b^3)*‖f‖ := by
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hb0 := hR.trans_le hb
  have hpow : b^3≤‖z‖^3 := by gcongr
  have hdiv := div_le_div_of_nonneg_left hR.le (pow_pos (hR.trans_le hb) 3) hpow
  exact (holePoisson_closed_hessian_point_bound hR hα hα1 f hf z (hb.trans hz)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) (norm_nonneg f))

end Steklov.Realization.Analytic
