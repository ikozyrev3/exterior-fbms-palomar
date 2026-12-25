module

public import SteklovLean.Realization.Analytic.PoissonFarClosedHessian

@[expose] public section

/-! Uniform genuine second-order estimates at EVERY exterior scale. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_d13ca83d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePoisson_all_closed_hessian_sup {R s : ℝ} (hR : 0<R) (hRs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (r : HoleClosedRadialInterval) (x : ℝ) :
    ‖s^2 • holePoissonClosedHessian R f (s • realPolarPoint r.val x)‖≤
      3145728*poissonC2HolderConstant α*(R/s)*‖f‖ := by
  by_cases he : R=s
  · subst s
    rw [div_self hR.ne',mul_one]
    apply (holePoissonClosedHessian_operator_bound hR hα hα1 f r x).trans
    have hP : 0≤poissonC2HolderConstant α :=
      (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
    gcongr
    norm_num
  · exact holePoissonFarClosedHessian_bound hR (lt_of_le_of_ne hRs he) hα hα1 f hf r x

theorem holePoisson_all_closed_hessian_holder {R s : ℝ} (hR : 0<R) (hRs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (r t : HoleClosedRadialInterval) (x y : ℝ) :
    s^(α : ℝ)*‖s^2 • holePoissonClosedHessian R f (s • realPolarPoint r.val x)-
      s^2 • holePoissonClosedHessian R f (s • realPolarPoint t.val y)‖≤
      3145728*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*(R/s)*‖f‖*
        dist (holePhysicalAnnulusHomeomorph (hR.trans_le hRs) (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph (hR.trans_le hRs) (t,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by
  by_cases he : R=s
  · subst s
    rw [div_self hR.ne',mul_one]
    have hb := holePoissonClosedHessian_operator_holder hR hα hα1 f r t x y
    have hP : 0≤poissonC2HolderConstant α :=
      (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
    have hc : 262144*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*‖f‖≤
        3145728*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*‖f‖ := by gcongr; norm_num
    apply hb.trans
    convert mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg dist_nonneg (α : ℝ)) using 1 <;> ring
  · convert holePoissonFarClosedHessian_holder hR (lt_of_le_of_ne hRs he) hα hα1 f hf r t x y using 1 <;> ring

end Steklov.Realization.Analytic
