module

public import SteklovLean.Realization.Analytic.CutoffClosedHessianMatching
public import SteklovLean.Realization.Analytic.PeriodizedTransitionHessianSup
public import SteklovLean.Realization.Analytic.PoissonExteriorHessianPointBound

@[expose] public section

/-! Uniform source-radius gain for the genuine cutoff Hessian on the
ENTIRE closed exterior above any explicit observation radius b. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_9c78f4bb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeFixedCutoffClosedHessian_interior {R : ℝ} {α : ℝ≥0}
    (f : CircleC2Jet α) (p : ℝ×ℝ) (hp : R<‖Complex.equivRealProdCLM.symm p‖) :
    holeFixedCutoffClosedHessian R f p=fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) p :=
  fderivWithin_fderivWithin_eq_of_mem_nhds (closedPhysicalCircleExterior_mem_nhds hp)

theorem holeFixedCutoff_all_exterior_hessian_bound :
    ∃ K : ℝ, 0≤K ∧ ∀ {R : ℝ}, 0<R → 2*R<1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ b : ℝ, R≤b → ∀ z : ℂ, b≤‖z‖ →
      ‖holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM z)‖≤
        K*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖) := by
  obtain ⟨K0,hK0,houter⟩ := holeFixedCutoff_exterior_unit_hessian_sup
  let K := max K0 3145728
  have hK : 0≤K := hK0.trans (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro R hR hsmall α hα hα1 f hf b hb z hz
  have hb0 := hR.trans_le hb
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  let T := poissonC2HolderConstant α*R*‖f‖
  have hT : 0≤T := by dsimp only [T]; positivity
  by_cases hnear : ‖z‖≤1
  · rw [holeFixedCutoffClosedHessian_eq_closed_unit hR hsmall hα hα1 f _
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hnear)]
    have hh := holePoisson_closed_hessian_exterior_bound hR hb hα hα1 f hf z hz
    have hm : (3145728 : ℝ)*(1/b^3)*T≤K*(1/b^3)*T := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) hT
    have hp : 0≤K*T := mul_nonneg hK hT
    apply hh.trans
    change _≤K*(1+1/b^3)*T
    calc
      _ = 3145728*(1/b^3)*T := by dsimp only [T]; ring
      _ ≤ K*(1/b^3)*T := hm
      _ ≤ _ := by nlinarith only [hp]
  · have hh := houter hR hsmall hα hα1 f hf (Complex.equivRealProdCLM z)
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using le_of_not_ge hnear)
    have hm : K0*T≤K*T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT
    have hp : 0≤K*(1/b^3)*T := by positivity
    have hstep : K*T≤K*(1+1/b^3)*T := by nlinarith only [hp]
    have hh' : ‖holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM z)‖≤K0*T :=
      hh.trans_eq (by dsimp only [T]; ring)
    exact hh'.trans (hm.trans hstep)

theorem holeFixedCutoff_all_exterior_actual_hessian_bound :
    ∃ K : ℝ, 0≤K ∧ ∀ {R : ℝ}, 0<R → 2*R<1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ b : ℝ, R<b → ∀ z : ℂ, b≤‖z‖ →
      ‖fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (Complex.equivRealProdCLM z)‖≤
        K*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖) := by
  obtain ⟨K,hK,hbound⟩ := holeFixedCutoff_all_exterior_hessian_bound
  refine ⟨K,hK,?_⟩
  intro R hR hsmall α hα hα1 f hf b hb z hz
  have hp : R<‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z)‖ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hb.trans_le hz
  rw [← holeFixedCutoffClosedHessian_interior f _ hp]
  exact hbound hR hsmall hα hα1 f hf b hb.le z hz

end Steklov.Realization.Analytic
