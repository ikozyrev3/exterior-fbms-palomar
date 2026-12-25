module

public import SteklovLean.Realization.Analytic.CutoffTransitionHessianSup
public import SteklovLean.Realization.Analytic.PeriodizedSeedCutValues

@[expose] public section

/-! Genuine periodized transition Hessian O(R) bounds, uniformly in
angular period L>=3; the all-hole derivative domain remains explicit. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_d55e7669_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeFixedCutoffClosedHessian_zero_outside {R : ℝ} (hR1 : R<1) {α : ℝ≥0}
    (f : CircleC2Jet α) (p : ℝ×ℝ) (hp : 2<‖Complex.equivRealProdCLM.symm p‖) :
    holeFixedCutoffClosedHessian R f p=0 := by
  have hc : Continuous (fun q : ℝ×ℝ => ‖Complex.equivRealProdCLM.symm q‖) :=
    Complex.equivRealProdCLM.symm.continuous.norm
  have he : holeCartesianFixedCutoffValue R f.val.1 =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
    filter_upwards [hc.continuousAt.eventually_const_lt hp] with q hq
    simpa only [holeCartesianFixedCutoffComplexValue,ContinuousLinearEquiv.apply_symm_apply] using
      holeCartesianFixedCutoffComplexValue_zero_closed f (Complex.equivRealProdCLM.symm q) hq.le
  unfold holeFixedCutoffClosedHessian
  rw [fderivWithin_fderivWithin_eq_of_mem_nhds
    (closedPhysicalCircleExterior_mem_nhds (by linarith : R<‖Complex.equivRealProdCLM.symm p‖))]
  have hh := (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hz : fderiv ℝ (fun _ : ℝ×ℝ => (0:ℝ))=0 := fderiv_const 0
  rw [hz] at hh
  exact hh.trans (fderiv_const_apply (0 : (ℝ×ℝ) →L[ℝ] ℝ))

theorem holeFixedCutoff_exterior_unit_hessian_sup :
    ∃ K : ℝ, 0≤K ∧ ∀ {R : ℝ}, 0<R → 2*R<1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ p : ℝ×ℝ, 1≤‖Complex.equivRealProdCLM.symm p‖ →
      ‖holeFixedCutoffClosedHessian R f p‖≤K*poissonC2HolderConstant α*R*‖f‖ := by
  obtain ⟨K,hK,hbound⟩ := holeFixedCutoff_transition_hessian_sup
  refine ⟨K,hK,?_⟩
  intro R hR hsmall α hα hα1 f hf p hp
  by_cases htwo : ‖Complex.equivRealProdCLM.symm p‖≤2
  · let z := Complex.equivRealProdCLM.symm p
    have he : realPolarPoint ‖z‖ z.arg=p := by
      apply Prod.ext
      · exact Complex.norm_mul_cos_arg z
      · exact Complex.norm_mul_sin_arg z
    exact he ▸ hbound hR hsmall hα hα1 f hf ⟨‖z‖,hp,htwo⟩ z.arg
  · rw [holeFixedCutoffClosedHessian_zero_outside (by linarith : R<1) f p (lt_of_not_ge htwo),norm_zero]
    have hP : 0≤poissonC2HolderConstant α :=
      (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
    positivity


end Steklov.Realization.Analytic
