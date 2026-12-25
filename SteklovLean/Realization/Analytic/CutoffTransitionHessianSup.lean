module

public import SteklovLean.Realization.Analytic.CutoffTransitionDerivativeBounds
public import SteklovLean.Realization.Analytic.PoissonFarClosedHessian
public import SteklovLean.Realization.Analytic.PoissonTransitionLowerBounds

@[expose] public section

/-! The actual full cutoff Hessian is O(R) on the closed transition
annulus, with a fixed profile constant independent of geometry and data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_84fcee4e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeFixedCutoff_transition_hessian_sup :
    ∃ K : ℝ, 0≤K ∧ ∀ {R : ℝ}, 0<R → 2*R<1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ (r : HoleClosedRadialInterval) (x : ℝ),
      ‖holeFixedCutoffClosedHessian R f (realPolarPoint r.val x)‖≤
        K*poissonC2HolderConstant α*R*‖f‖ := by
  obtain ⟨B,hB,hcut⟩ := holeCartesianCutoff_transition_derivatives_bounded
  refine ⟨3145728+408*B,by positivity,?_⟩
  intro R hR hsmall α hα hα1 f hf r x
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hp : R<‖Complex.equivRealProdCLM.symm (realPolarPoint r.val x)‖ := by
    rw [complex_encode_realPolarPoint,norm_polarComplexBase (by linarith [r.property.1] : 0<r.val)]
    linarith [r.property.1]
  obtain ⟨hv,hg⟩ := holePoissonTransition_value_gradient_bound hR hsmall hα hα1 f hf r x
  obtain ⟨hD,hH⟩ := hcut r x
  have hu : ‖holePoissonClosedHessian R f (realPolarPoint r.val x)‖≤
      3145728*poissonC2HolderConstant α*R*‖f‖ := by
    simpa only [one_pow,one_smul,div_one] using
      holePoissonFarClosedHessian_bound hR (by linarith : R<(1:ℝ)) hα hα1 f hf r x
  calc
    _ ≤ ‖holePoissonClosedHessian R f (realPolarPoint r.val x)‖+
        2*‖fderiv ℝ holeCartesianCutoffMultiplier (realPolarPoint r.val x)‖*
          ‖fderiv ℝ (holeCartesianPoissonValue R f.val.1) (realPolarPoint r.val x)‖+
        |holeCartesianPoissonValue R f.val.1 (realPolarPoint r.val x)| *
          ‖fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) (realPolarPoint r.val x)‖ :=
      holeFixedCutoffClosedHessian_product_bound hR hα hα1 f _ hp
    _ ≤ 3145728*poissonC2HolderConstant α*R*‖f‖+
        2*B*(192*poissonC2HolderConstant α*R*‖f‖)+
        (24*poissonC2HolderConstant α*R*‖f‖)*B := by gcongr
    _ = _ := by ring

end Steklov.Realization.Analytic
