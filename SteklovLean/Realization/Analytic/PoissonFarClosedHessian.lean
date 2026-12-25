module

public import SteklovLean.Realization.Analytic.ClosedHessianOperatorBounds
public import SteklovLean.Realization.Analytic.PoissonRadiusRestart

@[expose] public section

/-! Actual Cartesian Hessian decay on arbitrary larger closed annuli.
This supplies far-region estimates without reassigning derivative fields. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_4fab6df8_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePoissonFarClosedHessian_bound {R s : ℝ} (hR : 0<R) (hRs : R<s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (r : HoleClosedRadialInterval) (x : ℝ) :
    ‖s^2 • holePoissonClosedHessian R f (s • realPolarPoint r.val x)‖≤
      3145728*poissonC2HolderConstant α*(R/s)*‖f‖ := by
  have hs : 0<s := hR.trans hRs
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  rw [holePoissonClosedHessian_restart hR hRs hα hα1 f _
    (scaledRealPolarPoint_mem_closedExterior hs r x)]
  have hn := norm_holeRestartPoissonData_le hR hRs hα1.le f hf
  exact (holePoissonClosedHessian_operator_bound hs hα hα1 _ r x).trans
    ((mul_le_mul_of_nonneg_left hn (by positivity : 0≤262144*poissonC2HolderConstant α)).trans_eq (by ring))

theorem holePoissonFarClosedHessian_holder {R s : ℝ} (hR : 0<R) (hRs : R<s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (r t : HoleClosedRadialInterval) (x y : ℝ) :
    s^(α : ℝ)*‖s^2 • holePoissonClosedHessian R f (s • realPolarPoint r.val x)-
      s^2 • holePoissonClosedHessian R f (s • realPolarPoint t.val y)‖≤
      (48*((1+Real.pi^(α : ℝ))*(65536*poissonC2HolderConstant α))*(R/s)*‖f‖)*
        dist (holePhysicalAnnulusHomeomorph (hR.trans hRs) (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph (hR.trans hRs) (t,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by
  have hs : 0<s := hR.trans hRs
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  rw [holePoissonClosedHessian_restart hR hRs hα hα1 f _
      (scaledRealPolarPoint_mem_closedExterior hs r x),
    holePoissonClosedHessian_restart hR hRs hα hα1 f _
      (scaledRealPolarPoint_mem_closedExterior hs t y)]
  have hn := norm_holeRestartPoissonData_le hR hRs hα1.le f hf
  calc
    _ ≤ (4*((1+Real.pi^(α : ℝ))*(65536*poissonC2HolderConstant α*‖holeRestartPoissonData hR hRs f‖)))*
        dist (holePhysicalAnnulusHomeomorph hs (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph hs (t,(y : AddCircle (2*Real.pi))))^(α : ℝ) :=
      holePoissonClosedHessian_operator_holder hs hα hα1 _ r t x y
    _ ≤ (4*((1+Real.pi^(α : ℝ))*(65536*poissonC2HolderConstant α*(12*(R/s)*‖f‖))))*
        dist (holePhysicalAnnulusHomeomorph hs (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph hs (t,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by gcongr
    _ = _ := by ring

end Steklov.Realization.Analytic
