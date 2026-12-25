module

public import SteklovLean.Realization.Analytic.PoissonCartesianGradientBound
public import SteklovLean.Realization.Analytic.PoissonRadiusRestart

@[expose] public section

/-! Actual Poisson value/gradient decay on the fixed transition annulus. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_32fd3c0b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeCartesianPoisson_gradient_scale {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (f : CircleC2Jet α) (p : ℝ×ℝ) :
    fderiv ℝ (holeCartesianPoissonValue R f.val.1) (R • p)=
      R⁻¹ • fderiv ℝ (holeCartesianPoissonValue 1 f.val.1) p := by
  rw [holeCartesianPoissonValue_scale hR f,fderiv_comp_smul,inv_smul_smul₀ hR.ne']

theorem holeCartesianPoisson_gradient_restart {R s : ℝ} (hR : 0<R) (hRs : R<s)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : ℝ×ℝ)
    (hp : s<‖Complex.equivRealProdCLM.symm p‖) :
    fderiv ℝ (holeCartesianPoissonValue R f.val.1) p=
      fderiv ℝ (holeCartesianPoissonValue s (holeRestartPoissonData hR hRs f).val.1) p := by
  have he : holeCartesianPoissonValue R f.val.1 =ᶠ[𝓝 p]
      holeCartesianPoissonValue s (holeRestartPoissonData hR hRs f).val.1 := by
    filter_upwards [closedPhysicalCircleExterior_mem_nhds hp] with q hq
    exact holeCartesianPoissonValue_restart hR hRs f hq
  exact he.fderiv_eq

theorem holePoissonTransition_value_gradient_bound {R : ℝ} (hR : 0<R) (hsmall : 2*R<1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (r : HoleClosedRadialInterval) (x : ℝ) :
    |holeCartesianPoissonValue R f.val.1 (realPolarPoint r.val x)|≤
      24*poissonC2HolderConstant α*R*‖f‖ ∧
    ‖fderiv ℝ (holeCartesianPoissonValue R f.val.1) (realPolarPoint r.val x)‖≤
      192*poissonC2HolderConstant α*R*‖f‖ := by
  have hhalf : R<(1:ℝ)/2 := by linarith
  let g := holeRestartPoissonData hR hhalf f
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hg : ‖g‖≤24*R*‖f‖ :=
    (norm_holeRestartPoissonData_le hR hhalf hα1.le f hf).trans_eq (by ring)
  have hr : 0<r.val := by linarith [r.property.1]
  have hnorm : ‖Complex.equivRealProdCLM.symm (realPolarPoint r.val x)‖=r.val := by
    rw [complex_encode_realPolarPoint,norm_polarComplexBase hr]
  have hp : (1:ℝ)/2<‖Complex.equivRealProdCLM.symm (realPolarPoint r.val x)‖ := by
    rw [hnorm]; linarith [r.property.1]
  have he : ((1:ℝ)/2) • realPolarPoint (2*r.val) x=realPolarPoint r.val x := by
    ext <;> simp only [realPolarPoint,Prod.smul_mk,smul_eq_mul] <;> ring
  have hu := holeCartesianPoissonValue_restart hR hhalf f (x := realPolarPoint r.val x) hp.le
  have hu1 : holeCartesianPoissonValue ((1:ℝ)/2) g.val.1 (realPolarPoint r.val x)=
      holeCartesianPoissonValue 1 g.val.1 (realPolarPoint (2*r.val) x) := by
    rw [← he,holeCartesianPoissonValue_scale (by norm_num : (0:ℝ)<1/2) g]
    simp only [inv_smul_smul₀ (by norm_num : (1/2:ℝ)≠0)]
  constructor
  · rw [hu,hu1,holeUnitPoisson_polar_value (by linarith [r.property.1] : 1≤2*r.val) hα hα1 g x]
    exact (holeClosedPolarCoordinate_bound hα hα1 g 0 _ _).trans
      ((mul_le_mul_of_nonneg_left hg hP).trans_eq (by ring))
  · rw [holeCartesianPoisson_gradient_restart hR hhalf f _ hp,← he,
      holeCartesianPoisson_gradient_scale (by norm_num : (0:ℝ)<1/2) g,norm_smul]
    norm_num only [inv_div,inv_one,div_one,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hb := holeUnitPoisson_gradient_bound hα hα1 g (by linarith [r.property.1] : 1<2*r.val) x
    have hdiv : poissonC2HolderConstant α*‖g‖/(2*r.val)≤poissonC2HolderConstant α*‖g‖ :=
      div_le_self (mul_nonneg hP (norm_nonneg g)) (by linarith [r.property.1])
    calc
      _ ≤ 2*(4*(poissonC2HolderConstant α*‖g‖/(2*r.val))) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ ≤ 8*(poissonC2HolderConstant α*‖g‖) := by linarith
      _ ≤ 8*(poissonC2HolderConstant α*(24*R*‖f‖)) := by gcongr
      _ = _ := by ring

end Steklov.Realization.Analytic
