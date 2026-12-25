module

public import SteklovLean.Realization.Analytic.PoissonCartesianGradientSources
public import SteklovLean.Realization.Analytic.PoissonClosedHessianBoundaryReading
public import SteklovLean.Realization.Analytic.PoissonTransitionLowerBounds

@[expose] public section

/-! Physical Holder Sources are the true original Poisson gradient through
both boundaries of the fixed closed transition annulus. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_c2f13631_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeTransitionGradientSource {R : ℝ} (hR : 0<R) (hR1 : R<1) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 2) :
    Source (HolePhysicalAnnulus 1) α :=
  holePhysicalSource (by norm_num : (0:ℝ)<1)
    (holeClosedCartesianGradientSources hα hα1 (holeRestartPoissonData hR hR1 f) i)

theorem holeTransitionGradientSource_actual {R : ℝ} (hR : 0<R) (hR1 : R<1) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (x : ℝ) (i : Fin 2) :
    values (holeTransitionGradientSource hR hR1 hα hα1 f i)
      (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(x : AddCircle (2*Real.pi))))=
      fderiv ℝ (holeCartesianPoissonValue R f.val.1) (realPolarPoint r.val x)
        (( ![(1,0),(0,1)] : Fin 2 → ℝ×ℝ) i) := by
  let g := holeRestartPoissonData hR hR1 f
  let m := fun t : HoleClosedRadialInterval => realPolarPoint t.val x
  have hm : Continuous m := by dsimp only [m,realPolarPoint]; fun_prop
  have hCG : Continuous (fun t => fderiv ℝ (holeCartesianPoissonValue R f.val.1) (m t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht : R<‖Complex.equivRealProdCLM.symm (m t)‖ := by
      change R<‖Complex.equivRealProdCLM.symm (realPolarPoint t.val x)‖
      rw [complex_encode_realPolarPoint,norm_polarComplexBase (by linarith [t.property.1] : 0<t.val)]
      linarith [t.property.1]
    exact ((contDiffOn_holeCartesianPoisson_closedExterior hR hα hα1 f).contDiffAt
      (closedPhysicalCircleExterior_mem_nhds ht)).continuousAt_fderiv (by norm_num) |>.comp hm.continuousAt
  have hG := hCG.clm_apply (continuous_const : Continuous
    (fun _ : HoleClosedRadialInterval => (( ![(1,0),(0,1)] : Fin 2 → ℝ×ℝ) i)))
  let Q := holeClosedCartesianGradientSources hα hα1 g i
  have hQ : Continuous (fun t : HoleClosedRadialInterval => values Q (t,(x : AddCircle (2*Real.pi)))) :=
    (values Q).continuous.comp (continuous_id.prodMk continuous_const)
  have he (t : HoleClosedRadialInterval) (ht : 1<t.val) :
      values Q (t,(x : AddCircle (2*Real.pi)))=
        fderiv ℝ (holeCartesianPoissonValue R f.val.1) (m t)
          (( ![(1,0),(0,1)] : Fin 2 → ℝ×ℝ) i) := by
    have ha := holeClosedCartesianGradientSources_actual hα hα1 g t ht x i
    have hp : 1<‖Complex.equivRealProdCLM.symm (m t)‖ := by
      change 1<‖Complex.equivRealProdCLM.symm (realPolarPoint t.val x)‖
      rw [complex_encode_realPolarPoint,norm_polarComplexBase (by linarith : 0<t.val)]
      exact ht
    rw [holeCartesianPoisson_gradient_restart hR hR1 f (m t) hp]
    exact ha
  have h := continuous_closedRadial_eq _ _ hQ hG he r
  unfold holeTransitionGradientSource
  rw [holePhysicalSource_values]
  exact h

theorem holeTransitionGradientSource_scaled_norm_le {R : ℝ} (hR : 0<R) (hR1 : R<1) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (i : Fin 2) :
    sourceScaledHolderNorm 1 (holeTransitionGradientSource hR hR1 hα hα1 f i)≤
      (1+Real.pi^(α : ℝ))*(384*poissonC2HolderConstant α*R*‖f‖) := by
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  unfold holeTransitionGradientSource
  apply (holePhysicalSource_scaled_norm_le _ _).trans
  have hg := norm_holeRestartPoissonData_le hR hR1 hα1.le f hf
  have hn := norm_holeClosedCartesianGradientSources_le hα hα1 (holeRestartPoissonData hR hR1 f) i
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hn.trans ((mul_le_mul_of_nonneg_left hg (by positivity : 0≤32*poissonC2HolderConstant α)).trans_eq
    (by simp only [div_one]; ring))

end Steklov.Realization.Analytic
