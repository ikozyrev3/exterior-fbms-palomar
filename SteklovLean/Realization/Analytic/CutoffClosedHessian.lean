module

public import SteklovLean.Realization.Analytic.PoissonClosedHessianWithin

@[expose] public section

/-! The actual fixed cutoff preserves the closed-exterior Hessian wherever
its physical radius is strictly below one. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_f35920cb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeCartesianFixedCutoffValue_eq_poisson {R : ℝ}
    (f : C(AddCircle (2*Real.pi),ℝ)) (p : ℝ×ℝ)
    (hp : ‖Complex.equivRealProdCLM.symm p‖≤1) :
    holeCartesianFixedCutoffValue R f p=holeCartesianPoissonValue R f p := by
  by_cases hz : Complex.equivRealProdCLM.symm p=0
  · have hp0 : p=(0,0) := by
      apply Complex.equivRealProdCLM.symm.injective
      exact hz
    rw [hp0]
    exact (polarScalarCartesian_zero _).trans (polarScalarCartesian_zero _).symm
  · let z := Complex.equivRealProdCLM.symm p
    have hr : 0<‖z‖ := norm_pos_iff.mpr hz
    have he : realPolarPoint ‖z‖ z.arg=p := by
      apply Prod.ext
      · exact Complex.norm_mul_cos_arg z
      · exact Complex.norm_mul_sin_arg z
    rw [← he,holeCartesianFixedCutoffValue_polar R f hr,
      holeCartesianPoissonValue_polar R f hr]
    have hc : filledRadialCutoffDerivative 0 ‖z‖=1 := by
      change filledRadialCutoffProfile ‖z‖=1
      apply filledRadialCutoffProfile.one_of_mem_closedBall
      simpa [Metric.mem_closedBall,Real.dist_eq,filledRadialCutoffProfile,
        abs_of_nonneg (norm_nonneg z)] using hp
    simp only [holeFixedCutoffValue,hc,one_mul]

def holeFixedCutoffClosedHessian {α : ℝ≥0} (R : ℝ) (f : CircleC2Jet α) :
    (ℝ×ℝ) → (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (holeCartesianFixedCutoffValue R f.val.1)
    (closedPhysicalCircleExterior R)) (closedPhysicalCircleExterior R)

theorem holeFixedCutoffClosedHessian_eq {R : ℝ} {α : ℝ≥0}
    (f : CircleC2Jet α) (p : ℝ×ℝ)
    (hp : ‖Complex.equivRealProdCLM.symm p‖<1) :
    holeFixedCutoffClosedHessian R f p=holePoissonClosedHessian R f p := by
  have he : holeCartesianFixedCutoffValue R f.val.1 =ᶠ[𝓝 p]
      holeCartesianPoissonValue R f.val.1 := by
    have hc : Continuous (fun q : ℝ×ℝ => ‖Complex.equivRealProdCLM.symm q‖) :=
      Complex.equivRealProdCLM.symm.continuous.norm
    filter_upwards [hc.continuousAt.eventually_lt_const hp] with q hq
    exact holeCartesianFixedCutoffValue_eq_poisson f.val.1 q hq.le
  have hd : fderivWithin ℝ (holeCartesianFixedCutoffValue R f.val.1)
      (closedPhysicalCircleExterior R) =ᶠ[𝓝 p]
      fderivWithin ℝ (holeCartesianPoissonValue R f.val.1)
      (closedPhysicalCircleExterior R) := by
    filter_upwards [eventually_eventually_nhds.mpr he] with q hq
    have hq' : holeCartesianFixedCutoffValue R f.val.1 =ᶠ[𝓝 q]
        holeCartesianPoissonValue R f.val.1 := hq
    exact hq'.fderivWithin_eq_of_nhds
  exact hd.fderivWithin_eq_of_nhds


end Steklov.Realization.Analytic
