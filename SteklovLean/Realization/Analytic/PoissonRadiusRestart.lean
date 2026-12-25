module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonC2Decay
public import SteklovLean.Realization.Analytic.PoissonClosedHessianWithin

@[expose] public section

/-! Exact restart of the actual exterior Poisson problem at a larger
physical circle, retaining actual closed-domain Hessians. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_faaa03bb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeRestartPoissonData {R s : ℝ} (hR : 0<R) (hRs : R<s) {α : ℝ≥0}
    (f : CircleC2Jet α) : CircleC2Jet α :=
  circlePoissonC2Jet (div_nonneg hR.le (hR.trans hRs).le)
    ((div_lt_one (hR.trans hRs)).mpr hRs) f

theorem norm_holeRestartPoissonData_le {R s : ℝ} (hR : 0<R) (hRs : R<s) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeRestartPoissonData hR hRs f‖≤12*(R/s)*‖f‖ :=
  norm_circlePoissonC2Jet_meanZero_le _ _ hα1 f hf

theorem holeCartesianPoissonValue_restart {R s : ℝ} (hR : 0<R) (hRs : R<s)
    {α : ℝ≥0} (f : CircleC2Jet α) :
    EqOn (holeCartesianPoissonValue R f.val.1)
      (holeCartesianPoissonValue s (holeRestartPoissonData hR hRs f).val.1)
      (closedPhysicalCircleExterior s) := by
  intro p hp
  let z := Complex.equivRealProdCLM.symm p
  have hs : 0<s := hR.trans hRs
  have hr : 0<‖z‖ := hs.trans_le hp
  have he : realPolarPoint ‖z‖ z.arg=p := by
    apply Prod.ext
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  have hdata : (holeRestartPoissonData hR hRs f).val.1=circlePoissonFamily (R/s) f.val.1 := by
    unfold holeRestartPoissonData
    rw [circlePoissonC2Jet_value_map,circlePoissonFamily_eq]
  rw [← he,holeCartesianPoissonValue_polar R f.val.1 hr,
    holeCartesianPoissonValue_polar s _ hr,
    holeExteriorPoissonValue_eq_continuous hR (hRs.le.trans hp),
    holeExteriorPoissonValue_eq_continuous hs hp,hdata]
  change circlePoissonFamily (R/‖z‖) f.val.1 _=
    circlePoissonFamily (s/‖z‖) (circlePoissonFamily (R/s) f.val.1) _
  rw [circlePoissonFamily_semigroup (div_nonneg hs.le hr.le) ((div_le_one hr).mpr hp)
    (div_nonneg hR.le hs.le) ((div_le_one hs).mpr hRs.le)]
  congr 2
  field_simp

theorem holePoissonClosedHessian_restart {R s : ℝ} (hR : 0<R) (hRs : R<s) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (p : ℝ×ℝ) (hp : p∈closedPhysicalCircleExterior s) :
    holePoissonClosedHessian R f p=
      holePoissonClosedHessian s (holeRestartPoissonData hR hRs f) p := by
  have hs : 0<s := hR.trans hRs
  have hsub : closedPhysicalCircleExterior s⊆closedPhysicalCircleExterior R := fun q hq => hRs.le.trans hq
  have hrestr := fderivWithin_fderivWithin_eq_of_mem_nhdsWithin
    (Filter.mem_of_superset self_mem_nhdsWithin hsub)
    (contDiffOn_holeCartesianPoisson_closedExterior hR hα hα1 f p (hsub hp))
    (uniqueDiffOn_closedPhysicalCircleExterior hs) (uniqueDiffOn_closedPhysicalCircleExterior hR) hp
  have he := holeCartesianPoissonValue_restart hR hRs f
  have hd : EqOn (fderivWithin ℝ (holeCartesianPoissonValue R f.val.1) (closedPhysicalCircleExterior s))
      (fderivWithin ℝ (holeCartesianPoissonValue s (holeRestartPoissonData hR hRs f).val.1)
        (closedPhysicalCircleExterior s)) (closedPhysicalCircleExterior s) :=
    fun q hq => fderivWithin_congr' he hq
  exact hrestr.symm.trans (fderivWithin_congr' hd hp)

end Steklov.Realization.Analytic
