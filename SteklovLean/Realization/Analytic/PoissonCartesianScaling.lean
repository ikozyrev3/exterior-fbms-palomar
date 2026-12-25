module

public import SteklovLean.Realization.Analytic.HolePoissonCartesianC2
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields

@[expose] public section

/-! Exact scaling of actual Cartesian Poisson functions and genuine second
Frechet derivatives, with no prescribed Hessian scaling as a hypothesis. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_acc48863_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem polarScalarCartesian_zero (F : ℝ → AddCircle (2*Real.pi) → ℝ) :
    polarScalarCartesian F (0,0)=0 := by
  classical
  unfold polarScalarCartesian
  apply dif_neg
  rintro ⟨p,hp,he⟩
  have h := congrArg (fun z : ℝ×ℝ => z.1^2+z.2^2) he
  rw [realPolarPoint_radius_sq] at h
  norm_num at h
  nlinarith

theorem holeCartesianPoissonValue_scale_polar {R r : ℝ} (hR : 0<R) (hr : 0<r)
    {α : ℝ≥0} (f : CircleC2Jet α) (x : ℝ) :
    holeCartesianPoissonValue R f.val.1 (realPolarPoint r x)=
      holeCartesianPoissonValue 1 f.val.1 (R⁻¹ • realPolarPoint r x) := by
  have he : R⁻¹ • realPolarPoint r x=realPolarPoint (r/R) x := by
    ext <;> simp only [realPolarPoint,Prod.smul_mk,smul_eq_mul] <;> ring
  rw [he,holeCartesianPoissonValue_polar R f.val.1 hr,
    holeCartesianPoissonValue_polar 1 f.val.1 (div_pos hr hR)]
  unfold holeExteriorPoissonValue
  rw [div_one]

theorem holeCartesianPoissonValue_scale {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (f : CircleC2Jet α) :
    holeCartesianPoissonValue R f.val.1=(fun z => holeCartesianPoissonValue 1 f.val.1 (R⁻¹ • z)) := by
  funext z
  by_cases hz : Complex.equivRealProdCLM.symm z=0
  · have hz0 : z=(0,0) := by
      apply Complex.equivRealProdCLM.symm.injective
      change Complex.equivRealProdCLM.symm z=0
      exact hz
    rw [hz0]
    simp only [Prod.smul_mk,smul_zero]
    exact (polarScalarCartesian_zero _).trans (polarScalarCartesian_zero _).symm
  · let q := Complex.equivRealProdCLM.symm z
    have hr : 0<‖q‖ := norm_pos_iff.mpr hz
    have he : realPolarPoint ‖q‖ q.arg=z := by
      apply Prod.ext
      · exact Complex.norm_mul_cos_arg q
      · exact Complex.norm_mul_sin_arg q
    rw [← he]
    exact holeCartesianPoissonValue_scale_polar hR hr f q.arg

theorem second_fderiv_comp_smul (f : (ℝ×ℝ)→ℝ) (c : ℝ) (p v w : ℝ×ℝ) :
    fderiv ℝ (fderiv ℝ (fun z => f (c • z))) p v w=
      c^2*fderiv ℝ (fderiv ℝ f) (c • p) v w := by
  have he : fderiv ℝ (fun z => f (c • z))=(fun z => c • fderiv ℝ f (c • z)) :=
    funext (fun z => fderiv_comp_smul c)
  rw [he]
  change (fderiv ℝ (c • (fun z => fderiv ℝ f (c • z))) p) v w=_
  rw [fderiv_const_smul_field]
  change (c • fderiv ℝ (fun z => fderiv ℝ f (c • z)) p) v w=_
  rw [fderiv_comp_smul]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem holeCartesianPoisson_hessian_scale {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (f : CircleC2Jet α) (p v w : ℝ×ℝ) :
    R^2*fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue R f.val.1)) (R • p) v w=
      fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue 1 f.val.1)) p v w := by
  rw [holeCartesianPoissonValue_scale hR f,second_fderiv_comp_smul]
  rw [smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  field_simp

end Steklov.Realization.Analytic
