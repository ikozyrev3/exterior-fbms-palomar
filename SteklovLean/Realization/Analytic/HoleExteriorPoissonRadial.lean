module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonNormalInverse
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialPropagation
public import SteklovLean.Realization.Analytic.HoleExteriorPoisson

@[expose] public section

/-! The genuine physical radial derivative of the exterior Poisson seed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set
local instance localInstance_e00bb778_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem logarithmicPoissonRadial_eq_negative_normal {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    {t : ℝ} (ht : 0<t) (θ : AddCircle (2*Real.pi)) :
    logarithmicPoissonRadial f.val.1 t θ=
      -circlePoissonFamily (Real.exp (-t))
        (sourceToContinuousCLM α (poissonNormalHolderCLM hα hα1 f).val.1) θ := by
  let T : Ici (0 : ℝ) := ⟨t,ht.le⟩
  have hb : (halfCylinderPoissonJetRadial f).curry ⟨0,by simp⟩=
      -(sourceToContinuousCLM α (poissonNormalHolderCLM hα hα1 f).val.1) := by
    ext φ
    exact (neg_eq_iff_eq_neg.mpr (poissonNormalValueHolderCLM_values hα hα1 f φ)).symm
  have h := congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F θ)
    (halfCylinderPoissonJetRadial_propagation f T)
  rw [hb] at h
  change circlePoissonFamily (Real.exp (-t)) (-sourceToContinuousCLM α
    (poissonNormalHolderCLM hα hα1 f).val.1) θ=halfCylinderPoissonJetRadial f (T,θ) at h
  rw [map_neg,ContinuousMap.neg_apply,halfCylinderPoissonJetRadial_eq f T ht θ] at h
  exact h.symm

def holeExteriorPoissonRadialSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    Source (AddCircle (2*Real.pi)) α :=
  (-1/r) • holeExteriorPoissonSource hR hr (poissonNormalHolderCLM hα hα1 f).val.1

theorem norm_holeExteriorPoissonRadialSource_le {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ‖holeExteriorPoissonRadialSource hR hr hα hα1 f‖≤
      (12*R/r^2)*‖(poissonNormalHolderCLM hα hα1 f).val.1‖ := by
  let N : Source (AddCircle (2*Real.pi)) α := (poissonNormalHolderCLM hα hα1 f).val.1
  have hm := (mem_circleMeanZeroC1Submodule_iff _).mp
    (poissonNormalHolderCLM_mem_meanZero hα hα1 f)
  have hmean : (∫ θ, values N θ ∂AddCircle.haarAddCircle)=0 := hm
  have hn := norm_holeExteriorPoissonSource_le hR hr N hmean
  have hr0 := hR.trans_le hr
  change ‖(-1/r) • holeExteriorPoissonSource hR hr N‖≤(12*R/r^2)*‖N‖
  calc
    _ = |(-1 : ℝ)/r| *‖holeExteriorPoissonSource hR hr N‖ := norm_smul _ _
    _ = (1/r)*‖holeExteriorPoissonSource hR hr N‖ := by
      rw [abs_div,abs_neg,abs_one,abs_of_pos hr0]
    _ ≤ (1/r)*((12*R/r)*‖N‖) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

def holeExteriorPoissonValue (R : ℝ) (f : C(AddCircle (2*Real.pi),ℝ))
    (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  logarithmicPoissonValue f (Real.log (r/R)) θ

theorem holeExteriorPoissonValue_hasDerivAt {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivAt (fun s => holeExteriorPoissonValue R f.val.1 s θ)
      (values (holeExteriorPoissonRadialSource hR hr.le hα hα1 f) θ) r := by
  have hr0 := hR.trans hr
  have hratio : 0<r/R := div_pos hr0 hR
  have ht : 0<Real.log (r/R) := Real.log_pos ((one_lt_div hR).mpr hr)
  have hg : HasDerivAt (fun s : ℝ => Real.log (s/R)) (1/r) r := by
    have hg := ((hasDerivAt_id r).div_const R).log (ne_of_gt hratio)
    convert! hg using 1 <;> dsimp only [id_eq] <;> field_simp <;> ring
  have h := (hasDerivAt_logarithmicPoissonValue f.val.1 ht θ).comp r hg
  rw [logarithmicPoissonRadial_eq_negative_normal hα hα1 f ht θ] at h
  have he : Real.exp (-Real.log (r/R))=R/r := by
    rw [Real.exp_neg,Real.exp_log hratio,inv_div]
  rw [he,circlePoissonFamily_eq (div_nonneg hR.le hr0.le) ((div_lt_one hr0).mpr hr)] at h
  have hd : HasDerivAt (fun s => holeExteriorPoissonValue R f.val.1 s θ)
      (-(circleKernelConvolutionMap
        ⟨circlePoissonKernel (R/r),continuous_circlePoissonKernel
          (div_nonneg hR.le hr0.le) ((div_lt_one hr0).mpr hr)⟩
        (sourceToContinuousCLM α (poissonNormalHolderCLM hα hα1 f).val.1) θ)*(1/r)) r := by
    simpa only [Function.comp_def,holeExteriorPoissonValue] using! h
  apply hd.congr_deriv
  change _=(-1/r)*values (holeExteriorPoissonSource hR hr.le
    (poissonNormalHolderCLM hα hα1 f).val.1) θ
  rw [holeExteriorPoissonSource_interior hR hr,circlePoissonSourceCLM_values]
  change (-((∫ y, circlePoissonKernel (R/r) y*
    values (poissonNormalHolderCLM hα hα1 f).val.1 (θ-y) ∂AddCircle.haarAddCircle)))*(1/r)=_
  ring

theorem holeExteriorPoissonValue_eq_continuous {R r : ℝ} (hR : 0<R) (hr : R≤r)
    (f : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    holeExteriorPoissonValue R f r θ=
      holeExteriorPoissonContinuous hR f ⟨r,hr⟩ θ := by
  change circlePoissonFamily (Real.exp (-Real.log (r/R))) f θ=circlePoissonFamily (R/r) f θ
  rw [Real.exp_neg,Real.exp_log (div_pos (hR.trans_le hr) hR),inv_div]

theorem holeExteriorPoissonValue_hasDerivWithinAt_boundary {R : ℝ} (hR : 0<R)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => holeExteriorPoissonValue R f.val.1 s θ)
      (-values (poissonNormalHolderCLM hα hα1 f).val.1 θ/R) (Ici R) R := by
  have hg : HasDerivAt (fun s : ℝ => Real.log (s/R)) (1/R) R := by
    have h := ((hasDerivAt_id R).div_const R).log (div_ne_zero hR.ne' hR.ne')
    convert! h using 1 <;> dsimp only [id_eq] <;> field_simp <;> ring
  have hm : MapsTo (fun s : ℝ => Real.log (s/R)) (Ici R) (Ici (0 : ℝ)) := by
    intro s hs
    exact Real.log_nonneg ((one_le_div hR).mpr hs)
  have h := (hasDerivWithinAt_logarithmicPoissonValue_boundary f θ).comp_of_eq R
    hg.hasDerivWithinAt hm (by simp [hR.ne'])
  have htrace := poissonNormalValueHolderCLM_values hα hα1 f θ
  have he : halfCylinderPoissonJetRadial f (⟨0,by simp⟩,θ)=
      -values (poissonNormalHolderCLM hα hα1 f).val.1 θ := by
    change halfCylinderPoissonJetRadial f (⟨0,by simp⟩,θ)=
      -values (poissonNormalValueHolderCLM hα hα1 f) θ
    linarith only [htrace]
  rw [he] at h
  simpa only [Function.comp_def,holeExteriorPoissonValue,mul_one_div] using! h


theorem norm_holeExteriorPoissonRadialSource_le_data {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ‖holeExteriorPoissonRadialSource hR hr hα hα1 f‖≤
      (12*R/r^2)*(poissonNormalHolderConstant α*‖f‖) := by
  have hN : ‖(poissonNormalHolderCLM hα hα1 f).val.1‖≤poissonNormalHolderConstant α*‖f‖ :=
    (norm_fst_le (poissonNormalHolderCLM hα hα1 f).val).trans
      (((poissonNormalHolderCLM hα hα1).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (norm_poissonNormalHolderCLM_le hα hα1) (norm_nonneg f)))
  exact (norm_holeExteriorPoissonRadialSource_le hR hr hα hα1 f).trans
    (mul_le_mul_of_nonneg_left hN (div_nonneg (mul_nonneg (by norm_num) hR.le) (sq_nonneg r)))

end Steklov.Realization.Analytic
