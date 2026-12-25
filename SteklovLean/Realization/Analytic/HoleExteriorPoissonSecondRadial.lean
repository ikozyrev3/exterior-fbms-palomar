module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import SteklovLean.Realization.Analytic.FilledCylinderMeanSource
public import SteklovLean.Realization.Analytic.HoleExteriorPoissonRadial

@[expose] public section

/-! Actual second physical radial derivative, with cubic radius decay. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set
local instance localInstance_e2094241_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeExteriorPoissonSecondRadialSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    Source (AddCircle (2*Real.pi)) α :=
  (1/r^2) • (holeExteriorPoissonSource hR hr (poissonNormalHolderCLM hα hα1 f).val.1-
    holeExteriorPoissonSource hR hr f.val.2.2)


def holeExteriorPoissonRadialValue (R : ℝ) (f : C(AddCircle (2*Real.pi),ℝ))
    (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  logarithmicPoissonRadial f (Real.log (r/R)) θ/r

theorem holeExteriorPoissonRadialValue_hasDerivAt {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivAt (fun s => holeExteriorPoissonRadialValue R f.val.1 s θ)
      (values (holeExteriorPoissonSecondRadialSource hR hr.le hα hα1 f) θ) r := by
  have hr0 := hR.trans hr
  have ht : 0<Real.log (r/R) := Real.log_pos ((one_lt_div hR).mpr hr)
  have hg : HasDerivAt (fun s : ℝ => Real.log (s/R)) (1/r) r := by
    have h := ((hasDerivAt_id r).div_const R).log (div_ne_zero hr0.ne' hR.ne')
    convert! h using 1 <;> dsimp only [id_eq] <;> field_simp <;> ring
  have h := (hasDerivAt_logarithmicPoissonRadial_jet f ⟨Real.log (r/R),ht.le⟩ ht θ).comp r hg
  have he : Real.exp (-Real.log (r/R))=R/r := by
    rw [Real.exp_neg,Real.exp_log (div_pos hr0 hR),inv_div]
  have hfirst := logarithmicPoissonRadial_eq_negative_normal hα hα1 f ht θ
  rw [he] at hfirst
  have hsecond : halfCylinderPoissonJetSecondRadial f (⟨Real.log (r/R),ht.le⟩,θ)=
      -circlePoissonFamily (R/r) (sourceToContinuousCLM α f.val.2.2) θ := by
    change -circlePoissonFamily (Real.exp (-Real.log (r/R))) _ θ=_
    rw [he]
  rw [hsecond] at h
  have hd := h.div (hasDerivAt_id r) hr0.ne'
  dsimp only [Function.comp_def,id_eq] at hd
  have hcoeff : ((-circlePoissonFamily (R/r) (sourceToContinuousCLM α f.val.2.2) θ*(1/r))*r-
      logarithmicPoissonRadial f.val.1 (Real.log (r/R)) θ*1)/r^2=
      values (holeExteriorPoissonSecondRadialSource hR hr.le hα hα1 f) θ := by
    rw [hfirst]
    change _=(1/r^2)*(values (holeExteriorPoissonSource hR hr.le
      (poissonNormalHolderCLM hα hα1 f).val.1) θ-values (holeExteriorPoissonSource hR hr.le f.val.2.2) θ)
    rw [holeExteriorPoissonSource_interior hR hr,holeExteriorPoissonSource_interior hR hr]
    simp only [circlePoissonFamily_eq (div_nonneg hR.le hr0.le) ((div_lt_one hr0).mpr hr),circlePoissonSourceCLM_values]
    change ((-(∫ y, circlePoissonKernel (R/r) y*values f.val.2.2 (θ-y) ∂AddCircle.haarAddCircle)*(1/r))*r-
        (-(∫ y, circlePoissonKernel (R/r) y*values (poissonNormalHolderCLM hα hα1 f).val.1 (θ-y) ∂AddCircle.haarAddCircle))*1)/r^2=
      (1/r^2)*((∫ y, circlePoissonKernel (R/r) y*values (poissonNormalHolderCLM hα hα1 f).val.1 (θ-y) ∂AddCircle.haarAddCircle)-
        (∫ y, circlePoissonKernel (R/r) y*values f.val.2.2 (θ-y) ∂AddCircle.haarAddCircle))
    field_simp
    <;> ring
  rw [hcoeff] at hd
  simpa only [holeExteriorPoissonRadialValue,Function.comp_def,id_eq] using! hd

theorem holeExteriorPoissonRadialValue_eq_source {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    holeExteriorPoissonRadialValue R f.val.1 r θ=
      values (holeExteriorPoissonRadialSource hR hr.le hα hα1 f) θ := by
  have hr0 := hR.trans hr
  have ht := Real.log_pos ((one_lt_div hR).mpr hr)
  unfold holeExteriorPoissonRadialValue
  rw [logarithmicPoissonRadial_eq_negative_normal hα hα1 f ht θ]
  have he : Real.exp (-Real.log (r/R))=R/r := by
    rw [Real.exp_neg,Real.exp_log (div_pos hr0 hR),inv_div]
  rw [he]
  have hv := holeExteriorPoissonContinuous_source_values hR
    (poissonNormalHolderCLM hα hα1 f).val.1 (⟨r,hr.le⟩ : Ici R) θ
  change circlePoissonFamily (R/r) (sourceToContinuousCLM α
    (poissonNormalHolderCLM hα hα1 f).val.1) θ=values (holeExteriorPoissonSource hR hr.le
      (poissonNormalHolderCLM hα hα1 f).val.1) θ at hv
  rw [hv]
  change -values (holeExteriorPoissonSource hR hr.le (poissonNormalHolderCLM hα hα1 f).val.1) θ/r=
    (-1/r)*values (holeExteriorPoissonSource hR hr.le (poissonNormalHolderCLM hα hα1 f).val.1) θ
  ring

theorem holeExteriorPoissonValue_deriv_eq_radial {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    deriv (fun s => holeExteriorPoissonValue R f.val.1 s θ) r=
      holeExteriorPoissonRadialValue R f.val.1 r θ :=
  (holeExteriorPoissonValue_hasDerivAt hR hr hα hα1 f θ).deriv.trans
    (holeExteriorPoissonRadialValue_eq_source hR hr hα hα1 f θ).symm

theorem holeExteriorPoissonValue_hasSecondDerivAt {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivAt (fun s => deriv (fun x => holeExteriorPoissonValue R f.val.1 x θ) s)
      (values (holeExteriorPoissonSecondRadialSource hR hr.le hα hα1 f) θ) r := by
  have he : (fun s => deriv (fun x => holeExteriorPoissonValue R f.val.1 x θ) s)
      =ᶠ[nhds r] (fun s => holeExteriorPoissonRadialValue R f.val.1 s θ) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact holeExteriorPoissonValue_deriv_eq_radial hR hs hα hα1 f θ
  exact (holeExteriorPoissonRadialValue_hasDerivAt hR hr hα hα1 f θ).congr_of_eventuallyEq he

end Steklov.Realization.Analytic
