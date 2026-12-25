module

public import SteklovLean.Realization.Analytic.HoleExteriorPoissonMixed
public import SteklovLean.Realization.Analytic.HoleExteriorPoissonSecondRadial

@[expose] public section

/-! Actual angular derivatives and the physical polar harmonic equation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set Neck
local instance localInstance_c60575f9_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeExteriorPoissonAngularSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) : Source (AddCircle (2*Real.pi)) α :=
  holeExteriorPoissonSource hR hr (circleC2FirstHolderSource hα1 f)

theorem holeExteriorPoissonValue_angle_hasDerivAt {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => holeExteriorPoissonValue R f.val.1 r (φ : AddCircle (2*Real.pi)))
      (values (holeExteriorPoissonAngularSource hR hr hα1 f) (θ : AddCircle (2*Real.pi))) θ := by
  have hd := hasDerivAt_circlePoissonFamily f.val.1 f.val.2.1 (circleC2Jet_first_hasDerivAt f) (R/r) θ
  have he : (fun φ : ℝ => holeExteriorPoissonValue R f.val.1 r (φ : AddCircle (2*Real.pi)))=
      (fun φ : ℝ => circlePoissonFamily (R/r) f.val.1 (φ : AddCircle (2*Real.pi))) := by
    funext φ
    exact holeExteriorPoissonValue_eq_continuous hR hr f.val.1 _
  rw [he]
  have hv := holeExteriorPoissonContinuous_source_values hR (circleC2FirstHolderSource hα1 f)
    (⟨r,hr⟩ : Ici R) (θ : AddCircle (2*Real.pi))
  change circlePoissonFamily (R/r) f.val.2.1 (θ : AddCircle (2*Real.pi))=
    values (holeExteriorPoissonAngularSource hR hr hα1 f) (θ : AddCircle (2*Real.pi)) at hv
  rw [← hv]
  exact hd

theorem holeExteriorPoissonAngularSource_hasDerivAt {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => values (holeExteriorPoissonAngularSource hR hr hα1 f)
      (φ : AddCircle (2*Real.pi)))
      (values (holeExteriorPoissonSource hR hr f.val.2.2) (θ : AddCircle (2*Real.pi))) θ := by
  let g : CircleC1Jet α := ⟨(circleC2FirstHolderSource hα1 f,f.val.2.2),
    (mem_circleC1JetSubmodule_iff_derivative _).mpr (circleC2Jet_second_hasDerivAt f)⟩
  exact holeExteriorPoissonSource_c1_derivative hR hr g θ

theorem norm_holeExteriorPoissonAngularSource_le {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) :
    ‖holeExteriorPoissonAngularSource hR hr hα1 f‖≤(12*R/r)*‖circleC2FirstHolderSource hα1 f‖ := by
  have hm := angularMoment_first_coordinate_derivative f.val.1 f.val.2.1
    (circleC2Jet_first_hasDerivAt f) false 0
  have hmean : (∫ θ, values (circleC2FirstHolderSource hα1 f) θ ∂AddCircle.haarAddCircle)=0 := by
    simpa only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,
      fourier_zero,Complex.one_re,one_mul,Int.cast_zero,zero_mul,circleC2FirstHolderSource_values] using! hm
  exact norm_holeExteriorPoissonSource_le hR hr _ hmean

theorem holeExteriorPoisson_polar_source_equation {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    holeExteriorPoissonSecondRadialSource hR hr hα hα1 f+
      (1/r) • holeExteriorPoissonRadialSource hR hr hα hα1 f+
      (1/r^2) • holeExteriorPoissonSource hR hr f.val.2.2=0 := by
  apply source_ext
  intro θ
  change (1/r^2)*(values (holeExteriorPoissonSource hR hr (poissonNormalHolderCLM hα hα1 f).val.1) θ-
    values (holeExteriorPoissonSource hR hr f.val.2.2) θ)+
    (1/r)*((-1/r)*values (holeExteriorPoissonSource hR hr (poissonNormalHolderCLM hα hα1 f).val.1) θ)+
    (1/r^2)*values (holeExteriorPoissonSource hR hr f.val.2.2) θ=0
  ring

theorem holeExteriorPoissonValue_polar_harmonic {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (θ : ℝ) :
    deriv (fun s => deriv (fun x => holeExteriorPoissonValue R f.val.1 x
      (θ : AddCircle (2*Real.pi))) s) r+
      deriv (fun s => holeExteriorPoissonValue R f.val.1 s (θ : AddCircle (2*Real.pi))) r/r+
      deriv (fun φ : ℝ => deriv (fun ψ : ℝ => holeExteriorPoissonValue R f.val.1 r
        (ψ : AddCircle (2*Real.pi))) φ) θ/r^2=0 := by
  have he : (fun φ : ℝ => deriv (fun ψ : ℝ => holeExteriorPoissonValue R f.val.1 r
      (ψ : AddCircle (2*Real.pi))) φ)=
      (fun φ : ℝ => values (holeExteriorPoissonAngularSource hR hr.le hα1.le f)
        (φ : AddCircle (2*Real.pi))) := funext fun φ =>
    (holeExteriorPoissonValue_angle_hasDerivAt hR hr.le hα1.le f φ).deriv
  rw [(holeExteriorPoissonValue_hasSecondDerivAt hR hr hα hα1 f _).deriv,
    (holeExteriorPoissonValue_hasDerivAt hR hr hα hα1 f _).deriv,he,
    (holeExteriorPoissonAngularSource_hasDerivAt hR hr.le hα1.le f θ).deriv]
  have h := congrArg (fun q : Source (AddCircle (2*Real.pi)) α => values q (θ : AddCircle (2*Real.pi)))
    (holeExteriorPoisson_polar_source_equation hR hr.le hα hα1 f)
  change values (holeExteriorPoissonSecondRadialSource hR hr.le hα hα1 f) _+
    (1/r)*values (holeExteriorPoissonRadialSource hR hr.le hα hα1 f) _+
    (1/r^2)*values (holeExteriorPoissonSource hR hr.le f.val.2.2) _=0 at h
  simpa only [div_eq_mul_inv,one_div,mul_comm,mul_one] using h

end Steklov.Realization.Analytic
