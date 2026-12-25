module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.CircleValueHolderProjection
public import SteklovLean.Realization.Analytic.HoleExteriorPoissonHarmonic
public import SteklovLean.Realization.Analytic.SecondDerivativeProductFields

@[expose] public section

/-! The exact polar residual of a radial cutoff times the exterior Poisson value. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set
local instance localInstance_2b083f2b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holePoissonValueSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) : Source (AddCircle (2*Real.pi)) α :=
  holeExteriorPoissonSource hR hr (circleC2ValueHolderSource hα1 f)

theorem holePoissonValueSource_values {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) (θ : AddCircle (2*Real.pi)) :
    values (holePoissonValueSource hR hr hα1 f) θ=holeExteriorPoissonValue R f.val.1 r θ := by
  rw [holeExteriorPoissonValue_eq_continuous hR hr]
  exact (holeExteriorPoissonContinuous_source_values hR (circleC2ValueHolderSource hα1 f) ⟨r,hr⟩ θ).symm

def holePoissonCutoffResidualSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (χ1 χ2 : ℝ) : Source (AddCircle (2*Real.pi)) α :=
  (χ2+χ1/r) • holePoissonValueSource hR hr hα1.le f+
    (2*χ1) • holeExteriorPoissonRadialSource hR hr hα hα1 f

theorem holePoissonCutoffResidualSource_values {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (χ1 χ2 : ℝ) (θ : AddCircle (2*Real.pi)) :
    values (holePoissonCutoffResidualSource hR hr.le hα hα1 f χ1 χ2) θ=
      (χ2+χ1/r)*holeExteriorPoissonValue R f.val.1 r θ+
        2*χ1*holeExteriorPoissonRadialValue R f.val.1 r θ := by
  change (χ2+χ1/r)*values (holePoissonValueSource hR hr.le hα1.le f) θ+
    (2*χ1)*values (holeExteriorPoissonRadialSource hR hr.le hα hα1 f) θ=_
  rw [holePoissonValueSource_values,← holeExteriorPoissonRadialValue_eq_source hR hr hα hα1 f θ]

theorem holePoisson_radial_cutoff_residual {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (χ χ1 : ℝ → ℝ) (χ2 : ℝ)
    (hχ : ∀ s, R<s → HasDerivAt χ (χ1 s) s) (hχ1 : HasDerivAt χ1 χ2 r) (θ : ℝ) :
    deriv (fun s => deriv (fun x => χ x*holeExteriorPoissonValue R f.val.1 x
      (θ : AddCircle (2*Real.pi))) s) r+
      deriv (fun x => χ x*holeExteriorPoissonValue R f.val.1 x (θ : AddCircle (2*Real.pi))) r/r+
      deriv (fun φ : ℝ => deriv (fun ψ : ℝ => χ r*holeExteriorPoissonValue R f.val.1 r
        (ψ : AddCircle (2*Real.pi))) φ) θ/r^2=
      values (holePoissonCutoffResidualSource hR hr.le hα hα1 f (χ1 r) χ2) (θ : AddCircle (2*Real.pi)) := by
  let u : ℝ → ℝ := fun s => holeExteriorPoissonValue R f.val.1 s (θ : AddCircle (2*Real.pi))
  let u1 : ℝ → ℝ := fun s => holeExteriorPoissonRadialValue R f.val.1 s (θ : AddCircle (2*Real.pi))
  have hu (s : ℝ) (hs : R<s) : HasDerivAt u (u1 s) s := by
    have h := holeExteriorPoissonValue_hasDerivAt hR hs hα hα1 f (θ : AddCircle (2*Real.pi))
    rw [← holeExteriorPoissonRadialValue_eq_source hR hs hα hα1 f _] at h
    exact h
  have hu1 := holeExteriorPoissonRadialValue_hasDerivAt hR hr hα hα1 f (θ : AddCircle (2*Real.pi))
  have hsecond := hasSecondDerivAt_product_fields hr χ χ1 u u1 hχ hu hχ1 hu1
  have hfirst : deriv (fun x => χ x*u x) r=χ1 r*u r+χ r*u1 r :=
    ((hχ r hr).mul (hu r hr)).deriv
  rw [hsecond.deriv,hfirst]
  simp only [deriv_const_mul_field]
  rw [holePoissonCutoffResidualSource_values hR hr hα hα1 f (χ1 r) χ2 (θ : AddCircle (2*Real.pi))]
  have hpolar := holeExteriorPoissonValue_polar_harmonic hR hr hα hα1 f θ
  rw [(holeExteriorPoissonValue_hasSecondDerivAt hR hr hα hα1 f _).deriv,
    holeExteriorPoissonValue_deriv_eq_radial hR hr hα hα1 f _] at hpolar
  dsimp only [u,u1] at *
  linear_combination χ r*hpolar


end Steklov.Realization.Analytic
