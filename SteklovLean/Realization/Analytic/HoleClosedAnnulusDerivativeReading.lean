module

public import SteklovLean.Realization.Analytic.HoleClosedAnnulusPhysicalJet
public import SteklovLean.Realization.Analytic.HoleExteriorPoissonRadial

@[expose] public section

/-! Actual radial derivatives of the closed normalized physical Poisson
fields, identified with the jointly Holder sources including s=1. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_fed686da_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeClosedPolarCoordinate {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (i : Fin 6) (s : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  values ((filledPoissonCompatibleJet hα hα1 f).val i) (halfLineRetraction 0 (Real.log s),θ)

theorem holeClosedPoissonCoordinateSource_reading {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 6)
    (p : HoleClosedPolarAnnulus) :
    values (holeClosedPoissonCoordinateSource hα hα1 f i) p=
      holeClosedPolarCoordinate hα hα1 f i p.1.val p.2 := by
  unfold holeClosedPolarCoordinate
  have hr : halfLineRetraction 0 (Real.log p.1.val)=
      (⟨Real.log p.1.val,Real.log_nonneg p.1.property.1⟩ : Ici (0 : ℝ)) :=
    Subtype.ext (halfLineRetraction_eq (Real.log_nonneg p.1.property.1))
  rw [hr]
  rfl

theorem holeClosedPolarCoordinate_radial {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 3)
    {s : ℝ} (hs : 1≤s) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun r => holeClosedPolarCoordinate hα hα1 f
      (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1 r θ)
      (holeClosedPolarCoordinate hα hα1 f (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 s θ/s)
      (Ici 1) s := by
  let J := filledPoissonCompatibleJet hα hα1 f
  let t : Ici (0 : ℝ) := ⟨Real.log s,Real.log_nonneg hs⟩
  have hj := filledC2HolderJet_radial_derivative J i t θ
  have hlog := (Real.hasDerivAt_log (by linarith : s≠0)).hasDerivWithinAt (s := Ici 1)
  have hm : MapsTo Real.log (Ici 1) (Ici 0) := fun r hr => Real.log_nonneg hr
  have hc := hj.comp s hlog hm
  have hr : halfLineRetraction 0 (Real.log s)=t := Subtype.ext (halfLineRetraction_eq (Real.log_nonneg hs))
  apply hc.congr_deriv
  change values (J.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)*s⁻¹=_
  unfold holeClosedPolarCoordinate
  rw [hr]
  rfl


theorem holeClosedPhysicalPoisson_second_radial {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (p : HoleClosedPolarAnnulus) :
    HasDerivWithinAt (fun r => holeClosedPolarCoordinate hα hα1 f 1 r p.2/r)
      (values (holeClosedPhysicalPoissonCoordinates hα hα1 f 3) p) (Ici 1) p.1.val := by
  have hd := holeClosedPolarCoordinate_radial hα hα1 f 1 p.1.property.1 p.2
  change HasDerivWithinAt _ (holeClosedPolarCoordinate hα hα1 f 3 p.1.val p.2/p.1.val) _ _ at hd
  have hs : p.1.val≠0 := by have hp := p.1.property.1; linarith
  have he := hd.div (hasDerivWithinAt_id p.1.val (Ici 1)) hs
  apply he.congr_deriv
  rw [holeClosedPhysicalPoissonCoordinates_values]
  simp only [id_eq,mul_one]
  change (holeClosedPolarCoordinate hα hα1 f 3 p.1.val p.2/p.1.val*p.1.val-
      holeClosedPolarCoordinate hα hα1 f 1 p.1.val p.2)/p.1.val^2=
    p.1.val⁻¹*p.1.val⁻¹*(values (holeClosedPoissonCoordinateSource hα hα1 f 3) p-
      values (holeClosedPoissonCoordinateSource hα hα1 f 1) p)
  rw [holeClosedPoissonCoordinateSource_reading,holeClosedPoissonCoordinateSource_reading]
  field_simp
  <;> ring

theorem holeClosedPhysicalPoisson_mixed_radial {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (p : HoleClosedPolarAnnulus) :
    HasDerivWithinAt (fun r => holeClosedPolarCoordinate hα hα1 f 2 r p.2)
      (values (holeClosedPhysicalPoissonCoordinates hα hα1 f 4) p) (Ici 1) p.1.val := by
  have hd := holeClosedPolarCoordinate_radial hα hα1 f 2 p.1.property.1 p.2
  change HasDerivWithinAt _ (holeClosedPolarCoordinate hα hα1 f 4 p.1.val p.2/p.1.val) _ _ at hd
  apply hd.congr_deriv
  rw [holeClosedPhysicalPoissonCoordinates_values]
  change _=p.1.val⁻¹*values (holeClosedPoissonCoordinateSource hα hα1 f 4) p
  rw [holeClosedPoissonCoordinateSource_reading]
  ring


theorem holeClosedPolarCoordinate_value {R s : ℝ} (hR : 0<R) (hs : 1≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    holeClosedPolarCoordinate hα hα1 f 0 s θ=holeExteriorPoissonValue R f.val.1 (R*s) θ := by
  have hret : halfLineRetraction 0 (Real.log s)=(⟨Real.log s,Real.log_nonneg hs⟩ : Ici (0 : ℝ)) :=
    Subtype.ext (halfLineRetraction_eq (Real.log_nonneg hs))
  unfold holeClosedPolarCoordinate holeExteriorPoissonValue
  rw [show R*s/R=s by field_simp,hret]
  have hv := filledPoissonCoordinates_values hα hα1 f (⟨Real.log s,Real.log_nonneg hs⟩,θ) 0
  change values ((filledPoissonCompatibleJet hα hα1 f).val 0) (⟨Real.log s,Real.log_nonneg hs⟩,θ)=
    halfCylinderPoisson f.val.1 (⟨Real.log s,Real.log_nonneg hs⟩,θ) at hv
  exact hv.trans (logarithmicPoissonValue_eq_halfCylinder f.val.1 _ θ).symm


theorem holeClosedPhysicalPoisson_second_angle {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (s : HoleClosedRadialInterval) (x : ℝ) :
    HasDerivAt (fun y : ℝ => holeClosedPolarCoordinate hα hα1 f 2 s.val (y : AddCircle (2*Real.pi)))
      (values (holeClosedPhysicalPoissonCoordinates hα hα1 f 5) (s,(x : AddCircle (2*Real.pi)))) x := by
  have hd := filledC2HolderJet_angular_derivative (filledPoissonCompatibleJet hα hα1 f) 2
    (halfLineRetraction 0 (Real.log s.val)) x
  apply hd.congr_deriv
  rw [holeClosedPhysicalPoissonCoordinates_values]
  change _=values (holeClosedPoissonCoordinateSource hα hα1 f 5) (s,(x : AddCircle (2*Real.pi)))
  rw [holeClosedPoissonCoordinateSource_reading]
  rfl

end Steklov.Realization.Analytic
