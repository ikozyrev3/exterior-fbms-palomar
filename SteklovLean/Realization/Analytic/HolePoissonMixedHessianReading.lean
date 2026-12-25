module

public import SteklovLean.Realization.Analytic.HoleClosedAnnulusDerivativeReading
public import SteklovLean.Realization.Analytic.HoleClosedHessianFrameSources
public import SteklovLean.Realization.Analytic.HolePoissonCartesianC2
public import SteklovLean.Realization.Analytic.RealPolarMixedHessian

@[expose] public section

/-! The constructed joint mixed frame Source is the actual normalized
Cartesian Poisson Hessian component in the open annulus; its closed
Holder extension remains the same Source. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_56fee940_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeUnitPoisson_polar_value {s : ℝ} (hs : 1≤s) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (x : ℝ) :
    holeCartesianPoissonValue 1 f.val.1 (realPolarPoint s x)=
      holeClosedPolarCoordinate hα hα1 f 0 s (x : AddCircle (2*Real.pi)) := by
  rw [holeCartesianPoissonValue_polar 1 f.val.1 (by linarith : 0<s) x]
  have he := holeClosedPolarCoordinate_value (by norm_num : (0 : ℝ)<1) hs hα hα1 f
    (x : AddCircle (2*Real.pi))
  simpa only [one_mul] using he.symm

theorem holeUnitPoisson_polar_angle_hasDerivAt {s : ℝ} (hs : 1≤s) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (x : ℝ) :
    HasDerivAt (fun y => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint s y))
      (holeClosedPolarCoordinate hα hα1 f 2 s (x : AddCircle (2*Real.pi))) x := by
  have he : (fun y => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint s y))=
      (fun y : ℝ => holeClosedPolarCoordinate hα hα1 f 0 s (y : AddCircle (2*Real.pi))) :=
    funext (holeUnitPoisson_polar_value hs hα hα1 f)
  rw [he]
  exact filledC2HolderJet_angular_derivative (filledPoissonCompatibleJet hα hα1 f) 0
    (halfLineRetraction 0 (Real.log s)) x

theorem holeUnitPoisson_polar_mixed_hasDerivAt {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (s : HoleClosedRadialInterval) (hs : 1<s.val) (x : ℝ) :
    HasDerivAt (fun r => deriv (fun y => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint r y)) x)
      (values (holeClosedPhysicalPoissonCoordinates hα hα1 f 4) (s,(x : AddCircle (2*Real.pi)))) s.val := by
  have hd := (holeClosedPhysicalPoisson_mixed_radial hα hα1 f (s,(x : AddCircle (2*Real.pi)))).hasDerivAt
    (Ici_mem_nhds hs)
  have he : (fun r => deriv (fun y => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint r y)) x)=ᶠ[𝓝 s.val]
      (fun r => holeClosedPolarCoordinate hα hα1 f 2 r (x : AddCircle (2*Real.pi))) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact (holeUnitPoisson_polar_angle_hasDerivAt hr.le hα hα1 f x).deriv
  exact hd.congr_of_eventuallyEq he

theorem holeClosedHessianFrameSource_mixed_actual {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (s : HoleClosedRadialInterval) (hs : 1<s.val) (x : ℝ) :
    values (holeClosedHessianFrameSources hα hα1 f 1) (s,(x : AddCircle (2*Real.pi)))=
      fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue 1 f.val.1)) (realPolarPoint s.val x)
        (realPolarRadial x) (realPolarAngular 1 x) := by
  have hu := contDiffAt_holeCartesianPoissonValue (by norm_num : (0 : ℝ)<1) hs f x
  rw [realPolar_hessian_mixed_identity (by linarith : s.val≠0) hu,
    (holeUnitPoisson_polar_mixed_hasDerivAt hα hα1 f s hs x).deriv,
    (holeUnitPoisson_polar_angle_hasDerivAt hs.le hα hα1 f x).deriv,
    holeClosedHessianFrameSources_values]
  change s.val⁻¹*values (holeClosedPhysicalPoissonCoordinates hα hα1 f 4) (s,(x : AddCircle (2*Real.pi)))-
      s.val⁻¹*s.val⁻¹*values (holeClosedPhysicalPoissonCoordinates hα hα1 f 2) (s,(x : AddCircle (2*Real.pi)))=_
  have he : values (holeClosedPhysicalPoissonCoordinates hα hα1 f 2) (s,(x : AddCircle (2*Real.pi)))=
      holeClosedPolarCoordinate hα hα1 f 2 s.val (x : AddCircle (2*Real.pi)) := by
    change values (holeClosedPoissonCoordinateSource hα hα1 f 2) (s,(x : AddCircle (2*Real.pi)))=_
    exact holeClosedPoissonCoordinateSource_reading hα hα1 f 2 _
  rw [he]
  ring


end Steklov.Realization.Analytic
