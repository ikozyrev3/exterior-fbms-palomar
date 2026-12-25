module

public import SteklovLean.Realization.Analytic.HolePoissonMixedHessianReading
public import SteklovLean.Realization.Analytic.RealPolarHessianConnection

@[expose] public section

/-! All three actual Euclidean Hessian frame components of Poisson equal
the SAME jointly Holder fields on the normalized exterior annulus. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_d0e20a40_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeUnitPoisson_polar_radial_hasDerivAt {s : ℝ} (hs : 1<s) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (x : ℝ) :
    HasDerivAt (fun r => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint r x))
      (holeClosedPolarCoordinate hα hα1 f 1 s (x : AddCircle (2*Real.pi))/s) s := by
  have hd := (holeClosedPolarCoordinate_radial hα hα1 f 0 hs.le
    (x : AddCircle (2*Real.pi))).hasDerivAt (Ici_mem_nhds hs)
  have he : (fun r => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint r x))=ᶠ[𝓝 s]
      (fun r => holeClosedPolarCoordinate hα hα1 f 0 r (x : AddCircle (2*Real.pi))) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact holeUnitPoisson_polar_value hr.le hα hα1 f x
  exact hd.congr_of_eventuallyEq he

theorem holeUnitPoisson_polar_second_radial_hasDerivAt {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (s : HoleClosedRadialInterval) (hs : 1<s.val) (x : ℝ) :
    HasDerivAt (fun r => deriv (fun t => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint t x)) r)
      (values (holeClosedPhysicalPoissonCoordinates hα hα1 f 3) (s,(x : AddCircle (2*Real.pi)))) s.val := by
  have hd := (holeClosedPhysicalPoisson_second_radial hα hα1 f (s,(x : AddCircle (2*Real.pi)))).hasDerivAt
    (Ici_mem_nhds hs)
  have he : (fun r => deriv (fun t => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint t x)) r)=ᶠ[𝓝 s.val]
      (fun r => holeClosedPolarCoordinate hα hα1 f 1 r (x : AddCircle (2*Real.pi))/r) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact (holeUnitPoisson_polar_radial_hasDerivAt hr hα hα1 f x).deriv
  exact hd.congr_of_eventuallyEq he

theorem holeUnitPoisson_polar_second_angle_hasDerivAt {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (s : HoleClosedRadialInterval) (x : ℝ) :
    HasDerivAt (fun y => deriv (fun z => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint s.val z)) y)
      (values (holeClosedPhysicalPoissonCoordinates hα hα1 f 5) (s,(x : AddCircle (2*Real.pi)))) x := by
  have he : (fun y => deriv (fun z => holeCartesianPoissonValue 1 f.val.1 (realPolarPoint s.val z)) y)=
      (fun y : ℝ => holeClosedPolarCoordinate hα hα1 f 2 s.val (y : AddCircle (2*Real.pi))) :=
    funext (fun y => (holeUnitPoisson_polar_angle_hasDerivAt s.property.1 hα hα1 f y).deriv)
  rw [he]
  exact holeClosedPhysicalPoisson_second_angle hα hα1 f s x

theorem holeClosedHessianFrameSource_radial_actual {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (s : HoleClosedRadialInterval) (hs : 1<s.val) (x : ℝ) :
    values (holeClosedHessianFrameSources hα hα1 f 0) (s,(x : AddCircle (2*Real.pi)))=
      fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue 1 f.val.1)) (realPolarPoint s.val x)
        (realPolarRadial x) (realPolarRadial x) := by
  have hu := contDiffAt_holeCartesianPoissonValue (by norm_num : (0 : ℝ)<1) hs f x
  rw [realPolar_hessian_radial_identity hu,(holeUnitPoisson_polar_second_radial_hasDerivAt hα hα1 f s hs x).deriv]
  rfl

theorem holeClosedHessianFrameSource_tangent_actual {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (s : HoleClosedRadialInterval) (hs : 1<s.val) (x : ℝ) :
    values (holeClosedHessianFrameSources hα hα1 f 2) (s,(x : AddCircle (2*Real.pi)))=
      fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue 1 f.val.1)) (realPolarPoint s.val x)
        (realPolarAngular 1 x) (realPolarAngular 1 x) := by
  have hu := contDiffAt_holeCartesianPoissonValue (by norm_num : (0 : ℝ)<1) hs f x
  rw [realPolar_hessian_tangent_identity (by linarith : s.val≠0) hu,
    (holeUnitPoisson_polar_second_angle_hasDerivAt hα hα1 f s x).deriv,
    (holeUnitPoisson_polar_radial_hasDerivAt hs hα hα1 f x).deriv,
    holeClosedHessianFrameSources_values]
  change s.val⁻¹*s.val⁻¹*values (holeClosedPhysicalPoissonCoordinates hα hα1 f 5) (s,(x : AddCircle (2*Real.pi)))+
      s.val⁻¹*values (holeClosedPhysicalPoissonCoordinates hα hα1 f 1) (s,(x : AddCircle (2*Real.pi)))=_
  have he : values (holeClosedPhysicalPoissonCoordinates hα hα1 f 1) (s,(x : AddCircle (2*Real.pi)))=
      holeClosedPolarCoordinate hα hα1 f 1 s.val (x : AddCircle (2*Real.pi))/s.val := by
    rw [holeClosedPhysicalPoissonCoordinates_values]
    change s.val⁻¹*values (holeClosedPoissonCoordinateSource hα hα1 f 1) (s,(x : AddCircle (2*Real.pi)))=_
    rw [holeClosedPoissonCoordinateSource_reading]
    ring
  rw [he]
  ring

def holeUnitPoissonHessianFrame {α : ℝ≥0} (f : CircleC2Jet α) (r x : ℝ) : Fin 3 → ℝ :=
  let H := fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue 1 f.val.1)) (realPolarPoint r x)
  ![H (realPolarRadial x) (realPolarRadial x),H (realPolarRadial x) (realPolarAngular 1 x),
    H (realPolarAngular 1 x) (realPolarAngular 1 x)]

theorem holeUnitPoissonHessianFrame_source_reading {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (s : HoleClosedRadialInterval) (hs : 1<s.val) (x : ℝ) (i : Fin 3) :
    values (holeClosedHessianFrameSources hα hα1 f i) (s,(x : AddCircle (2*Real.pi)))=
      holeUnitPoissonHessianFrame f s.val x i := by
  fin_cases i
  · exact holeClosedHessianFrameSource_radial_actual hα hα1 f s hs x
  · exact holeClosedHessianFrameSource_mixed_actual hα hα1 f s hs x
  · exact holeClosedHessianFrameSource_tangent_actual hα hα1 f s hs x


end Steklov.Realization.Analytic
