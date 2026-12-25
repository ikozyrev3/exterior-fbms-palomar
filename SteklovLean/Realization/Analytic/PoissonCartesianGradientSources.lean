module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledC2JetProduct
public import SteklovLean.Realization.Analytic.FilledWeightedJetLocality
public import SteklovLean.Realization.Analytic.HolePoissonCartesianHessianSources

@[expose] public section

/-! Controlled Cartesian gradient Sources, identified with genuine
Poisson derivatives in the open normalized annulus. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_1a8c9aa7_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeClosedCartesianGradientSources {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) : Fin 2 → Source HoleClosedPolarAnnulus α :=
  let Q := holeClosedPoissonCoordinateSource hα hα1 f
  let c := holeClosedAngularSource hα1.le false
  let s := holeClosedAngularSource hα1.le true
  let w := holeClosedInverseRadiusSource hα1.le
  ![sourceProduct w (sourceProduct c (Q 1)-sourceProduct s (Q 2)),
    sourceProduct w (sourceProduct s (Q 1)+sourceProduct c (Q 2))]

theorem norm_holeClosedCartesianGradientSources_le {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 2) :
    ‖holeClosedCartesianGradientSources hα hα1 f i‖≤32*poissonC2HolderConstant α*‖f‖ := by
  let Q := holeClosedPoissonCoordinateSource hα hα1 f
  have hc := norm_holeClosedAngularSource_le hα1.le false
  have hs := norm_holeClosedAngularSource_le hα1.le true
  have hw := norm_holeClosedInverseRadiusSource_le hα1.le
  have hQ (j : Fin 6) := norm_holeClosedPoissonCoordinateSource_le hα hα1 f j
  have hp (b : Bool) (j : Fin 6) : ‖sourceProduct (holeClosedAngularSource hα1.le b) (Q j)‖≤
      4*(poissonC2HolderConstant α*‖f‖) := by
    apply (norm_sourceProduct_le _ _).trans
    have hb := norm_holeClosedAngularSource_le hα1.le b
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) (hQ j)
      (norm_nonneg _) (by norm_num : (0:ℝ)≤2*2)).trans_eq (by ring)
  fin_cases i
  all_goals
    simp only [holeClosedCartesianGradientSources,Matrix.cons_val_zero,Matrix.cons_val_one]
    apply (norm_sourceProduct_le _ _).trans
  · have hn := (norm_sub_le _ _).trans (add_le_add (hp false 1) (hp true 2))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hn
      (norm_nonneg _) (by norm_num : (0:ℝ)≤2*2)).trans_eq (by ring)
  · have hn := (norm_add_le _ _).trans (add_le_add (hp true 1) (hp false 2))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hn
      (norm_nonneg _) (by norm_num : (0:ℝ)≤2*2)).trans_eq (by ring)

theorem holeClosedCartesianGradientSources_actual {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (hr : 1<r.val) (x : ℝ) (i : Fin 2) :
    values (holeClosedCartesianGradientSources hα hα1 f i) (r,(x : AddCircle (2*Real.pi)))=
      fderiv ℝ (holeCartesianPoissonValue 1 f.val.1) (realPolarPoint r.val x)
        (( ![(1,0),(0,1)] : Fin 2 → ℝ×ℝ) i) := by
  let T := fderiv ℝ (holeCartesianPoissonValue 1 f.val.1) (realPolarPoint r.val x)
  have hu := (contDiffAt_holeCartesianPoissonValue (by norm_num : (0:ℝ)<1) hr f x).differentiableAt (by norm_num)
  have hrad : T (realPolarRadial x)=holeClosedPolarCoordinate hα hα1 f 1 r.val (x : AddCircle (2*Real.pi))/r.val :=
    (realPolar_radial_hasDerivAt hu).unique (holeUnitPoisson_polar_radial_hasDerivAt hr hα hα1 f x)
  have hang : r.val*T (realPolarAngular 1 x)=holeClosedPolarCoordinate hα hα1 f 2 r.val (x : AddCircle (2*Real.pi)) := by
    have he := (realPolar_angular_hasDerivAt hu).unique (holeUnitPoisson_polar_angle_hasDerivAt hr.le hα hα1 f x)
    have hv : realPolarAngular r.val x=r.val • realPolarAngular 1 x := by
      ext <;> simp only [realPolarAngular,Prod.smul_mk,smul_eq_mul,one_mul,neg_mul] <;> ring
    rw [hv,map_smul,smul_eq_mul] at he
    exact he
  have htan : T (realPolarAngular 1 x)=holeClosedPolarCoordinate hα hα1 f 2 r.val (x : AddCircle (2*Real.pi))/r.val := by
    apply (eq_div_iff (by linarith : r.val≠0)).mpr
    nlinarith only [hang]
  have hc : values (holeClosedAngularSource hα1.le false) (r,(x : AddCircle (2*Real.pi)))=Real.cos x := by
    exact circleFirstCosine_real x
  have hs : values (holeClosedAngularSource hα1.le true) (r,(x : AddCircle (2*Real.pi)))=Real.sin x := by
    exact circleFirstSine_real x
  have hq (j : Fin 6) := holeClosedPoissonCoordinateSource_reading hα hα1 f j (r,(x : AddCircle (2*Real.pi)))
  fin_cases i
  all_goals simp only [holeClosedCartesianGradientSources,Matrix.cons_val_zero,Matrix.cons_val_one,
    sourceProduct_values,filledSource_sub_value,filledSource_add_value]
  · change r.val⁻¹*(values (holeClosedAngularSource hα1.le false) _*values (holeClosedPoissonCoordinateSource hα hα1 f 1) _-
      values (holeClosedAngularSource hα1.le true) _*values (holeClosedPoissonCoordinateSource hα hα1 f 2) _)=T (1,0)
    rw [realPolar_first_axis x,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hrad,htan,hc,hs,hq 1,hq 2]
    ring
  · change r.val⁻¹*(values (holeClosedAngularSource hα1.le true) _*values (holeClosedPoissonCoordinateSource hα hα1 f 1) _+
      values (holeClosedAngularSource hα1.le false) _*values (holeClosedPoissonCoordinateSource hα hα1 f 2) _)=T (0,1)
    rw [realPolar_second_axis x,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hrad,htan,hc,hs,hq 1,hq 2]
    ring

end Steklov.Realization.Analytic
