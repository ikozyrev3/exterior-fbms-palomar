module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.HolePoissonHessianFrameReading
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorNorms
public import SteklovLean.Realization.Analytic.RealPolarHessianRotation

@[expose] public section

/-! Actual first Cartesian derivative bounds from true polar derivatives.
The closed jet coordinates provide quantitative data, not assigned gradients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_a99a79b6_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_linear_le_four_polar (T : (ℝ×ℝ) →L[ℝ] ℝ) (x : ℝ) {M : ℝ} (hM : 0≤M)
    (hr : |T (realPolarRadial x)|≤M) (ht : |T (realPolarAngular 1 x)|≤M) : ‖T‖≤4*M := by
  have he : T=realCoordinateDifferential (T (1,0)) (T (0,1)) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v=v.1 • ((1,0) : ℝ×ℝ)+v.2 • ((0,1) : ℝ×ℝ) := by ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,smul_eq_mul]
    change v.1*T (1,0)+v.2*T (0,1)=T (1,0)*v.1+T (0,1)*v.2
    ring
  have hb (a b : ℝ) (ha : |a|≤1) (hb : |b|≤1) :
      |T (a • realPolarRadial x+b • realPolarAngular 1 x)|≤2*M := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    calc
      _ ≤ |a*T (realPolarRadial x)|+|b*T (realPolarAngular 1 x)| := abs_add_le _ _
      _ ≤ 1*M+1*M := by simp only [abs_mul]; gcongr
      _ = _ := by ring
  have h0 : |T (1,0)|≤2*M := by
    rw [realPolar_first_axis x]
    exact hb _ _ (Real.abs_cos_le_one x) (by simpa only [abs_neg] using Real.abs_sin_le_one x)
  have h1 : |T (0,1)|≤2*M := by
    rw [realPolar_second_axis x]
    exact hb _ _ (Real.abs_sin_le_one x) (Real.abs_cos_le_one x)
  have hn : ‖T‖≤|T (1,0)|+|T (0,1)| :=
    (congrArg norm he).trans_le (norm_realCoordinateDifferential_le _ _)
  linarith

theorem holeClosedPolarCoordinate_bound {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (i : Fin 6) (r : ℝ) (x : AddCircle (2*Real.pi)) :
    |holeClosedPolarCoordinate hα hα1 f i r x|≤poissonC2HolderConstant α*‖f‖ :=
  (abs_values_le_norm _ _).trans ((norm_filledC2HolderJet_coordinate_le _ i).trans
    (norm_filledPoissonCompatibleJet_le hα hα1 f))

theorem holeUnitPoisson_gradient_bound {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) {r : ℝ} (hr : 1<r) (x : ℝ) :
    ‖fderiv ℝ (holeCartesianPoissonValue 1 f.val.1) (realPolarPoint r x)‖≤
      4*(poissonC2HolderConstant α*‖f‖/r) := by
  let T := fderiv ℝ (holeCartesianPoissonValue 1 f.val.1) (realPolarPoint r x)
  have hu := (contDiffAt_holeCartesianPoissonValue (by norm_num : (0:ℝ)<1) hr f x).differentiableAt (by norm_num)
  have hr0 : 0<r := by linarith
  have hrad : T (realPolarRadial x)=holeClosedPolarCoordinate hα hα1 f 1 r (x : AddCircle (2*Real.pi))/r :=
    (realPolar_radial_hasDerivAt hu).unique (holeUnitPoisson_polar_radial_hasDerivAt hr hα hα1 f x)
  have hang : r*T (realPolarAngular 1 x)=holeClosedPolarCoordinate hα hα1 f 2 r (x : AddCircle (2*Real.pi)) := by
    have he := (realPolar_angular_hasDerivAt hu).unique (holeUnitPoisson_polar_angle_hasDerivAt hr.le hα hα1 f x)
    have hv : realPolarAngular r x=r • realPolarAngular 1 x := by
      ext <;> simp only [realPolarAngular,Prod.smul_mk,smul_eq_mul,one_mul,neg_mul] <;> ring
    rw [hv,map_smul,smul_eq_mul] at he
    exact he
  have htan : T (realPolarAngular 1 x)=holeClosedPolarCoordinate hα hα1 f 2 r (x : AddCircle (2*Real.pi))/r := by
    apply (eq_div_iff hr0.ne').mpr
    nlinarith only [hang]
  have hM : 0≤poissonC2HolderConstant α*‖f‖/r :=
    div_nonneg ((abs_nonneg _).trans (holeClosedPolarCoordinate_bound hα hα1 f 0 r 0)) hr0.le
  apply norm_linear_le_four_polar T x hM
  · rw [hrad,abs_div,abs_of_pos hr0]
    exact div_le_div_of_nonneg_right (holeClosedPolarCoordinate_bound hα hα1 f 1 r _) hr0.le
  · rw [htan,abs_div,abs_of_pos hr0]
    exact div_le_div_of_nonneg_right (holeClosedPolarCoordinate_bound hα hα1 f 2 r _) hr0.le

end Steklov.Realization.Analytic
