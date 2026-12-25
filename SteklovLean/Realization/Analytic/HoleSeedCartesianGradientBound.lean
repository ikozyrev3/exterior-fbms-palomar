module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.HolePoissonCartesianC2
public import SteklovLean.Realization.Analytic.RealPolarGradientBound

@[expose] public section

/-! Full actual Cartesian differential of the nonzero cutoff Poisson
seed, with explicit source-radius decay, not just a radial derivative. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter
local instance localInstance_0cffc27a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeSeedGradientBound (α : ℝ≥0) (R r N : ℝ) : ℝ :=
  2*(filledRadialCutoffBound 1*((12*R/r)*(firstHolderProjectionConstant α*N))+
    filledRadialCutoffBound 0*((12*R/r^2)*((poissonNormalHolderConstant α+firstHolderProjectionConstant α)*N)))

theorem holeSeedGradientBound_radius_le {α : ℝ≥0} {R b r N : ℝ}
    (hα : 0<(α : ℝ)) (hR : 0≤R) (hb : 0<b) (hbr : b≤r) (hN : 0≤N) :
    holeSeedGradientBound α R r N≤holeSeedGradientBound α R b N := by
  have hc0 := filledRadialCutoffBound_nonneg 0
  have hc1 := filledRadialCutoffBound_nonneg 1
  have hP : 0≤firstHolderProjectionConstant α := by unfold firstHolderProjectionConstant; positivity
  have hQ : 0≤poissonNormalHolderConstant α :=
    mul_nonneg (conjugateHolderNormConstant_nonneg hα) hP
  have hdiv1 := div_le_div_of_nonneg_left (by positivity : 0≤12*R) hb hbr
  have hsq : b^2≤r^2 := by gcongr
  have hdiv2 := div_le_div_of_nonneg_left (by positivity : 0≤12*R) (sq_pos_of_pos hb) hsq
  unfold holeSeedGradientBound
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv1 (mul_nonneg hP hN)) hc1)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv2
      (mul_nonneg (add_nonneg hQ hP) hN)) hc0)) (by norm_num)

theorem holeSeedGradientBound_data_norm_le {α : ℝ≥0} {R r n m : ℝ}
    (hα : 0<(α : ℝ)) (hR : 0≤R) (hr : 0≤r) (hnm : n≤m) :
    holeSeedGradientBound α R r n≤holeSeedGradientBound α R r m := by
  have hc0 := filledRadialCutoffBound_nonneg 0
  have hc1 := filledRadialCutoffBound_nonneg 1
  have hP : 0≤firstHolderProjectionConstant α := by unfold firstHolderProjectionConstant; positivity
  have hQ : 0≤poissonNormalHolderConstant α :=
    mul_nonneg (conjugateHolderNormConstant_nonneg hα) hP
  unfold holeSeedGradientBound
  gcongr

theorem holeCartesianFixedCutoff_radial_hasDerivAt {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (θ : ℝ) :
    HasDerivAt (fun s => holeCartesianFixedCutoffValue R f.val.1 (realPolarPoint s θ))
      (filledRadialCutoffDerivative 1 r*holeExteriorPoissonValue R f.val.1 r (θ : AddCircle (2*Real.pi))+
        filledRadialCutoffDerivative 0 r*values (holeExteriorPoissonRadialSource hR hr.le hα hα1 f)
          (θ : AddCircle (2*Real.pi))) r := by
  have hd := (filledRadialCutoffDerivative_hasDerivAt 0 r).mul
    (holeExteriorPoissonValue_hasDerivAt hR hr hα hα1 f (θ : AddCircle (2*Real.pi)))
  have he : (fun s => holeCartesianFixedCutoffValue R f.val.1 (realPolarPoint s θ))=ᶠ[𝓝 r]
      (fun s => filledRadialCutoffDerivative 0 s*holeExteriorPoissonValue R f.val.1 s (θ : AddCircle (2*Real.pi))) := by
    filter_upwards [Ioi_mem_nhds (hR.trans hr)] with s hs
    exact holeCartesianFixedCutoffValue_polar R f.val.1 hs θ
  exact hd.congr_of_eventuallyEq he

theorem holeCartesianFixedCutoff_angular_hasDerivAt {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) (θ : ℝ) :
    HasDerivAt (fun φ => holeCartesianFixedCutoffValue R f.val.1 (realPolarPoint r φ))
      (filledRadialCutoffDerivative 0 r*values (holeExteriorPoissonAngularSource hR hr hα1 f)
        (θ : AddCircle (2*Real.pi))) θ := by
  have he : (fun φ => holeCartesianFixedCutoffValue R f.val.1 (realPolarPoint r φ))=
      (fun φ : ℝ => filledRadialCutoffDerivative 0 r*holeExteriorPoissonValue R f.val.1 r (φ : AddCircle (2*Real.pi))) :=
    funext (fun φ => holeCartesianFixedCutoffValue_polar R f.val.1 (hR.trans_le hr) φ)
  rw [he]
  exact (holeExteriorPoissonValue_angle_hasDerivAt hR hr hα1 f θ).const_mul _

theorem norm_fderiv_holeCartesianFixedCutoffValue_le {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (θ : ℝ) :
    ‖fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1) (realPolarPoint r θ)‖≤
      holeSeedGradientBound α R r ‖f‖ := by
  have hr0 := hR.trans hr
  let D := fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1) (realPolarPoint r θ)
  let V := holeExteriorPoissonValue R f.val.1 r (θ : AddCircle (2*Real.pi))
  let W := values (holeExteriorPoissonRadialSource hR hr.le hα hα1 f) (θ : AddCircle (2*Real.pi))
  let A := values (holeExteriorPoissonAngularSource hR hr.le hα1.le f) (θ : AddCircle (2*Real.pi))
  let P := firstHolderProjectionConstant α*‖f‖
  have hc0 := filledRadialCutoffBound_nonneg 0
  have hc1 := filledRadialCutoffBound_nonneg 1
  have hP : 0≤P := by dsimp only [P]; unfold firstHolderProjectionConstant; positivity
  have hV : |V|≤(12*R/r)*P := by
    rw [show V=values (holePoissonValueSource hR hr.le hα1.le f) (θ : AddCircle (2*Real.pi)) from
      (holePoissonValueSource_values hR hr.le hα1.le f _).symm]
    exact (abs_values_le_norm _ _).trans ((norm_holeExteriorPoissonSource_le hR hr.le (circleC2ValueHolderSource hα1.le f) hf).trans
      (mul_le_mul_of_nonneg_left (norm_circleC2ValueHolderSource_le hα1.le f) (by positivity)))
  have hW : |W|≤(12*R/r^2)*(poissonNormalHolderConstant α*‖f‖) :=
    (abs_values_le_norm _ _).trans (norm_holeExteriorPoissonRadialSource_le_data hR hr.le hα hα1 f)
  have hA : |A|≤(12*R/r)*P :=
    (abs_values_le_norm _ _).trans ((norm_holeExteriorPoissonAngularSource_le hR hr.le hα1.le f).trans
      (mul_le_mul_of_nonneg_left (norm_circleC2FirstHolderSource_le hα1.le f) (by positivity)))
  have hdiff := (contDiffAt_holeCartesianFixedCutoffValue hR hr f θ).differentiableAt (by norm_num)
  have hrad : D (realPolarRadial θ)=filledRadialCutoffDerivative 1 r*V+filledRadialCutoffDerivative 0 r*W :=
    (realPolar_radial_hasDerivAt hdiff).unique (holeCartesianFixedCutoff_radial_hasDerivAt hR hr hα hα1 f θ)
  have hang : D (realPolarAngular r θ)=filledRadialCutoffDerivative 0 r*A :=
    (realPolar_angular_hasDerivAt hdiff).unique (holeCartesianFixedCutoff_angular_hasDerivAt hR hr.le hα1.le f θ)
  have hradbound : ‖D (realPolarRadial θ)‖≤
      filledRadialCutoffBound 1*((12*R/r)*P)+
        filledRadialCutoffBound 0*((12*R/r^2)*(poissonNormalHolderConstant α*‖f‖)) := by
    rw [hrad,Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_mul _ _).le.trans (mul_le_mul (abs_filledRadialCutoffDerivative_le 1 r) hV (abs_nonneg _) hc1))
      ((abs_mul _ _).le.trans (mul_le_mul (abs_filledRadialCutoffDerivative_le 0 r) hW (abs_nonneg _) hc0)))
  have he : realPolarAngular 1 θ=(1/r) • realPolarAngular r θ := by
    ext <;> simp only [realPolarAngular,Prod.smul_mk,smul_eq_mul,one_mul,neg_mul]
    all_goals field_simp
  have hangbound : ‖D (realPolarAngular 1 θ)‖≤filledRadialCutoffBound 0*((12*R/r^2)*P) := by
    rw [he,map_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_one,abs_of_pos hr0,hang,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (abs_filledRadialCutoffDerivative_le 0 r) hA (abs_nonneg _) hc0)
      (by positivity : 0≤(1 : ℝ)/r)).trans_eq (by ring)
  exact (realPlaneLinear_opNorm_le_polar D θ hradbound hangbound).trans_eq (by
    unfold holeSeedGradientBound
    dsimp only [P]
    ring)

theorem norm_fderiv_holeCartesianFixedCutoffValue_complex_le {R : ℝ} (hR : 0<R)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (z : ℂ) (hz : R<‖z‖) :
    ‖fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1) (Complex.equivRealProdCLM z)‖≤
      holeSeedGradientBound α R ‖z‖ ‖f‖ := by
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z := by
    apply Prod.ext
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  rw [← he]
  exact norm_fderiv_holeCartesianFixedCutoffValue_le hR hz hα hα1 f hf z.arg

end Steklov.Realization.Analytic
