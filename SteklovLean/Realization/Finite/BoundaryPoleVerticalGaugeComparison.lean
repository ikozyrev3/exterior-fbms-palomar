module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import SteklovLean.Realization.Finite.ActualAnnulusFieldBoundary
public import SteklovLean.Realization.Finite.BridgeRegularTaylor

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual sphere-chart denominator and the Robin integrating factor
have the same value and first differential at the marked boundary centre.
Their difference is quadratic in both native coordinates. -/
theorem boundary_verticalDenom_sub_gauge_quadratic {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    (fun q : ℝ × ℝ => sphereChartDenom (articleActualAnnulusChart c θ 0 q.1 q.2) -
      Real.exp (-c*(q.1-Real.artanh c))) =O[𝓝 (Real.artanh c,θ)]
        (fun q : ℝ × ℝ => ‖q-(Real.artanh c,θ)‖^2) := by
  let p : ℝ × ℝ := (Real.artanh c,θ)
  let f : ℝ × ℝ → ℝ := fun q => sphereChartDenom (articleActualAnnulusChart c θ 0 q.1 q.2) -
      Real.exp (-c*(q.1-Real.artanh c))
  have hchart : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => articleActualAnnulusChart c θ 0 q.1 q.2) p :=
    (articleActualAnnulusChart_contDiffAt_center hc hc1 θ 0).of_le (by simp)
  have hdenom : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => sphereChartDenom
      (articleActualAnnulusChart c θ 0 q.1 q.2)) p := by
    simpa only [Function.comp_def] using
      ((sphereChartDenom_contDiff.of_le (by simp : (2:ℕ∞ω) ≤ ω)).contDiffAt.comp p hchart)
  have hgauge : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.exp (-c*(q.1-Real.artanh c))) p := by fun_prop
  have hf : ContDiffAt ℝ 2 f p := hdenom.sub hgauge
  have hf0 : f p = 0 := by simp [f,p,articleActualAnnulusChart_center hc hc1,sphereChartDenom]
  have htime : HasDerivAt (fun t : ℝ => f (t,θ)) 0 (Real.artanh c) := by
    have hD := articleActualAnnulusChart_denom_time_derivative hc hc1 θ
    have he : HasDerivAt (fun t : ℝ => Real.exp (-c*(t-Real.artanh c))) (-c) (Real.artanh c) := by
      have hh := (((hasDerivAt_id (Real.artanh c)).sub_const (Real.artanh c)).const_mul (-c)).exp
      simpa using hh
    convert hD.sub he using 1 <;> simp [f]
  have hangleD : HasDerivAt (fun φ : ℝ => sphereChartDenom
      (articleActualAnnulusChart c θ 0 (Real.artanh c) φ)) 0 θ := by
    have hbase : HasFDerivAt sphereChartDenom (sphereChartDenomDerivative 0)
        (articleActualAnnulusChart c θ 0 (Real.artanh c) θ) := by
      rw [articleActualAnnulusChart_center hc hc1]
      have hd : HasFDerivAt sphereChartDenom (sphereChartDenomDerivative 0) 0 := by
        have h := (((hasFDerivAt_const (x := (0 : ExteriorAmbient)) (c := (1 : ℝ))).sub
          sphereChartFirstCoordinateCLM.hasFDerivAt).add
          ((hasStrictFDerivAt_norm_sq (0 : ExteriorAmbient)).hasFDerivAt.const_mul (1/4 : ℝ)))
        apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_fderiv
        · ext v
          simp [sphereChartDenomDerivative,sphereChartFirstCoordinateCLM]
        · intro X
          simp [sphereChartDenom,sphereChartFirstCoordinateCLM]
          ring
      exact hd
    have hh := hbase.comp_hasDerivAt θ (articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 θ)
    have he : sphereChartDenomDerivative 0 (c • EuclideanSpace.single 1 1) = 0 := by
      simp [sphereChartDenomDerivative,sphereChartFirstCoordinateCLM]
    simpa only [Function.comp_def,he] using hh
  have hangle : HasDerivAt (fun φ : ℝ => f (Real.artanh c,φ)) 0 θ := by
    have hh := hangleD.sub (hasDerivAt_const θ (Real.exp (-c*(Real.artanh c-Real.artanh c))))
    convert hh using 1 <;> simp [f]
  have he1 : (fderiv ℝ f p) (1,0) = 0 := by
    have hp : HasDerivAt (fun t : ℝ => (t,θ)) (1,0) (Real.artanh c) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have hh := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (Real.artanh c) hp
    exact hh.unique htime
  have he2 : (fderiv ℝ f p) (0,1) = 0 := by
    have hp : HasDerivAt (fun φ : ℝ => (Real.artanh c,φ)) (0,1) θ :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hh := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ hp
    exact hh.unique hangle
  have hzero : fderiv ℝ f p = 0 := by
    apply ContinuousLinearMap.ext
    intro q
    have hq : q = q.1 • ((1,0):ℝ × ℝ) + q.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
    rw [hq,map_add,map_smul,map_smul,he1,he2]
    simp
  have hh := BridgeScale.chart_quadratic_taylor hf
  change f =O[𝓝 p] (fun q : ℝ × ℝ => ‖q-p‖^2)
  simpa only [hf0,hzero,zero_apply,sub_zero] using hh


end SteklovLean.Realization.Finite


