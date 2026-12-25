module

public import SteklovLean.Realization.Finite.InteriorTraceDifferentiability
public import SteklovLean.Realization.Finite.SelfForceCorrectionRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Exact relation between the ORIGINAL evaluation chart with fixed source
and the independently angled original two-point pullback. -/
theorem interiorCylinderPoleChart_eq_twoAngle {c t s theta thetap : ℝ}
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c < s)
    (hne : Complex.exp ((t : ℂ)+(theta : ℂ)*Complex.I) ≠
      Complex.exp ((s : ℂ)+(thetap : ℂ)*Complex.I)) :
    interiorCylinderPoleChart c (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) s hs) 0 (t,theta) =
      interiorCylinderTwoAnglePullback c 0 t s theta thetap := by
  have hn := twoAngleNativeEvaluation_ne (0 : AddCircle (2*Real.pi)) ht hs hne
  have hp : twoPointNativePole c (0+(thetap : AddCircle (2*Real.pi))) s hs =
      twoPointNativePole c (thetap : AddCircle (2*Real.pi)) s hs := by
    congr 1
    exact zero_add _
  have hq : twoPointNativeEvaluation c 0 t ht theta =
      (⟨t,ht⟩,(theta : AddCircle (2*Real.pi))) := by
    simp only [twoPointNativeEvaluation,zero_add]
  calc
    _ = interiorCylinderPoleFieldExtension c
        (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) s hs)
        (⟨t,ht⟩,(theta : AddCircle (2*Real.pi))) := by
      simp only [interiorCylinderPoleChart,dite_eq_left ht,zero_add]
    _ = interiorCylinderPoleFieldExtension c
        (twoPointNativePole c (0+(thetap : AddCircle (2*Real.pi))) s hs)
        (twoPointNativeEvaluation c 0 t ht theta) := by rw [hp,hq]
    _ = _ := by
      rw [interiorCylinderPoleFieldExtension,dite_eq_right hn]
      exact (interiorCylinderTwoAnglePullback_eq_native 0 ht hs hne).symm

/-- Native radial error derivative: ONLY the evaluation height varies;
the original source height and angle are held fixed. -/
theorem interiorCylinderPoleChart_radial_error_deriv_eq {c T x xp theta thetap : ℝ}
    (ht : Real.artanh c < T+x) (hs : Real.artanh c < T+xp)
    (hne : Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I) ≠
      Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) :
    deriv (fun u : ℝ => interiorCylinderPoleChart c
      (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) (T+xp) hs) 0 (T+u,theta)-
        interiorFlatLogTarget u xp theta thetap) x =
      fourCoordinateMixedDerivative 1 0 0 0 (fun u v alpha beta =>
        interiorCylinderTwoAnglePullback c 0 (T+u) (T+v) alpha beta-
          interiorFlatLogTarget u v alpha beta) x xp theta thetap := by
  have hn := (twoAngleComplexPoints_ne_iff_relative (T+x) (T+xp) theta thetap).mpr
    (relativeComplexPoints_translate_ne T x xp (theta-thetap)
      ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne))
  have hC : Continuous (fun u : ℝ => Complex.exp (((T+u : ℝ) : ℂ)+(theta : ℂ)*Complex.I)) := by fun_prop
  have he : (fun u : ℝ => interiorCylinderPoleChart c
      (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) (T+xp) hs) 0 (T+u,theta)-
        interiorFlatLogTarget u xp theta thetap) =ᶠ[𝓝 x]
      (fun u : ℝ => interiorCylinderTwoAnglePullback c 0 (T+u) (T+xp) theta thetap-
        interiorFlatLogTarget u xp theta thetap) := by
    filter_upwards [(isOpen_lt continuous_const (show Continuous (fun u : ℝ => T+u) by fun_prop)).mem_nhds ht,
      (isOpen_ne_fun hC continuous_const).mem_nhds hn] with u hu hnu
    rw [interiorCylinderPoleChart_eq_twoAngle hu.le hs hnu]
  simpa only [fourCoordinateMixedDerivative,iteratedDeriv_zero,iteratedDeriv_one] using he.deriv_eq

/-- Native angular error derivative: ONLY the evaluation angle varies;
the actual original source remains fixed, including at equal heights. -/
theorem interiorCylinderPoleChart_angular_error_deriv_eq {c T x xp theta thetap : ℝ}
    (ht : Real.artanh c ≤ T+x) (hs : Real.artanh c < T+xp)
    (hne : Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I) ≠
      Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) :
    deriv (fun alpha : ℝ => interiorCylinderPoleChart c
      (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) (T+xp) hs) 0 (T+x,alpha)-
        interiorFlatLogTarget x xp alpha thetap) theta =
      fourCoordinateMixedDerivative 0 0 0 1 (fun u v alpha beta =>
        interiorCylinderTwoAnglePullback c 0 (T+u) (T+v) alpha beta-
          interiorFlatLogTarget u v alpha beta) x xp theta thetap := by
  have hn := (twoAngleComplexPoints_ne_iff_relative (T+x) (T+xp) theta thetap).mpr
    (relativeComplexPoints_translate_ne T x xp (theta-thetap)
      ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne))
  have hC : Continuous (fun alpha : ℝ => Complex.exp (((T+x : ℝ) : ℂ)+(alpha : ℂ)*Complex.I)) := by fun_prop
  have he : (fun alpha : ℝ => interiorCylinderPoleChart c
      (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) (T+xp) hs) 0 (T+x,alpha)-
        interiorFlatLogTarget x xp alpha thetap) =ᶠ[𝓝 theta]
      (fun alpha : ℝ => interiorCylinderTwoAnglePullback c 0 (T+x) (T+xp) alpha thetap-
        interiorFlatLogTarget x xp alpha thetap) := by
    filter_upwards [(isOpen_ne_fun hC continuous_const).mem_nhds hn] with alpha ha
    rw [interiorCylinderPoleChart_eq_twoAngle ht hs ha]
  simpa only [fourCoordinateMixedDerivative,iteratedDeriv_zero,iteratedDeriv_one] using he.deriv_eq

/-- BOTH derivatives of the ORIGINAL fixed-source field error satisfy the
precise source rate on every compact original four-coordinate off-diagonal. -/
theorem criticalInteriorNativeForceError_source_rate
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ∀ ht : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+z.1.1,
      ∀ hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+z.1.2,
      let p := twoPointNativePole (realizationCriticalParameter d) (z.2.2 : AddCircle (2*Real.pi))
        (realizationCriticalHeight d+z.1.2) hs
      |deriv (fun u : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d) p 0
        (realizationCriticalHeight d+u,z.2.1)-interiorFlatLogTarget u z.1.2 z.2.1 z.2.2) z.1.1| ≤ C*d*Real.log (1/d) ∧
      |deriv (fun alpha : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d) p 0
        (realizationCriticalHeight d+z.1.1,alpha)-interiorFlatLogTarget z.1.1 z.1.2 alpha z.2.2) z.2.1| ≤ C*d*Real.log (1/d) := by
  obtain ⟨R,hR,hr⟩ := interiorCylinderTwoAnglePullback_mixed_critical_compact_bound 1 0 0 0 hK hsep
  obtain ⟨S,hS,hs⟩ := interiorCylinderTwoAnglePullback_mixed_critical_compact_bound 0 0 0 1 hK hsep
  obtain ⟨A,hA,ha⟩ := realizationCriticalHeight_weighted_source_rate
  refine ⟨(R+S)*A,by positivity,?_⟩
  filter_upwards [hr,hs,ha,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hrad hang hscale hdpos hd1
  intro z hz ht hsource
  dsimp only
  rw [interiorCylinderPoleChart_radial_error_deriv_eq ht hsource (hsep z hz),
    interiorCylinderPoleChart_angular_error_deriv_eq ht.le hsource (hsep z hz)]
  have hd : 0 < d := hdpos
  have hL : 0 ≤ Real.log (1/d) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hrad' := hrad z hz 0
  have hang' := hang z hz 0
  have hRscale := mul_le_mul_of_nonneg_left hscale hR.le
  have hSscale := mul_le_mul_of_nonneg_left hscale hS.le
  have hnonnegR : 0 ≤ R*A*d*Real.log (1/d) := by positivity
  have hnonnegS : 0 ≤ S*A*d*Real.log (1/d) := by positivity
  constructor <;> nlinarith

end SteklovLean.Realization.Finite


