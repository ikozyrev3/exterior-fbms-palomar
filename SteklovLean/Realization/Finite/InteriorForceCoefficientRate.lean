module

public import SteklovLean.Realization.Finite.FlatLogForceDerivatives
public import SteklovLean.Realization.Finite.InteriorForceNativeError

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Genuine C1 of the ORIGINAL fixed-source evaluation chart at the actual
moving off-diagonal point, including equal heights at distinct angles. -/
theorem interiorCylinderPoleChart_moving_contDiffAt {c T x xp theta thetap : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ht : Real.artanh c < T+x) (hs : Real.artanh c < T+xp)
    (hne : Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I) ≠
      Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) :
    ContDiffAt ℝ 1 (interiorCylinderPoleChart c
      (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) (T+xp) hs) 0) (T+x,theta) := by
  apply interiorCylinderPoleChart_contDiffAt hc hc1 hd _ _ _ ht
  have hr := (cylinderComplexPoint_ne_iff_native_separation x xp (theta-thetap)).mp
    ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne)
  rcases hr with hx | ha
  · left
    change T+x ≠ T+xp
    exact fun he => hx (by linarith)
  · right
    change (0 : AddCircle (2*Real.pi))+(theta : AddCircle (2*Real.pi)) ≠ (thetap : AddCircle (2*Real.pi))
    intro he
    apply ha
    rw [Real.Angle.coe_sub]
    apply sub_eq_zero.mpr
    have he' : (theta : AddCircle (2*Real.pi)) = (thetap : AddCircle (2*Real.pi)) := by
      simpa only [zero_add] using he
    convert! he' using 1

/-- Derivative-of-error is the difference of GENUINE original field and
computed target derivatives; the source is fixed in every derivative. -/
theorem interiorCylinderPoleChart_force_error_split {c T x xp theta thetap : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ht : Real.artanh c < T+x) (hs : Real.artanh c < T+xp)
    (hne : Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I) ≠
      Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) :
    let p := twoPointNativePole c (thetap : AddCircle (2*Real.pi)) (T+xp) hs
    let q := Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)/
      (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)-Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I))
    (deriv (fun u : ℝ => interiorCylinderPoleChart c p 0 (T+u,theta)-interiorFlatLogTarget u xp theta thetap) x =
      deriv (fun u : ℝ => interiorCylinderPoleChart c p 0 (T+u,theta)) x-q.re) ∧
    (deriv (fun alpha : ℝ => interiorCylinderPoleChart c p 0 (T+x,alpha)-interiorFlatLogTarget x xp alpha thetap) theta =
      deriv (fun alpha : ℝ => interiorCylinderPoleChart c p 0 (T+x,alpha)) theta+q.im) := by
  dsimp only
  have hC := (interiorCylinderPoleChart_moving_contDiffAt (T := T) (x := x) (xp := xp)
    (theta := theta) (thetap := thetap) hc hc1 hd ht hs hne).differentiableAt (by simp)
  have hrad : DifferentiableAt ℝ (fun u : ℝ => interiorCylinderPoleChart c
      (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) (T+xp) hs) 0 (T+u,theta)) x := by
    convert! hC.comp x (show DifferentiableAt ℝ (fun u : ℝ => (T+u,theta)) x by fun_prop) using 1
  have hang : DifferentiableAt ℝ (fun alpha : ℝ => interiorCylinderPoleChart c
      (twoPointNativePole c (thetap : AddCircle (2*Real.pi)) (T+xp) hs) 0 (T+x,alpha)) theta := by
    convert! hC.comp theta (show DifferentiableAt ℝ (fun alpha : ℝ => (T+x,alpha)) theta by fun_prop) using 1
  have htr := interiorFlatLogTarget_hasDerivAt_radial x xp theta thetap hne
  have hta := interiorFlatLogTarget_hasDerivAt_angular x xp theta thetap hne
  constructor
  · rw [deriv_fun_sub hrad htr.differentiableAt,htr.deriv]
  · rw [deriv_fun_sub hang hta.differentiableAt,hta.deriv,sub_neg_eq_add]

/-- The actual original interior force coefficients converge at the precise
source rate to Re(z/(z-zp)) and -Im(z/(z-zp)), on every compact off-diagonal. -/
theorem criticalInteriorForceCoefficient_source_rate
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ∀ ht : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+z.1.1,
      ∀ hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+z.1.2,
      let p := twoPointNativePole (realizationCriticalParameter d) (z.2.2 : AddCircle (2*Real.pi))
        (realizationCriticalHeight d+z.1.2) hs
      let q := Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I)/
        (Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I)-Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I))
      |deriv (fun u : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d) p 0
        (realizationCriticalHeight d+u,z.2.1)) z.1.1-q.re| ≤ C*d*Real.log (1/d) ∧
      |deriv (fun alpha : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d) p 0
        (realizationCriticalHeight d+z.1.1,alpha)) z.2.1+q.im| ≤ C*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := criticalInteriorNativeForceError_source_rate hK hsep
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hdpos hdhalf
  intro z hz ht hs
  have hd : 0 < d := hdpos
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact hd.ne'
  have he := interiorCylinderPoleChart_force_error_split hc.1 hc.2 hcrit ht hs (hsep z hz)
  have hh := hb z hz ht hs
  dsimp only at he hh ⊢
  rw [he.1,he.2] at hh
  exact hh

end SteklovLean.Realization.Finite


