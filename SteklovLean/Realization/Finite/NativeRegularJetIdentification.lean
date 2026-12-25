module

public import SteklovLean.Realization.Finite.InteriorPoleGlobalRegularPart
public import SteklovLean.Realization.Finite.LogGapSingularFactor
public import SteklovLean.Realization.Finite.NativeTwoPointCoordinates

@[expose] public section

/-! Identification of the native regular part and the exact two-point error. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

theorem interiorCylinderTwoPointPullback_eq_regular_lift {c t s φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (base : AddCircle (2 * Real.pi))
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c < s)
    (hφ : -Real.pi < φ ∧ φ ≤ Real.pi)
    (hne : Complex.exp ((t : ℂ) + (φ : ℂ)*Complex.I) ≠ Complex.exp (s : ℂ)) :
    interiorCylinderTwoPointPullback c base t s φ =
      Real.log (Real.sqrt ((t-s)^2+φ^2)) + interiorPoleRegularPartLift c s (t,φ) := by
  rw [interiorCylinderTwoPointPullback_eq_native base ht hs hne]
  have hh := interiorCylinderPoleField_sub_log_flat_eq_regularPart hc hc1
    (twoPointNativePole c base s hs) (twoPointNativeEvaluation c base t ht φ)
    (twoPointNativeEvaluation_ne base ht hs hne)
  have he : cylinderPoleCoordinates (twoPointNativePole c base s hs).1
      (twoPointNativeEvaluation c base t ht φ) = (t-s,φ) := by
    apply Prod.ext
    · rfl
    · change Real.Angle.toReal ((base + (φ : AddCircle (2*Real.pi))) - base) = φ
      rw [add_sub_cancel_left]
      exact Real.Angle.toReal_coe_eq_self_iff.mpr hφ
  rw [interiorCylinderPoleRegularPart_eq_lift, he] at hh
  change interiorCylinderPoleField c (twoPointNativePole c base s hs)
    ⟨twoPointNativeEvaluation c base t ht φ, twoPointNativeEvaluation_ne base ht hs hne⟩ -
      Real.log (cylinderFlatPoleRadius (twoPointNativePole c base s hs).1
        (twoPointNativeEvaluation c base t ht φ)) = interiorPoleRegularPartLift c s (t,φ) at hh
  have hr : cylinderFlatPoleRadius (twoPointNativePole c base s hs).1
      (twoPointNativeEvaluation c base t ht φ) = Real.sqrt ((t-s)^2+φ^2) := by
    unfold cylinderFlatPoleRadius
    rw [he]
  rw [hr] at hh
  linarith

/-- The regular extension of the complete error in the original fixed-source
cylinder lift. The source is held fixed in both derivatives. -/
def nativeRegularTwoPointError (c s : ℝ) (x : ℝ × ℝ) : ℝ :=
  interiorPoleRegularPartLift c s (s+x.1,x.2) -
    (x.1/2 + smoothLogarithmicPoleCorrection x)

theorem nativeRegularTwoPointError_eq {c s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hs : Real.artanh c < s) {u v : ℝ}
    (ht : Real.artanh c ≤ s+u) (hv : -Real.pi < v ∧ v ≤ Real.pi)
    (hne : Complex.exp (((s+u : ℝ) : ℂ)+(v : ℂ)*Complex.I) ≠ Complex.exp (s : ℂ)) :
    nativeRegularTwoPointError c s (u,v) = interiorTwoPointError c (s+u) s v := by
  have hh := interiorCylinderTwoPointPullback_eq_regular_lift hc hc1 0 ht hs hv hne
  have he := interiorCylinderTwoPointPullback_sub_target_eq_error hc hc1 0 ht hs hne
  have hl := (flatLogTarget_centered_quadratic (t := s+u) (s := s)
    (abs_le.mpr ⟨hv.1.le,hv.2⟩) hne).1
  rw [hh, hl] at he
  have hsimp : s+u-s = u := by ring
  rw [hsimp] at he
  dsimp [nativeRegularTwoPointError]
  linarith

theorem nativeRegularTwoPointError_at_zero {c s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hs : Real.artanh c < s) :
    nativeRegularTwoPointError c s 0 = selfForceR1 c s := by
  have hh := interiorPoleRegularPartLift_eq_fourier hc hc1 hs (s,0) hs.le
  have hv := greenFourierPoleRegularPart_at_pole hc hc1 hs
  have hz : smoothLogarithmicPoleCorrection (0 : ℝ × ℝ) = 0 :=
    smoothLogarithmicPoleCorrection_zero
  simpa [nativeRegularTwoPointError, hz] using hh.trans hv

theorem nativeRegularTwoPointError_hasFDerivAt_zero {c s : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (hd : criticality c ≠ 0) (hs : Real.artanh c < s) :
    HasFDerivAt (nativeRegularTwoPointError c s)
      ((deriv (selfForceR1 c) s / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
  have hf := interiorPoleRegularPartLift_hasFDerivAt_pole hc hc1 hd hs
  have hf' : HasFDerivAt (interiorPoleRegularPartLift c s)
      (((1+deriv (selfForceR1 c) s)/2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (s+(0:ℝ),(0:ℝ)) := by simpa using hf
  have hm : HasFDerivAt (fun x : ℝ × ℝ => (s+x.1,x.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    have hh := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_add s).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (0:ℝ × ℝ)))
    simpa using hh
  have hf'' : HasFDerivAt (interiorPoleRegularPartLift c s)
      (((1+deriv (selfForceR1 c) s)/2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((fun x : ℝ × ℝ => (s+x.1,x.2)) 0) := hf'
  have hcomp := HasFDerivAt.comp (f := fun x : ℝ × ℝ => (s+x.1,x.2))
    (g := interiorPoleRegularPartLift c s) 0 hf'' hm
  have hlin : HasFDerivAt (fun x : ℝ × ℝ => x.1/2)
      ((1/2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    simpa [div_eq_mul_inv, mul_comm] using
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_mul (1/2 : ℝ)
  have hh := hcomp.sub (hlin.add smoothLogarithmicPoleCorrection_hasFDerivAt_zero)
  have he : (((1+deriv (selfForceR1 c) s)/2) • ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) -
      ((1/2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + 0) =
      (deriv (selfForceR1 c) s / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    ext <;> simp <;> ring
  rw [he] at hh
  exact hh


end SteklovLean.Realization.Finite


