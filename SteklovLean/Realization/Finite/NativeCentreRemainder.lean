module

public import SteklovLean.Realization.Finite.NativeCentreForceJet

@[expose] public section

/-! The actual force-centred remainder in fixed-source coordinates. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Linear part of the fixed-source native lift. -/
def nativeFixedSourceLinear : (ℝ × ℝ) →L[ℝ] ArticlePoleCoordinates :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

theorem nativeFixedSourceCoordinates_sub (a : ℝ) (w : ℝ × ℝ) :
    nativeFixedSourceCoordinates a w - nativeFixedSourceCoordinates a 0 =
      nativeFixedSourceLinear w := by
  ext <;> simp [nativeFixedSourceCoordinates, nativeFixedSourceLinear]

theorem nativeFixedSourceCoordinates_hasFDerivAt (a : ℝ) (w : ℝ × ℝ) :
    HasFDerivAt (nativeFixedSourceCoordinates a) nativeFixedSourceLinear w := by
  have hh := nativeFixedSourceLinear.hasFDerivAt (x := w)
  have he : nativeFixedSourceCoordinates a =
      (fun x => nativeFixedSourceLinear x + nativeFixedSourceCoordinates a 0) := by
    funext x
    have hx := nativeFixedSourceCoordinates_sub a x
    exact (sub_eq_iff_eq_add).mp hx
  rw [he]
  exact hh.add_const _

/-- The actual two-point error with its constant and force jet removed in
the original radial-angular lift. -/
def nativeForceCentredError (d a : ℝ) (w : ℝ × ℝ) : ℝ :=
  nativeCriticalTwoPointError d (nativeFixedSourceCoordinates a w) -
    (selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+a) +
      deriv (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d+a) / 2 * w.1)

theorem nativeForceCentredError_eq {d a : ℝ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hd : criticality (realizationCriticalParameter d) ≠ 0)
    (hA : 0 ≤ realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
      (realizationCriticalParameter d)⁻¹)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a)
    (hp : criticalNativeErrorParameter d ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hg : ContDiffAt ℝ ∞ (criticalNativeReflected d) (nativeFixedSourceCoordinates a 0)) :
    nativeForceCentredError d a =
      (criticalNativeErrorRemainder d (nativeFixedSourceCoordinates a 0)) ∘
        nativeFixedSourceCoordinates a := by
  let q := nativeFixedSourceCoordinates a
  let f := criticalNativeSmoothPart d
  have hf : DifferentiableAt ℝ f (q 0) := by
    have hr := (nativeScaledRemainder_contDiffAt (criticalNativeErrorParameter d)
      (q 0) hp.1.1).comp (q 0)
        (show ContDiffAt ℝ ∞ (fun x : ArticlePoleCoordinates =>
          (criticalNativeErrorParameter d,x)) (q 0) by fun_prop)
    exact ((hr.differentiableAt (by simp)).const_mul _).sub
      ((hg.differentiableAt (by simp)).const_mul _)
  have hcomp := hf.hasFDerivAt.comp (0 : ℝ × ℝ)
    (nativeFixedSourceCoordinates_hasFDerivAt a 0)
  have hforce := criticalNativeSmoothPart_fixedSource_hasFDerivAt_zero hc hc1 hd hA hs hp hg
  have hder : (fderiv ℝ f (q 0)).comp nativeFixedSourceLinear =
      (deriv (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d+a) / 2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ := hcomp.unique hforce
  have hval := criticalNativeSmoothPart_fixedSource_at_zero hc hc1 hd hA hs hp hg
  funext w
  change nativeCriticalTwoPointError d (q w) - _ =
    nativeCriticalTwoPointError d (q w) - (f (q 0) + fderiv ℝ f (q 0) (q w - q 0))
  rw [nativeFixedSourceCoordinates_sub, ← ContinuousLinearMap.comp_apply, hder]
  have hval' : f (q 0) = selfForceR1 (realizationCriticalParameter d)
      (realizationCriticalHeight d+a) := hval
  rw [hval']
  rfl

/-- Linear pullback of a smooth germ in the fixed-source lift. -/
theorem nativeForceCentredError_iterated_bound {d a : ℝ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hd : criticality (realizationCriticalParameter d) ≠ 0)
    (hA : 0 ≤ realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
      (realizationCriticalParameter d)⁻¹)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a)
    (hp : criticalNativeErrorParameter d ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hg : ContDiffAt ℝ ∞ (criticalNativeReflected d) (nativeFixedSourceCoordinates a 0))
    (w : ℝ × ℝ)
    (hw : ContDiffAt ℝ ∞
      (criticalNativeErrorRemainder d (nativeFixedSourceCoordinates a 0))
        (nativeFixedSourceCoordinates a w)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (nativeForceCentredError d a) w‖ ≤
      ‖iteratedFDeriv ℝ n
        (criticalNativeErrorRemainder d (nativeFixedSourceCoordinates a 0))
          (nativeFixedSourceCoordinates a w)‖ * ‖nativeFixedSourceLinear‖^n := by
  rw [nativeForceCentredError_eq hc hc1 hd hA hs hp hg]
  let L := nativeFixedSourceLinear
  let q := nativeFixedSourceCoordinates a
  let f := criticalNativeErrorRemainder d (q 0)
  have he : f ∘ q = (fun x => (fun y => f (y+q 0)) (L x)) := by
    funext x
    change f (q x) = f (L x + q 0)
    rw [← nativeFixedSourceCoordinates_sub a x, sub_add_cancel]
  change ‖iteratedFDeriv ℝ n (f ∘ q) w‖ ≤ _
  rw [he]
  have he' : L w + q 0 = q w := by
    rw [← nativeFixedSourceCoordinates_sub a w]
    abel
  have hm : ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates => y+q 0) (L w) := by fun_prop
  have hw' : ContDiffAt ℝ ∞ (fun y => f (y+q 0)) (L w) :=
    by
      have hf' : ContDiffAt ℝ ∞ f ((fun y : ArticlePoleCoordinates => y+q 0) (L w)) := by
        change ContDiffAt ℝ ∞ f (L w+q 0)
        rw [he']
        exact hw
      exact hf'.comp (L w) hm
  have hh := linearPullback_iteratedFDeriv_norm_bound_at L n w hw'
  rw [iteratedFDeriv_comp_add_right, he'] at hh
  exact hh

end SteklovLean.Realization.Finite


