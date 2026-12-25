module

public import SteklovLean.Realization.Finite.FullCriticalNativeCentre
public import SteklovLean.Realization.Finite.NativeLogCentreJet
public import SteklovLean.Realization.Finite.NativeRegularJetIdentification
public import SteklovLean.Realization.Finite.PuncturedJetExtension

@[expose] public section

/-! Identification of the subtracted smooth jet with the actual force jet. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The critical smooth extension in a fixed-source chart. -/
def criticalFixedSourceSmooth (d a : ℝ) (w : ℝ × ℝ) : ℝ :=
  criticalNativeSmoothPart d (nativeFixedSourceCoordinates a w) +
    criticalNativeErrorScale d * nativeScaledLogTerm (criticalNativeErrorParameter d)
      (nativeFixedSourceCoordinates a w)

theorem criticalFixedSourceSmooth_eq_regular_eventually {d a : ℝ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hd : criticality (realizationCriticalParameter d) ≠ 0)
    (hA : 0 ≤ realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
      (realizationCriticalParameter d)⁻¹)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d + a) :
    criticalFixedSourceSmooth d a =ᶠ[𝓝[≠] (0 : ℝ × ℝ)]
      nativeRegularTwoPointError (realizationCriticalParameter d) (realizationCriticalHeight d+a) := by
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  have hnear : ∀ᶠ w : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ),
      Real.artanh c < T+a+w.1 ∧ -Real.pi < w.2 ∧ w.2 < Real.pi := by
    have ht : Continuous (fun w : ℝ × ℝ => T+a+w.1) := by fun_prop
    have ha : Continuous (fun w : ℝ × ℝ => w.2) := continuous_snd
    filter_upwards [(isOpen_lt continuous_const ht).mem_nhds (show Real.artanh c < T+a+0 by simpa using hs),
      (isOpen_lt continuous_const ha).mem_nhds (show -Real.pi < (0:ℝ) from neg_neg_of_pos Real.pi_pos),
      (isOpen_lt ha continuous_const).mem_nhds Real.pi_pos] with w hw hw' hw''
    exact ⟨hw,hw',hw''⟩
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
  have hw0' : w ≠ 0 := hw0
  let q := nativeFixedSourceCoordinates a w
  have hq := nativeFixedSourceCoordinates_ne (a := a) hw0'
  have hnorm : ‖articlePoleRelativePlaneCLM q‖ ≤ 1 ∨
      1 < ‖articlePoleRelativePlaneCLM q‖ := le_or_gt _ _
  have hne : Complex.exp (((T+a+w.1 : ℝ) : ℂ)+(w.2 : ℂ)*Complex.I) ≠ Complex.exp ((T+a : ℝ) : ℂ) := by
    apply (cylinderComplexPoint_ne_iff_native_separation _ _ _).mpr
    by_cases h : w.1 = 0
    · right
      have hv : w.2 ≠ 0 := by
        intro hv
        apply hw0'
        exact Prod.ext h hv
      intro hh
      have he := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hw.2.1,hw.2.2.le⟩
      rw [hh, Real.Angle.toReal_zero] at he
      exact hv he.symm
    · left
      intro hh
      exact h (by linarith)
  have he := interiorNonreflectedError_eq_normalized hc hc1 hd T (a+w.1) a w.2 hA
    (by
      have hh := (cylinderComplexPoint_ne_iff_native_separation _ _ _).mp hne
      apply (cylinderComplexPoint_ne_iff_native_separation _ _ _).mpr
      exact hh.imp_left (fun h h' => h (by linarith)))
  have he' : nativeCriticalTwoPointError d q =
      criticalNativeErrorScale d * nativeScaledError (criticalNativeErrorParameter d) q -
        2 * criticalNativeReflected d q := by
    change interiorNonreflectedError c (T+(a+w.1)) (T+a) (w.2-0) -
      2 * criticalNativeReflected d q = _
    rw [sub_zero, he]
    simp only [criticalNativeErrorScale, criticalNativeErrorParameter, nativeScaledError, nonreflectedNormalizedFamily, q, nativeFixedSourceCoordinates, sub_zero, T]
  have hrel := nativeRegularTwoPointError_eq hc hc1 hs (u := w.1) (v := w.2)
    (by dsimp [T, c] at hw; linarith [hw.1]) ⟨hw.2.1,hw.2.2.le⟩ hne
  have heq : nativeCriticalTwoPointError d q =
      nativeRegularTwoPointError c (T+a) w := by
    rw [hrel]
    change interiorTwoPointError c (T+(a+w.1)) (T+a) (w.2-0) = _
    rw [sub_zero, add_assoc]
  have hde := nativeScaledError_decomposition (criticalNativeErrorParameter d) q
  dsimp [criticalFixedSourceSmooth, criticalNativeSmoothPart]
  change criticalNativeErrorScale d * nativeScaledRemainder (criticalNativeErrorParameter d) q -
      2 * criticalNativeReflected d q + criticalNativeErrorScale d *
      nativeScaledLogTerm (criticalNativeErrorParameter d) q = _
  rw [← heq, he', hde]
  ring


/-- The jet subtracted in the critical coordinates equals the true
regularized native force jet. -/
theorem criticalFixedSourceSmooth_hasFDerivAt_zero {d a : ℝ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hd : criticality (realizationCriticalParameter d) ≠ 0)
    (hA : 0 ≤ realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
      (realizationCriticalParameter d)⁻¹)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a)
    (hp : criticalNativeErrorParameter d ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hg : ContDiffAt ℝ ∞ (criticalNativeReflected d) (nativeFixedSourceCoordinates a 0)) :
    HasFDerivAt (criticalFixedSourceSmooth d a)
      ((deriv (selfForceR1 (realizationCriticalParameter d))
        (realizationCriticalHeight d+a) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
  let q := nativeFixedSourceCoordinates a
  have hq := (nativeFixedSourceCoordinates_contDiff a).contDiffAt (x := (0 : ℝ × ℝ))
  have hz : articlePoleRelativePlaneCLM (q 0) = 0 := nativeFixedSourceCoordinates_zero a
  have hr : ContDiffAt ℝ ∞ (nativeScaledRemainder (criticalNativeErrorParameter d)) (q 0) :=
    (nativeScaledRemainder_contDiffAt _ _ hp.1.1).comp _
      (show ContDiffAt ℝ ∞ (fun x : ArticlePoleCoordinates => (criticalNativeErrorParameter d,x))
        (q 0) by fun_prop)
  have hsm : DifferentiableAt ℝ (criticalNativeSmoothPart d) (q 0) := by
    unfold criticalNativeSmoothPart
    exact ((hr.differentiableAt (by simp)).const_mul _).sub
      ((hg.differentiableAt (by simp)).const_mul _)
  have hl := (nativeScaledLogTerm_hasFDerivAt_centre
    (criticalNativeErrorParameter d) hp (q 0) hz).differentiableAt
  have hf : DifferentiableAt ℝ (criticalFixedSourceSmooth d a) 0 := by
    exact ((hsm.comp 0 (hq.differentiableAt (by simp))).add
      ((hl.comp 0 (hq.differentiableAt (by simp))).const_mul _))
  have hg' := nativeRegularTwoPointError_hasFDerivAt_zero hc hc1 hd hs
  have he := criticalFixedSourceSmooth_eq_regular_eventually hc hc1 hd hA hs
  have he' := eventuallyEq_of_punctured_eq_of_continuousAt hf.continuousAt hg'.continuousAt he
  exact hg'.congr_of_eventuallyEq he'

theorem criticalFixedSourceSmooth_at_zero {d a : ℝ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hd : criticality (realizationCriticalParameter d) ≠ 0)
    (hA : 0 ≤ realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
      (realizationCriticalParameter d)⁻¹)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a)
    (hp : criticalNativeErrorParameter d ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hg : ContDiffAt ℝ ∞ (criticalNativeReflected d) (nativeFixedSourceCoordinates a 0)) :
    criticalFixedSourceSmooth d a 0 =
      selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+a) := by
  have h := criticalFixedSourceSmooth_hasFDerivAt_zero hc hc1 hd hA hs hp hg
  have hreg := nativeRegularTwoPointError_hasFDerivAt_zero hc hc1 hd hs
  have he := eventuallyEq_of_punctured_eq_of_continuousAt h.continuousAt hreg.continuousAt
    (criticalFixedSourceSmooth_eq_regular_eventually hc hc1 hd hA hs)
  exact he.eq_of_nhds.trans (nativeRegularTwoPointError_at_zero hc hc1 hs)


/-- The smooth term used in the full error estimate has exactly the
force jet, since the omitted logarithmic term has zero first derivative. -/
theorem criticalNativeSmoothPart_fixedSource_hasFDerivAt_zero {d a : ℝ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hd : criticality (realizationCriticalParameter d) ≠ 0)
    (hA : 0 ≤ realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
      (realizationCriticalParameter d)⁻¹)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a)
    (hp : criticalNativeErrorParameter d ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hg : ContDiffAt ℝ ∞ (criticalNativeReflected d) (nativeFixedSourceCoordinates a 0)) :
    HasFDerivAt (fun w => criticalNativeSmoothPart d (nativeFixedSourceCoordinates a w))
      ((deriv (selfForceR1 (realizationCriticalParameter d))
        (realizationCriticalHeight d+a) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
  have hl := (nativeScaledLogTerm_hasFDerivAt_centre (criticalNativeErrorParameter d) hp
    (nativeFixedSourceCoordinates a 0) (nativeFixedSourceCoordinates_zero a)).comp
      (0 : ℝ × ℝ) ((nativeFixedSourceCoordinates_contDiff a).differentiable
        (by simp) 0).hasFDerivAt
  have hl' : HasFDerivAt (fun w => criticalNativeErrorScale d *
      nativeScaledLogTerm (criticalNativeErrorParameter d) (nativeFixedSourceCoordinates a w))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    simpa [Function.comp_def] using hl.const_mul (criticalNativeErrorScale d)
  have hfull := criticalFixedSourceSmooth_hasFDerivAt_zero hc hc1 hd hA hs hp hg
  have hh := hfull.sub hl'
  have he : (criticalFixedSourceSmooth d a -
      fun w => criticalNativeErrorScale d * nativeScaledLogTerm
        (criticalNativeErrorParameter d) (nativeFixedSourceCoordinates a w)) =
      (fun w => criticalNativeSmoothPart d (nativeFixedSourceCoordinates a w)) := by
    funext w
    simp [criticalFixedSourceSmooth]
  rw [he, sub_zero] at hh
  exact hh


theorem criticalNativeSmoothPart_fixedSource_at_zero {d a : ℝ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hd : criticality (realizationCriticalParameter d) ≠ 0)
    (hA : 0 ≤ realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
      (realizationCriticalParameter d)⁻¹)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a)
    (hp : criticalNativeErrorParameter d ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hg : ContDiffAt ℝ ∞ (criticalNativeReflected d) (nativeFixedSourceCoordinates a 0)) :
    criticalNativeSmoothPart d (nativeFixedSourceCoordinates a 0) =
      selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+a) := by
  have hh := criticalFixedSourceSmooth_at_zero hc hc1 hd hA hs hp hg
  have hz := nativeScaledLogTerm_zero_of_relative
    (p := criticalNativeErrorParameter d) (nativeFixedSourceCoordinates_zero a)
  simpa [criticalFixedSourceSmooth, hz] using hh

end SteklovLean.Realization.Finite


