module

public import SteklovLean.Realization.Analytic.Holder.CircleIntegral

@[expose] public section

/-! A genuine periodic primitive of a continuous circle function with zero Haar mean. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_67869d05_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def circleRealPrimitive (F : C(AddCircle (2*Real.pi),ℝ)) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, F (t : AddCircle (2*Real.pi))

theorem hasDerivAt_circleRealPrimitive (F : C(AddCircle (2*Real.pi),ℝ)) (x : ℝ) :
    HasDerivAt (circleRealPrimitive F) (F (x : AddCircle (2*Real.pi))) x := by
  have hc := continuous_circleRealLift F
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem circleRealPrimitive_periodic (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) :
    Function.Periodic (circleRealPrimitive F) (2*Real.pi) := by
  have hp : Function.Periodic (fun x : ℝ => F (x : AddCircle (2*Real.pi))) (2*Real.pi) := by
    intro x
    change F ((x+2*Real.pi : ℝ) : AddCircle (2*Real.pi)) = _
    rw [AddCircle.coe_add_period]
  have hz : (∫ x in (0 : ℝ)..(2*Real.pi), F (x : AddCircle (2*Real.pi))) = 0 := by
    have h := hF
    rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage (2*Real.pi) 0] at h
    simpa only [zero_add,smul_eq_mul,mul_eq_zero,inv_eq_zero,show 2*Real.pi ≠ 0 by positivity,false_or] using h
  intro x
  change (∫ t in (0 : ℝ)..x+2*Real.pi, F (t : AddCircle (2*Real.pi))) = _
  rw [hp.intervalIntegral_add_eq_add 0 x (continuous_circleRealLift F).intervalIntegrable]
  simp only [zero_add,hz,add_zero,circleRealPrimitive]

def circleContinuousPrimitive (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨(circleRealPrimitive_periodic F hF).lift,by
    have hc : Continuous (circleRealPrimitive F) := continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_circleRealPrimitive F x).continuousAt)
    exact (continuous_coinduced_dom (f := (fun x : ℝ => (x : AddCircle (2*Real.pi))))).mpr hc⟩

theorem circleContinuousPrimitive_coe (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) (x : ℝ) :
    circleContinuousPrimitive F hF (x : AddCircle (2*Real.pi)) = circleRealPrimitive F x := rfl

theorem hasDerivAt_circleContinuousPrimitive (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => circleContinuousPrimitive F hF (t : AddCircle (2*Real.pi)))
      (F (x : AddCircle (2*Real.pi))) x :=
  hasDerivAt_circleRealPrimitive F x

theorem norm_circleContinuousPrimitive_le (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) :
    ‖circleContinuousPrimitive F hF‖ ≤ (2*Real.pi)*‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  obtain ⟨x,hx,rfl⟩ := by
    simpa only [mem_image] using AddCircle.coe_image_Ico_eq (2*Real.pi) 0 ▸ mem_univ θ
  rw [circleContinuousPrimitive_coe]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t (_ : t ∈ uIoc (0 : ℝ) x) => F.norm_coe_le_norm (t : AddCircle (2*Real.pi)))
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 2*Real.pi := by simpa only [zero_add] using hx.2.le
  have h' : ‖circleRealPrimitive F x‖ ≤ ‖F‖*x := by
    simpa only [circleRealPrimitive,sub_zero,abs_of_nonneg hx0] using! h
  exact h'.trans (by nlinarith [norm_nonneg F])

def anchoredCirclePrimitive (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) (a : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  circleContinuousPrimitive F hF-ContinuousMap.const _ (circleContinuousPrimitive F hF (a : AddCircle (2*Real.pi)))

theorem anchoredCirclePrimitive_anchor (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) (a : ℝ) :
    anchoredCirclePrimitive F hF a (a : AddCircle (2*Real.pi)) = 0 := sub_self _

theorem hasDerivAt_anchoredCirclePrimitive (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) (a x : ℝ) :
    HasDerivAt (fun t : ℝ => anchoredCirclePrimitive F hF a (t : AddCircle (2*Real.pi)))
      (F (x : AddCircle (2*Real.pi))) x :=
  (hasDerivAt_circleContinuousPrimitive F hF x).sub_const _

theorem norm_anchoredCirclePrimitive_le (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle) = 0) (a : ℝ) :
    ‖anchoredCirclePrimitive F hF a‖ ≤ (4*Real.pi)*‖F‖ := by
  have hp := norm_circleContinuousPrimitive_le F hF
  have hv := (circleContinuousPrimitive F hF).norm_coe_le_norm (a : AddCircle (2*Real.pi))
  calc
    _ ≤ ‖circleContinuousPrimitive F hF‖+‖ContinuousMap.const (AddCircle (2*Real.pi)) (circleContinuousPrimitive F hF (a : AddCircle (2*Real.pi)))‖ := norm_sub_le _ _
    _ ≤ 2*‖circleContinuousPrimitive F hF‖ := by
      have hc : ‖ContinuousMap.const (AddCircle (2*Real.pi)) (circleContinuousPrimitive F hF (a : AddCircle (2*Real.pi)))‖ ≤
          ‖circleContinuousPrimitive F hF‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => hv)
      linarith
    _ ≤ _ := by nlinarith only [hp]

theorem circle_eq_zero_of_hasDerivAt_zero (F : C(AddCircle (2*Real.pi),ℝ))
    (hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => F (t : AddCircle (2*Real.pi))) 0 x)
    (a : ℝ) (ha : F (a : AddCircle (2*Real.pi)) = 0) : F = 0 := by
  ext θ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
    (fun t _ => hd t) (intervalIntegrable_const)
  change F (x : AddCircle (2*Real.pi)) = 0
  simpa only [intervalIntegral.integral_zero,ha,sub_zero] using! h.symm

end Steklov.Realization.Analytic.Holder
