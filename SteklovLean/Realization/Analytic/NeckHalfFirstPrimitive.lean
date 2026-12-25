module

public import SteklovLean.Realization.Analytic.Holder.CircleContinuousPrimitive
public import SteklovLean.Realization.Analytic.NeckHalfSecondMean

@[expose] public section

/-! The actual first derivative of a half Neumann C2 jet extended by periodic integration. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_048e068c_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def halfNeumannFirstCircleMap {α : ℝ≥0} (F : HalfNeumannC2Jet α) : C(AddCircle (2*Real.pi),ℝ) :=
  anchoredCirclePrimitive (halfNeumannSecondCircleMap F) (integral_halfNeumannSecondCircleMap_eq_zero F) (-(Real.pi/2))

theorem halfNeumannFirstCircleMap_anchor {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    halfNeumannFirstCircleMap F ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = 0 :=
  anchoredCirclePrimitive_anchor _ _ _

theorem hasDerivAt_halfNeumannFirstCircleMap {α : ℝ≥0} (F : HalfNeumannC2Jet α) (x : ℝ) :
    HasDerivAt (fun t : ℝ => halfNeumannFirstCircleMap F (t : AddCircle (2*Real.pi)))
      (halfNeumannSecondCircleMap F (x : AddCircle (2*Real.pi))) x :=
  hasDerivAt_anchoredCirclePrimitive _ _ _ x

theorem halfNeumannFirstCircleMap_reflection {α : ℝ≥0} (F : HalfNeumannC2Jet α) (θ : AddCircle (2*Real.pi)) :
    halfNeumannFirstCircleMap F ((Real.pi : AddCircle (2*Real.pi))-θ) = -(halfNeumannFirstCircleMap F θ) := by
  let G := halfNeumannFirstCircleMap F
  let H : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => G ((Real.pi : AddCircle (2*Real.pi))-θ)+G θ,by fun_prop⟩
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => H (t : AddCircle (2*Real.pi))) 0 x := by
    have h := ((hasDerivAt_halfNeumannFirstCircleMap F (Real.pi-x)).comp x
      ((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x))).add (hasDerivAt_halfNeumannFirstCircleMap F x)
    have he := halfNeumannSecondCircleMap_reflection F (x : AddCircle (2*Real.pi))
    simpa only [Function.comp_def,zero_sub,mul_neg_one,AddCircle.coe_sub,he,neg_add_cancel] using! h
  have hl : (Real.pi : AddCircle (2*Real.pi))-((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) := by
    rw [← AddCircle.coe_sub,show Real.pi-(-(Real.pi/2)) = -(Real.pi/2)+2*Real.pi by ring,AddCircle.coe_add_period]
  have ha : H ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = 0 := by
    change G ((Real.pi : AddCircle (2*Real.pi))-((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)))+G ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = 0
    rw [hl,halfNeumannFirstCircleMap_anchor]
    norm_num
  have hz := circle_eq_zero_of_hasDerivAt_zero H hd (-(Real.pi/2)) ha
  have h := congrArg (fun K : C(AddCircle (2*Real.pi),ℝ) => K θ) hz
  change G ((Real.pi : AddCircle (2*Real.pi))-θ)+G θ = 0 at h
  linarith

theorem integral_halfNeumannFirstCircleMap_eq_zero {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    (∫ θ, halfNeumannFirstCircleMap F θ ∂AddCircle.haarAddCircle) = 0 := by
  have h := integral_sub_left_eq_self (halfNeumannFirstCircleMap F) AddCircle.haarAddCircle (Real.pi : AddCircle (2*Real.pi))
  simp only [halfNeumannFirstCircleMap_reflection] at h
  rw [integral_neg] at h
  linarith

theorem halfNeumannFirstCircleMap_on_interval {α : ℝ≥0} (F : HalfNeumannC2Jet α) (x : NeckHalfAngle) :
    halfNeumannFirstCircleMap F (x.val : AddCircle (2*Real.pi)) = F.val.val.2.1 x := by
  let a := halfAngleEndpoint false
  have hi : intervalIntegralCLM (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) a.val x.val (values F.val.val.2.2) =
      ∫ t in a.val..x.val, halfNeumannSecondCircleMap F (t : AddCircle (2*Real.pi)) := by
    change (∫ t in a.val..x.val, intervalExtension _ (values F.val.val.2.2) t) = _
    apply intervalIntegral.integral_congr
    intro t ht
    have hm := uIcc_subset_Icc a.property x.property ht
    rw [intervalExtension_on_interval _ _ ⟨t,hm⟩]
    exact (halfNeumannSecondCircleMap_on_interval F ⟨t,hm⟩).symm
  have h1 := (F.val.property a x).2
  have h0 := (mem_halfNeumannC2Submodule_iff α F.val).mp F.property false
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a.val) (b := x.val)
    (fun t _ => hasDerivAt_halfNeumannFirstCircleMap F t)
    ((continuous_circleRealLift (halfNeumannSecondCircleMap F)).intervalIntegrable a.val x.val)
  rw [h0,sub_zero,hi] at h1
  have ha : halfNeumannFirstCircleMap F (a.val : AddCircle (2*Real.pi)) = 0 := halfNeumannFirstCircleMap_anchor F
  rw [ha,sub_zero] at hg
  exact hg.symm.trans h1.symm

end Steklov.Realization.Analytic.Neck
