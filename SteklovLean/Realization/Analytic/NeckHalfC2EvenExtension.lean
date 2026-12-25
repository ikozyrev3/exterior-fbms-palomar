module

public import SteklovLean.Realization.Analytic.NeckHalfFirstPrimitive

@[expose] public section

/-! Actual even periodic C2 extension of an arbitrary compatible half Neumann C2 jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_ac36d594_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def halfNeumannHeightCircleMap {α : ℝ≥0} (F : HalfNeumannC2Jet α) : C(AddCircle (2*Real.pi),ℝ) :=
  anchoredCirclePrimitive (halfNeumannFirstCircleMap F) (integral_halfNeumannFirstCircleMap_eq_zero F) (-(Real.pi/2))+
    ContinuousMap.const _ (F.val.val.1 (halfAngleEndpoint false))

theorem halfNeumannHeightCircleMap_anchor {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    halfNeumannHeightCircleMap F ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = F.val.val.1 (halfAngleEndpoint false) := by
  change anchoredCirclePrimitive _ _ _ _+_ = _
  rw [anchoredCirclePrimitive_anchor,zero_add]
  rfl

theorem hasDerivAt_halfNeumannHeightCircleMap {α : ℝ≥0} (F : HalfNeumannC2Jet α) (x : ℝ) :
    HasDerivAt (fun t : ℝ => halfNeumannHeightCircleMap F (t : AddCircle (2*Real.pi)))
      (halfNeumannFirstCircleMap F (x : AddCircle (2*Real.pi))) x :=
  (hasDerivAt_anchoredCirclePrimitive _ _ _ x).add_const _

theorem halfNeumannHeightCircleMap_on_interval {α : ℝ≥0} (F : HalfNeumannC2Jet α) (x : NeckHalfAngle) :
    halfNeumannHeightCircleMap F (x.val : AddCircle (2*Real.pi)) = F.val.val.1 x := by
  let a := halfAngleEndpoint false
  have hi : intervalIntegralCLM (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) a.val x.val F.val.val.2.1 =
      ∫ t in a.val..x.val, halfNeumannFirstCircleMap F (t : AddCircle (2*Real.pi)) := by
    change (∫ t in a.val..x.val, intervalExtension _ F.val.val.2.1 t) = _
    apply intervalIntegral.integral_congr
    intro t ht
    have hm := uIcc_subset_Icc a.property x.property ht
    rw [intervalExtension_on_interval _ _ ⟨t,hm⟩]
    exact (halfNeumannFirstCircleMap_on_interval F ⟨t,hm⟩).symm
  have h1 := (F.val.property a x).1
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a.val) (b := x.val)
    (fun t _ => hasDerivAt_halfNeumannHeightCircleMap F t)
    ((continuous_circleRealLift (halfNeumannFirstCircleMap F)).intervalIntegrable a.val x.val)
  have ha : halfNeumannHeightCircleMap F (a.val : AddCircle (2*Real.pi)) = F.val.val.1 a :=
    halfNeumannHeightCircleMap_anchor F
  rw [hi] at h1
  rw [ha] at hg
  linarith

theorem halfNeumannHeightCircleMap_reflection {α : ℝ≥0} (F : HalfNeumannC2Jet α) (θ : AddCircle (2*Real.pi)) :
    halfNeumannHeightCircleMap F ((Real.pi : AddCircle (2*Real.pi))-θ) = halfNeumannHeightCircleMap F θ := by
  let G := halfNeumannHeightCircleMap F
  let H : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => G ((Real.pi : AddCircle (2*Real.pi))-θ)-G θ,by fun_prop⟩
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => H (t : AddCircle (2*Real.pi))) 0 x := by
    have h := ((hasDerivAt_halfNeumannHeightCircleMap F (Real.pi-x)).comp x
      ((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x))).sub (hasDerivAt_halfNeumannHeightCircleMap F x)
    have he := halfNeumannFirstCircleMap_reflection F (x : AddCircle (2*Real.pi))
    simpa only [Function.comp_def,zero_sub,mul_neg_one,AddCircle.coe_sub,he,neg_neg,sub_self] using! h
  have hl : (Real.pi : AddCircle (2*Real.pi))-((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) := by
    rw [← AddCircle.coe_sub,show Real.pi-(-(Real.pi/2)) = -(Real.pi/2)+2*Real.pi by ring,AddCircle.coe_add_period]
  have ha : H ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = 0 := by
    change G ((Real.pi : AddCircle (2*Real.pi))-((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)))-G ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = 0
    rw [hl,sub_self]
  have hz := circle_eq_zero_of_hasDerivAt_zero H hd (-(Real.pi/2)) ha
  have h := congrArg (fun K : C(AddCircle (2*Real.pi),ℝ) => K θ) hz
  change G ((Real.pi : AddCircle (2*Real.pi))-θ)-G θ = 0 at h
  exact sub_eq_zero.mp h

def halfNeumannC2CircleExtension {α : ℝ≥0} (F : HalfNeumannC2Jet α) : CircleC2Jet α :=
  circleC2JetOfFunctions (halfNeumannHeightCircleMap F) (halfNeumannFirstCircleMap F)
    (halfNeumannSecondCircleSource F) (hasDerivAt_halfNeumannHeightCircleMap F) (hasDerivAt_halfNeumannFirstCircleMap F)

theorem halfCircleC2Restriction_extension {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    halfCircleC2RestrictionCLM α (halfNeumannC2CircleExtension F) = F.val := by
  apply Subtype.ext
  apply Prod.ext
  · ext x
    exact halfNeumannHeightCircleMap_on_interval F x
  · apply Prod.ext
    · ext x
      exact halfNeumannFirstCircleMap_on_interval F x
    · exact halfCircleSourceRestriction_extension α F.val.val.2.2

end Steklov.Realization.Analytic.Neck
