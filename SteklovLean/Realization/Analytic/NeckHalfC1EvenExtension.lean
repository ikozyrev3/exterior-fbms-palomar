module

public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.CircleDerivativeHolderLift
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC1
public import SteklovLean.Realization.Analytic.NeckHalfOddSource
public import SteklovLean.Realization.Analytic.NeckHalfPrimitiveReflection

@[expose] public section

/-! Actual even C1 extension of arbitrary half Neumann C1 data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_455c7c02_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def halfNeumannC1DerivativeSource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) :
    Source (AddCircle (2*Real.pi)) α :=
  halfCircleOddSource hα0 F.val.val.2 ((mem_halfNeumannC1Submodule_iff α F.val).mp F.property)

def halfNeumannC1DerivativeMap {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) : C(AddCircle (2*Real.pi),ℝ) :=
  sourceToContinuousCLM α (halfNeumannC1DerivativeSource hα0 F)

theorem integral_halfNeumannC1DerivativeMap_eq_zero {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) :
    (∫ θ, halfNeumannC1DerivativeMap hα0 F θ ∂AddCircle.haarAddCircle) = 0 :=
  integral_halfCircleOddSource_eq_zero hα0 F.val.val.2 ((mem_halfNeumannC1Submodule_iff α F.val).mp F.property)

def halfNeumannC1ValueMap {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) : C(AddCircle (2*Real.pi),ℝ) :=
  anchoredCirclePrimitive (halfNeumannC1DerivativeMap hα0 F) (integral_halfNeumannC1DerivativeMap_eq_zero hα0 F) (-(Real.pi/2))+
    ContinuousMap.const _ (F.val.val.1 (halfAngleEndpoint false))

theorem halfNeumannC1ValueMap_anchor {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) :
    halfNeumannC1ValueMap hα0 F ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = F.val.val.1 (halfAngleEndpoint false) := by
  change anchoredCirclePrimitive _ _ _ _+_ = _
  rw [anchoredCirclePrimitive_anchor,zero_add]
  rfl

theorem hasDerivAt_halfNeumannC1ValueMap {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) (x : ℝ) :
    HasDerivAt (fun t : ℝ => halfNeumannC1ValueMap hα0 F (t : AddCircle (2*Real.pi)))
      (halfNeumannC1DerivativeMap hα0 F (x : AddCircle (2*Real.pi))) x :=
  (hasDerivAt_anchoredCirclePrimitive _ _ _ x).add_const _

theorem halfNeumannC1ValueMap_reflection {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α)
    (θ : AddCircle (2*Real.pi)) :
    halfNeumannC1ValueMap hα0 F ((Real.pi : AddCircle (2*Real.pi))-θ) = halfNeumannC1ValueMap hα0 F θ :=
  circle_even_of_odd_derivative _ _ (hasDerivAt_halfNeumannC1ValueMap hα0 F)
    (halfCircleOddSource_reflection hα0 F.val.val.2 ((mem_halfNeumannC1Submodule_iff α F.val).mp F.property)) θ

theorem halfNeumannC1ValueMap_on_interval {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) (x : NeckHalfAngle) :
    halfNeumannC1ValueMap hα0 F (x.val : AddCircle (2*Real.pi)) = F.val.val.1 x := by
  let a := halfAngleEndpoint false
  have hi : intervalIntegralCLM (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) a.val x.val (values F.val.val.2) =
      ∫ t in a.val..x.val, halfNeumannC1DerivativeMap hα0 F (t : AddCircle (2*Real.pi)) := by
    change (∫ t in a.val..x.val, intervalExtension _ (values F.val.val.2) t) = _
    apply intervalIntegral.integral_congr
    intro t ht
    have hm := uIcc_subset_Icc a.property x.property ht
    rw [intervalExtension_on_interval _ _ ⟨t,hm⟩]
    exact (halfCircleOddSource_on_interval hα0 F.val.val.2 ((mem_halfNeumannC1Submodule_iff α F.val).mp F.property) ⟨t,hm⟩).symm
  have h1 := F.val.property a x
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a.val) (b := x.val)
    (fun t _ => hasDerivAt_halfNeumannC1ValueMap hα0 F t)
    ((continuous_circleRealLift (halfNeumannC1DerivativeMap hα0 F)).intervalIntegrable a.val x.val)
  have ha : halfNeumannC1ValueMap hα0 F (a.val : AddCircle (2*Real.pi)) = F.val.val.1 a := halfNeumannC1ValueMap_anchor hα0 F
  rw [hi] at h1
  rw [ha] at hg
  linarith

def halfNeumannC1ValueSource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfNeumannC1Jet α) :
    Source (AddCircle (2*Real.pi)) α :=
  boundedLipschitzHolderSource hα1 (halfNeumannC1ValueMap hα0 F) ‖halfNeumannC1ValueMap hα0 F‖ ‖halfNeumannC1DerivativeMap hα0 F‖
    (fun θ => by simpa only [Real.norm_eq_abs] using! (halfNeumannC1ValueMap hα0 F).norm_coe_le_norm θ)
    (norm_nonneg _) (circleCMap_lipschitz_of_hasDerivAt _ _ (hasDerivAt_halfNeumannC1ValueMap hα0 F))

def halfNeumannC1CircleExtension {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfNeumannC1Jet α) : CircleC1Jet α :=
  ⟨(halfNeumannC1ValueSource hα0 hα1 F,halfNeumannC1DerivativeSource hα0 F),
    (mem_circleC1JetSubmodule_iff_derivative _).mpr (hasDerivAt_halfNeumannC1ValueMap hα0 F)⟩

theorem halfCircleC1Restriction_extension {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfNeumannC1Jet α) :
    halfCircleC1RestrictionCLM α (halfNeumannC1CircleExtension hα0 hα1 F) = F.val := by
  apply Subtype.ext
  apply Prod.ext
  · ext x
    exact halfNeumannC1ValueMap_on_interval hα0 F x
  · exact halfCircleSourceRestriction_odd_extension hα0 F.val.val.2 ((mem_halfNeumannC1Submodule_iff α F.val).mp F.property)

end Steklov.Realization.Analytic.Neck
