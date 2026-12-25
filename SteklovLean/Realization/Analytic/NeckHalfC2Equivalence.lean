module

public import SteklovLean.Realization.Analytic.NeckEvenCircleC2
public import SteklovLean.Realization.Analytic.NeckHalfC2ExtensionBounds

@[expose] public section

/-! Genuine bounded linear equivalence between half Neumann C2 jets and even periodic C2 jets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def halfNeumannC2EvenExtension {α : ℝ≥0} (F : HalfNeumannC2Jet α) : EvenCircleC2Jet α :=
  ⟨halfNeumannC2CircleExtension F,
    (mem_evenCircleC2Submodule_iff α _).mpr (halfNeumannHeightCircleMap_reflection F)⟩

theorem evenCircleC2Restriction_extension {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    evenCircleC2RestrictionCLM α (halfNeumannC2EvenExtension F) = F := by
  apply Subtype.ext
  exact halfCircleC2Restriction_extension F

theorem halfNeumannC2EvenExtension_restriction {α : ℝ≥0} (F : EvenCircleC2Jet α) :
    halfNeumannC2EvenExtension (evenCircleC2RestrictionCLM α F) = F := by
  apply evenCircleC2RestrictionCLM_injective α
  exact evenCircleC2Restriction_extension _

theorem halfNeumannC2EvenExtension_add {α : ℝ≥0} (F G : HalfNeumannC2Jet α) :
    halfNeumannC2EvenExtension (F+G) = halfNeumannC2EvenExtension F+halfNeumannC2EvenExtension G := by
  apply evenCircleC2RestrictionCLM_injective α
  calc
    _ = F+G := evenCircleC2Restriction_extension _
    _ = evenCircleC2RestrictionCLM α (halfNeumannC2EvenExtension F)+
        evenCircleC2RestrictionCLM α (halfNeumannC2EvenExtension G) :=
      congrArg₂ (fun f g : HalfNeumannC2Jet α => f+g)
        (evenCircleC2Restriction_extension F).symm (evenCircleC2Restriction_extension G).symm
    _ = _ := ((evenCircleC2RestrictionCLM α).map_add _ _).symm

theorem halfNeumannC2EvenExtension_smul {α : ℝ≥0} (F : HalfNeumannC2Jet α) (c : ℝ) :
    halfNeumannC2EvenExtension (c • F) = c • halfNeumannC2EvenExtension F := by
  apply evenCircleC2RestrictionCLM_injective α
  calc
    _ = c • F := evenCircleC2Restriction_extension _
    _ = c • evenCircleC2RestrictionCLM α (halfNeumannC2EvenExtension F) :=
      congrArg (fun f : HalfNeumannC2Jet α => c • f) (evenCircleC2Restriction_extension F).symm
    _ = _ := ((evenCircleC2RestrictionCLM α).map_smul c _).symm

def halfNeumannC2EvenExtensionLinear (α : ℝ≥0) : HalfNeumannC2Jet α →ₗ[ℝ] EvenCircleC2Jet α where
  toFun := halfNeumannC2EvenExtension
  map_add' := halfNeumannC2EvenExtension_add
  map_smul' := by intro c F; exact halfNeumannC2EvenExtension_smul F c

def halfNeumannC2EvenExtensionCLM (α : ℝ≥0) : HalfNeumannC2Jet α →L[ℝ] EvenCircleC2Jet α :=
  (halfNeumannC2EvenExtensionLinear α).mkContinuous halfNeumannC2ExtensionConstant norm_halfNeumannC2CircleExtension_le

def halfNeumannC2EquivEvenCircle (α : ℝ≥0) : HalfNeumannC2Jet α ≃L[ℝ] EvenCircleC2Jet α where
  toLinearEquiv :=
    { toLinearMap := (halfNeumannC2EvenExtensionCLM α).toLinearMap
      invFun := evenCircleC2RestrictionCLM α
      left_inv := evenCircleC2Restriction_extension
      right_inv := halfNeumannC2EvenExtension_restriction }
  continuous_toFun := (halfNeumannC2EvenExtensionCLM α).continuous
  continuous_invFun := (evenCircleC2RestrictionCLM α).continuous


theorem halfNeumannC2EquivEvenCircle_restrict_value {α : ℝ≥0} (F : HalfNeumannC2Jet α) (x : NeckHalfAngle) :
    (halfNeumannC2EquivEvenCircle α F).val.val.1 (x.val : AddCircle (2*Real.pi)) = F.val.val.1 x :=
  halfNeumannHeightCircleMap_on_interval F x


end Steklov.Realization.Analytic.Neck
