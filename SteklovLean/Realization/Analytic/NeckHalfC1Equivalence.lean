module

public import SteklovLean.Realization.Analytic.NeckEvenCircleC1
public import SteklovLean.Realization.Analytic.NeckHalfC1ExtensionBounds

@[expose] public section

/-! Genuine bounded linear equivalence between half Neumann C1 jets and even periodic C1 jets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def halfNeumannC1EvenExtension {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfNeumannC1Jet α) : EvenCircleC1Jet α :=
  ⟨halfNeumannC1CircleExtension hα0 hα1 F,
    (mem_evenCircleC1Submodule_iff α _).mpr (halfNeumannC1ValueMap_reflection hα0 F)⟩

theorem evenCircleC1Restriction_extension {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfNeumannC1Jet α) :
    evenCircleC1RestrictionCLM α (halfNeumannC1EvenExtension hα0 hα1 F) = F := by
  apply Subtype.ext
  exact halfCircleC1Restriction_extension hα0 hα1 F

theorem halfNeumannC1EvenExtension_restriction {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : EvenCircleC1Jet α) :
    halfNeumannC1EvenExtension hα0 hα1 (evenCircleC1RestrictionCLM α F) = F := by
  apply evenCircleC1RestrictionCLM_injective α
  exact evenCircleC1Restriction_extension hα0 hα1 _

theorem halfNeumannC1EvenExtension_add {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F G : HalfNeumannC1Jet α) :
    halfNeumannC1EvenExtension hα0 hα1 (F+G) = halfNeumannC1EvenExtension hα0 hα1 F+halfNeumannC1EvenExtension hα0 hα1 G := by
  apply evenCircleC1RestrictionCLM_injective α
  calc
    _ = F+G := evenCircleC1Restriction_extension hα0 hα1 _
    _ = evenCircleC1RestrictionCLM α (halfNeumannC1EvenExtension hα0 hα1 F)+
        evenCircleC1RestrictionCLM α (halfNeumannC1EvenExtension hα0 hα1 G) :=
      congrArg₂ (fun f g : HalfNeumannC1Jet α => f+g)
        (evenCircleC1Restriction_extension hα0 hα1 F).symm (evenCircleC1Restriction_extension hα0 hα1 G).symm
    _ = _ := ((evenCircleC1RestrictionCLM α).map_add _ _).symm

theorem halfNeumannC1EvenExtension_smul {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfNeumannC1Jet α) (c : ℝ) :
    halfNeumannC1EvenExtension hα0 hα1 (c • F) = c • halfNeumannC1EvenExtension hα0 hα1 F := by
  apply evenCircleC1RestrictionCLM_injective α
  calc
    _ = c • F := evenCircleC1Restriction_extension hα0 hα1 _
    _ = c • evenCircleC1RestrictionCLM α (halfNeumannC1EvenExtension hα0 hα1 F) :=
      congrArg (fun f : HalfNeumannC1Jet α => c • f) (evenCircleC1Restriction_extension hα0 hα1 F).symm
    _ = _ := ((evenCircleC1RestrictionCLM α).map_smul c _).symm

def halfNeumannC1EvenExtensionLinear {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) : HalfNeumannC1Jet α →ₗ[ℝ] EvenCircleC1Jet α where
  toFun := halfNeumannC1EvenExtension hα0 hα1
  map_add' := halfNeumannC1EvenExtension_add hα0 hα1
  map_smul' := by intro c F; exact halfNeumannC1EvenExtension_smul hα0 hα1 F c

def halfNeumannC1EvenExtensionCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) : HalfNeumannC1Jet α →L[ℝ] EvenCircleC1Jet α :=
  (halfNeumannC1EvenExtensionLinear hα0 hα1).mkContinuous halfNeumannC1ExtensionConstant (norm_halfNeumannC1CircleExtension_le hα0 hα1)

def halfNeumannC1EquivEvenCircle {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) : HalfNeumannC1Jet α ≃L[ℝ] EvenCircleC1Jet α where
  toLinearEquiv :=
    { toLinearMap := (halfNeumannC1EvenExtensionCLM hα0 hα1).toLinearMap
      invFun := evenCircleC1RestrictionCLM α
      left_inv := evenCircleC1Restriction_extension hα0 hα1
      right_inv := halfNeumannC1EvenExtension_restriction hα0 hα1 }
  continuous_toFun := (halfNeumannC1EvenExtensionCLM hα0 hα1).continuous
  continuous_invFun := (evenCircleC1RestrictionCLM α).continuous


end Steklov.Realization.Analytic.Neck
