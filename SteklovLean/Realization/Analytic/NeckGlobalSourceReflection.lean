module

public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen

@[expose] public section

/-! Genuine isometric radial reflection of whole-cylinder sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_ca79f990_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalRadialReflection : C(GlobalAngularCylinder,GlobalAngularCylinder) :=
  ⟨fun p => (-p.1,p.2),by fun_prop⟩

theorem globalRadialReflection_isometry : Isometry globalRadialReflection := by
  apply Isometry.of_dist_eq
  intro p r
  change max (dist (-p.1) (-r.1)) (dist p.2 r.2) = max (dist p.1 r.1) (dist p.2 r.2)
  rw [dist_neg_neg]

def globalReflectionSource {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    Source GlobalAngularCylinder α :=
  nonexpandingSourcePullback globalRadialReflection globalRadialReflection_isometry.lipschitzWith q

@[simp] theorem globalReflectionSource_values {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    values (globalReflectionSource q) (s,θ) = values q (-s,θ) := rfl

theorem norm_globalReflectionSource_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    ‖globalReflectionSource q‖ ≤ ‖q‖ :=
  norm_nonexpandingSourcePullback_le globalRadialReflection globalRadialReflection_isometry.lipschitzWith q

@[simp] theorem globalReflectionSource_involution {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    globalReflectionSource (globalReflectionSource q) = q := by
  apply source_ext
  intro p
  change values q (-(-p.1),p.2) = values q p
  rw [neg_neg]

theorem globalSourceAngularSlice_reflection {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) :
    globalSourceAngularSlice (globalReflectionSource q) s = globalSourceAngularSlice q (-s) := by
  ext θ
  rfl

@[simp] theorem globalSourceMomentBounded_reflection {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (sine : Bool) (n : ℤ) (s : ℝ) :
    globalSourceMomentBounded (globalReflectionSource q) sine n s =
      globalSourceMomentBounded q sine n (-s) := by
  simp only [globalSourceMomentBounded_value,globalSourceAngularSlice_reflection]

end Steklov.Realization.Analytic.Neck
