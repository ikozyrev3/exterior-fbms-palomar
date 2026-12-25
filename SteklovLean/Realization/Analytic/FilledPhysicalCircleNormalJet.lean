module

public import SteklovLean.Realization.Analytic.FilledPhysicalCircleValueJet

@[expose] public section

/-! A genuine compatible C1,alpha scaled radial trace on full interior
physical cut circles. Both the value and its angular derivative are actual. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_5221acd4_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {d k R : ℝ} (hk : 0<k) (hR : 0≤R) (base : ℝ×ℝ) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (Z : Set (filledDoublingComplexEndDomain d k base))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k base)
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d k base)∈Z)
    (E : FilledC2HolderJet (filledDoublingA d) α)
local notation "T" => filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ

def filledPhysicalCircleNormalTrace : Source (AddCircle (2*Real.pi)) α :=
  R • (sourceProduct (realAngularModeSource false 1 α hα1) (T 1 (E.val 1))+
    sourceProduct (realAngularModeSource true 1 α hα1) (T 1 (E.val 2)))

def filledPhysicalCircleNormalFirstTrace : Source (AddCircle (2*Real.pi)) α :=
  filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E+
  R^2 • (-sourceProduct (realAngularModeSource true 1 α hα1)
      (sourceProduct (realAngularModeSource false 1 α hα1) (T 2 (E.val 3)))+
    sourceProduct (realAngularModeSource false 1 α hα1)
      (sourceProduct (realAngularModeSource false 1 α hα1) (T 2 (E.val 4)))-
    sourceProduct (realAngularModeSource true 1 α hα1)
      (sourceProduct (realAngularModeSource true 1 α hα1) (T 2 (E.val 4)))+
    sourceProduct (realAngularModeSource true 1 α hα1)
      (sourceProduct (realAngularModeSource false 1 α hα1) (T 2 (E.val 5))))

theorem filledPhysicalCircleNormalTrace_values (θ : AddCircle (2*Real.pi)) :
    values (filledPhysicalCircleNormalTrace hk hR base hα1 Z hcircle hZ E) θ=
      R*(circleCosine (2*Real.pi) 1 θ*values (T 1 (E.val 1)) θ+
        circleSine (2*Real.pi) 1 θ*values (T 1 (E.val 2)) θ) := by
  change R*(values (realAngularModeSource false 1 α hα1) θ*values (T 1 (E.val 1)) θ+
    values (realAngularModeSource true 1 α hα1) θ*values (T 1 (E.val 2)) θ)=_
  simp only [realAngularModeSource_values,realAngularMode,ite_true,Bool.false_eq_true,ite_false]
  rfl

theorem filledPhysicalCircleNormalFirstTrace_values (θ : AddCircle (2*Real.pi)) :
    values (filledPhysicalCircleNormalFirstTrace hk hR base hα1 Z hcircle hZ E) θ=
      R*(-circleSine (2*Real.pi) 1 θ*values (T 1 (E.val 1)) θ+
        circleCosine (2*Real.pi) 1 θ*values (T 1 (E.val 2)) θ)+
      R^2*(-circleSine (2*Real.pi) 1 θ*circleCosine (2*Real.pi) 1 θ*values (T 2 (E.val 3)) θ+
        ((circleCosine (2*Real.pi) 1 θ)^2-(circleSine (2*Real.pi) 1 θ)^2)*values (T 2 (E.val 4)) θ+
        circleSine (2*Real.pi) 1 θ*circleCosine (2*Real.pi) 1 θ*values (T 2 (E.val 5)) θ) := by
  change values (filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E) θ+
    R^2*(-(values (realAngularModeSource true 1 α hα1) θ*(values (realAngularModeSource false 1 α hα1) θ*values (T 2 (E.val 3)) θ))+
      values (realAngularModeSource false 1 α hα1) θ*(values (realAngularModeSource false 1 α hα1) θ*values (T 2 (E.val 4)) θ)-
      values (realAngularModeSource true 1 α hα1) θ*(values (realAngularModeSource true 1 α hα1) θ*values (T 2 (E.val 4)) θ)+
      values (realAngularModeSource true 1 α hα1) θ*(values (realAngularModeSource false 1 α hα1) θ*values (T 2 (E.val 5)) θ))=_
  rw [filledPhysicalCircleFirstTrace_values]
  simp only [realAngularModeSource_values,realAngularMode,ite_true,Bool.false_eq_true,ite_false]
  ring

variable (hinterior : ∀ θ : AddCircle (2*Real.pi), filledDoublingA d<
  (filledDoublingCentreCover k base (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1)
include hinterior

theorem filledPhysicalCircleNormalTrace_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => values (filledPhysicalCircleNormalTrace hk hR base hα1 Z hcircle hZ E)
      (y : AddCircle (2*Real.pi)))
      (values (filledPhysicalCircleNormalFirstTrace hk hR base hα1 Z hcircle hZ E) (x : AddCircle (2*Real.pi))) x := by
  have h1 := filledPhysicalCircleCoordinateTrace_hasDerivAt hk hR base Z hcircle hZ E hinterior 1 1 x
  have h2 := filledPhysicalCircleCoordinateTrace_hasDerivAt hk hR base Z hcircle hZ E hinterior 2 1 x
  have he := (((Real.hasDerivAt_cos x).mul h1).add ((Real.hasDerivAt_sin x).mul h2)).const_mul R
  have hf : (fun y : ℝ => values (filledPhysicalCircleNormalTrace hk hR base hα1 Z hcircle hZ E)
      (y : AddCircle (2*Real.pi)))=(fun y => R*(Real.cos y*values (T 1 (E.val 1)) (y : AddCircle (2*Real.pi))+
        Real.sin y*values (T 1 (E.val 2)) (y : AddCircle (2*Real.pi)))) := by
    funext y
    rw [filledPhysicalCircleNormalTrace_values,circleFirstSine_real,circleFirstCosine_real]
  rw [hf]
  apply he.congr_deriv
  rw [filledPhysicalCircleNormalFirstTrace_values,circleFirstSine_real,circleFirstCosine_real]
  simp [filledC2EdgeIndices]
  <;> ring

def filledPhysicalCircleNormalJet : CircleC1Jet α := by
  refine ⟨(filledPhysicalCircleNormalTrace hk hR base hα1 Z hcircle hZ E,
    filledPhysicalCircleNormalFirstTrace hk hR base hα1 Z hcircle hZ E),?_⟩
  apply (mem_circleC1JetSubmodule_iff_derivative _).mpr
  exact filledPhysicalCircleNormalTrace_hasDerivAt hk hR base hα1 Z hcircle hZ E hinterior


end
end Steklov.Realization.Analytic
