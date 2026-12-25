module

public import SteklovLean.Realization.Analytic.FilledPhysicalCircleDerivatives

@[expose] public section

/-! Genuine compatible C2,alpha value trace on a full interior physical
cut circle. Both angular derivative identities are proved from chain rules. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_a3cfaa2a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {d k R : ℝ} (hk : 0<k) (hR : 0≤R) (base : ℝ×ℝ) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (Z : Set (filledDoublingComplexEndDomain d k base))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k base)
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d k base)∈Z)
    (E : FilledC2HolderJet (filledDoublingA d) α)
local notation "T" => filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ

def filledPhysicalCircleFirstTrace : Source (AddCircle (2*Real.pi)) α :=
  R • (-sourceProduct (realAngularModeSource true 1 α hα1) (T 1 (E.val 1))+
    sourceProduct (realAngularModeSource false 1 α hα1) (T 1 (E.val 2)))

def filledPhysicalCircleSecondTrace : Source (AddCircle (2*Real.pi)) α :=
  R • (-sourceProduct (realAngularModeSource false 1 α hα1) (T 1 (E.val 1))-
    sourceProduct (realAngularModeSource true 1 α hα1) (T 1 (E.val 2)))+
  R^2 • (sourceProduct (realAngularModeSource true 1 α hα1)
      (sourceProduct (realAngularModeSource true 1 α hα1) (T 2 (E.val 3)))-
    (2 : ℝ) • sourceProduct (realAngularModeSource true 1 α hα1)
      (sourceProduct (realAngularModeSource false 1 α hα1) (T 2 (E.val 4)))+
    sourceProduct (realAngularModeSource false 1 α hα1)
      (sourceProduct (realAngularModeSource false 1 α hα1) (T 2 (E.val 5))))

theorem filledPhysicalCircleFirstTrace_values (θ : AddCircle (2*Real.pi)) :
    values (filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E) θ=
      R*(-circleSine (2*Real.pi) 1 θ*values (T 1 (E.val 1)) θ+
        circleCosine (2*Real.pi) 1 θ*values (T 1 (E.val 2)) θ) := by
  change R*(-(values (realAngularModeSource true 1 α hα1) θ*values (T 1 (E.val 1)) θ)+
    values (realAngularModeSource false 1 α hα1) θ*values (T 1 (E.val 2)) θ)=_
  simp only [realAngularModeSource_values,realAngularMode,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem filledPhysicalCircleSecondTrace_values (θ : AddCircle (2*Real.pi)) :
    values (filledPhysicalCircleSecondTrace hk hR base hα1 Z hcircle hZ E) θ=
      R*(-circleCosine (2*Real.pi) 1 θ*values (T 1 (E.val 1)) θ-
        circleSine (2*Real.pi) 1 θ*values (T 1 (E.val 2)) θ)+
      R^2*((circleSine (2*Real.pi) 1 θ)^2*values (T 2 (E.val 3)) θ-
        2*circleSine (2*Real.pi) 1 θ*circleCosine (2*Real.pi) 1 θ*values (T 2 (E.val 4)) θ+
        (circleCosine (2*Real.pi) 1 θ)^2*values (T 2 (E.val 5)) θ) := by
  change R*(-(values (realAngularModeSource false 1 α hα1) θ*values (T 1 (E.val 1)) θ)-
    values (realAngularModeSource true 1 α hα1) θ*values (T 1 (E.val 2)) θ)+
    R^2*(values (realAngularModeSource true 1 α hα1) θ*(values (realAngularModeSource true 1 α hα1) θ*values (T 2 (E.val 3)) θ)-
      2*(values (realAngularModeSource true 1 α hα1) θ*(values (realAngularModeSource false 1 α hα1) θ*values (T 2 (E.val 4)) θ))+
      values (realAngularModeSource false 1 α hα1) θ*(values (realAngularModeSource false 1 α hα1) θ*values (T 2 (E.val 5)) θ))=_
  simp only [realAngularModeSource_values,realAngularMode,ite_true,Bool.false_eq_true,ite_false]
  ring

variable (hinterior : ∀ θ : AddCircle (2*Real.pi), filledDoublingA d<
  (filledDoublingCentreCover k base (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1)

include hinterior

theorem filledPhysicalCircleValue_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => values (T 0 (E.val 0)) (y : AddCircle (2*Real.pi)))
      (values (filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E) (x : AddCircle (2*Real.pi))) x := by
  have he := filledPhysicalCircleCoordinateTrace_hasDerivAt hk hR base Z hcircle hZ E hinterior 0 0 x
  apply he.congr_deriv
  rw [filledPhysicalCircleFirstTrace_values,circleFirstSine_real,circleFirstCosine_real]
  rfl

theorem filledPhysicalCircleFirstTrace_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => values (filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E)
      (y : AddCircle (2*Real.pi)))
      (values (filledPhysicalCircleSecondTrace hk hR base hα1 Z hcircle hZ E) (x : AddCircle (2*Real.pi))) x := by
  have h1 := filledPhysicalCircleCoordinateTrace_hasDerivAt hk hR base Z hcircle hZ E hinterior 1 1 x
  have h2 := filledPhysicalCircleCoordinateTrace_hasDerivAt hk hR base Z hcircle hZ E hinterior 2 1 x
  have he := (((Real.hasDerivAt_sin x).neg.mul h1).add ((Real.hasDerivAt_cos x).mul h2)).const_mul R
  have hf : (fun y : ℝ => values (filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E)
      (y : AddCircle (2*Real.pi)))=(fun y => R*(-Real.sin y*values (T 1 (E.val 1)) (y : AddCircle (2*Real.pi))+
        Real.cos y*values (T 1 (E.val 2)) (y : AddCircle (2*Real.pi)))) := by
    funext y
    rw [filledPhysicalCircleFirstTrace_values,circleFirstSine_real,circleFirstCosine_real]
  rw [hf]
  apply he.congr_deriv
  rw [filledPhysicalCircleSecondTrace_values,circleFirstSine_real,circleFirstCosine_real]
  simp [filledC2EdgeIndices]
  <;> ring

def filledPhysicalCircleValueJet : CircleC2Jet α :=
  circleC2JetOfFunctions (sourceToContinuousCLM α (T 0 (E.val 0)))
    (sourceToContinuousCLM α (filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E))
    (filledPhysicalCircleSecondTrace hk hR base hα1 Z hcircle hZ E)
    (filledPhysicalCircleValue_hasDerivAt hk hR base hα1 Z hcircle hZ E hinterior)
    (filledPhysicalCircleFirstTrace_hasDerivAt hk hR base hα1 Z hcircle hZ E hinterior)


end
end Steklov.Realization.Analytic
