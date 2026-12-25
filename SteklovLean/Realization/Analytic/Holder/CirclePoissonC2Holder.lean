module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonFirstJointHolder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSecondJointHolder
public import SteklovLean.Realization.Analytic.Holder.CircleValueHolderProjection

@[expose] public section

/-! # A bounded full coordinate C²,α Poisson jet with genuine derivative adapters -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_a07cc63b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Coordinates are value, radial first, angular first, radial second,
mixed second, angular second. Each has the full joint Holder norm. -/
abbrev ClosedPoissonC2HolderAmbient (α : ℝ≥0) :=
  Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α ×
  (Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α ×
  (Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α ×
  (Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α ×
  (Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α ×
   Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α))))

def poissonValueJointHolderCLM {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  (halfCylinderPoissonHolderCLM hα1).comp (circleC2ValueHolderCLM hα1.le)

theorem norm_poissonValueJointHolderCLM_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    ‖poissonValueJointHolderCLM hα1‖ ≤ poissonJointHolderConstant α * firstHolderProjectionConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (poissonJointHolderConstant_nonneg α) (firstHolderProjectionConstant_nonneg α))
  intro f
  exact (norm_halfCylinderPoissonHolderSource_le hα1 _).trans
    ((mul_le_mul_of_nonneg_left (norm_circleC2ValueHolderSource_le hα1.le f)
      (poissonJointHolderConstant_nonneg α)).trans_eq (by ring))

theorem norm_halfCylinderPoissonFirstHolderCLM_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    ‖halfCylinderPoissonFirstHolderCLM hα0 hα1‖ ≤ poissonFirstJointHolderConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold poissonFirstJointHolderConstant; exact (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _))
  exact norm_halfCylinderPoissonFirstHolderSource_le hα0 hα1

theorem norm_halfCylinderPoissonRadialHolderCLM_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    ‖halfCylinderPoissonRadialHolderCLM hα0 hα1‖ ≤ poissonRadialJointHolderConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _
  · unfold poissonRadialJointHolderConstant
    exact (show 0 ≤ 1+conjugateHolderSupConstant α by
      linarith [conjugateHolderSupConstant_nonneg hα0]).trans (le_max_right _ _)
  · exact norm_halfCylinderPoissonRadialHolderSource_le hα0 hα1

def poissonC2HolderCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] ClosedPoissonC2HolderAmbient α :=
  (poissonValueJointHolderCLM hα1).prod
    ((halfCylinderPoissonRadialHolderCLM hα0 hα1.le).prod
    ((halfCylinderPoissonFirstHolderCLM hα0 hα1.le).prod
    ((poissonSecondRadialJointHolderCLM hα1).prod
    ((poissonMixedJointHolderCLM hα0 hα1).prod (poissonSecondAngularJointHolderCLM hα1)))))

def poissonC2HolderConstant (α : ℝ≥0) : ℝ :=
  max (poissonJointHolderConstant α * firstHolderProjectionConstant α)
    (max (poissonRadialJointHolderConstant α)
    (max (poissonFirstJointHolderConstant α)
    (max (poissonJointHolderConstant α)
    (max (poissonJointHolderConstant α * conjugateHolderNormConstant α) (poissonJointHolderConstant α)))))

/-- A full coordinate Schauder estimate, uniform on the entire closed
half-cylinder and depending only on the fixed original exponent. -/
theorem norm_poissonC2HolderCLM_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖poissonC2HolderCLM hα0 hα1‖ ≤ poissonC2HolderConstant α := by
  simp only [poissonC2HolderCLM, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le_max (norm_poissonValueJointHolderCLM_le hα1)
    (max_le_max (norm_halfCylinderPoissonRadialHolderCLM_le hα0 hα1.le)
    (max_le_max (norm_halfCylinderPoissonFirstHolderCLM_le hα0 hα1.le)
    (max_le_max (norm_poissonSecondRadialJointHolderCLM_le hα1)
    (max_le_max (norm_poissonMixedJointHolderCLM_le hα0 hα1) (norm_poissonSecondAngularJointHolderCLM_le hα1)))))

/-- Exact field adapters retain the original value and all five original
derivative fields, without supplying any compatibility as an input field. -/
theorem poissonC2HolderCLM_values {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f : CircleC2Jet α) (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    let U := poissonC2HolderCLM hα0 hα1 f
    values U.1 p = halfCylinderPoisson f.val.1 p ∧
    values U.2.1 p = halfCylinderPoissonJetRadial f p ∧
    values U.2.2.1 p = halfCylinderPoisson f.val.2.1 p ∧
    values U.2.2.2.1 p = halfCylinderPoissonJetSecondRadial f p ∧
    values U.2.2.2.2.1 p = halfCylinderPoissonJetMixed hα0 f p ∧
    values U.2.2.2.2.2 p = halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2) p := by
  have he : sourceToContinuousCLM α (circleC2ValueHolderCLM hα1.le f) = f.val.1 := by ext θ; rfl
  constructor
  · change halfCylinderPoisson (sourceToContinuousCLM α (circleC2ValueHolderCLM hα1.le f)) p = _
    rw [he]
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · exact poissonMixedJointHolderCLM_values hα0 hα1 f p
  · rfl


end Steklov.Realization.Analytic.Holder
