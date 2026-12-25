module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonMixedHolder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialConjugate

@[expose] public section

/-! # The actual outgoing normal trace from C²,α to C¹,α -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_6a19274d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def poissonNormalValueHolderCLM {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  (circleConjugateBoundaryHolderCLM hα0 hα1).comp (circleC2FirstHolderCLM hα1.le)

@[simp] theorem poissonNormalValueHolderCLM_values {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    values (poissonNormalValueHolderCLM hα0 hα1 f) θ =
      -halfCylinderPoissonJetRadial f (⟨0, by simp⟩, θ) := by
  rw [halfCylinderPoissonJetRadial_boundary_conjugate hα0 hα1.le f θ, neg_neg]
  rfl

theorem poissonNormalHolder_compatible {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleC2Jet α) :
    (poissonNormalValueHolderCLM hα0 hα1 f, -poissonMixedBoundaryHolderCLM hα0 hα1 f)
      ∈ circleC1JetSubmodule α := by
  apply (mem_circleC1JetSubmodule_iff_derivative _).mpr
  intro θ
  change HasDerivAt (fun x : ℝ => values (poissonNormalValueHolderCLM hα0 hα1 f)
    (x : AddCircle (2 * Real.pi))) (-values (poissonMixedBoundaryHolderCLM hα0 hα1 f)
      (θ : AddCircle (2 * Real.pi))) θ
  simpa only [poissonNormalValueHolderCLM_values, poissonMixedBoundaryHolderCLM_values, Pi.neg_apply] using!
      (hasDerivAt_halfCylinderPoissonJetRadial_boundary hα0 f θ).neg

def poissonNormalHolderLinear {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : CircleC2Jet α →ₗ[ℝ] CircleC1Jet α where
  toFun f := ⟨(poissonNormalValueHolderCLM hα0 hα1 f, -poissonMixedBoundaryHolderCLM hα0 hα1 f),
    poissonNormalHolder_compatible hα0 hα1 f⟩
  map_add' := by intro f g; apply Subtype.ext; simp only [map_add, neg_add]; rfl
  map_smul' := by
    intro c f
    apply Subtype.ext
    change (_, _) = (c • poissonNormalValueHolderCLM hα0 hα1 f, c • (-poissonMixedBoundaryHolderCLM hα0 hα1 f))
    simp only [map_smul, smul_neg]

def poissonNormalHolderConstant (α : ℝ≥0) : ℝ :=
  conjugateHolderNormConstant α * firstHolderProjectionConstant α

theorem norm_poissonNormalHolderLinear_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleC2Jet α) :
    ‖poissonNormalHolderLinear hα0 hα1 f‖ ≤ poissonNormalHolderConstant α * ‖f‖ := by
  rw [norm_circleC1Jet_eq]
  apply max_le
  · change ‖circleConjugateBoundarySource hα0 hα1 (circleC2FirstHolderSource hα1.le f)‖ ≤ _
    exact (norm_circleConjugateBoundarySource_le hα0 hα1 _).trans
      ((mul_le_mul_of_nonneg_left (norm_circleC2FirstHolderSource_le hα1.le f)
        (conjugateHolderNormConstant_nonneg hα0)).trans_eq (by unfold poissonNormalHolderConstant; ring))
  · change ‖-poissonMixedBoundaryHolderCLM hα0 hα1 f‖ ≤ _
    rw [norm_neg]
    have hb := (poissonMixedBoundaryHolderCLM hα0 hα1).le_opNorm f
    have hc := mul_le_mul_of_nonneg_right (norm_poissonMixedBoundaryHolderCLM_le hα0 hα1) (norm_nonneg f)
    apply (hb.trans hc).trans
    unfold poissonNormalHolderConstant firstHolderProjectionConstant
    have hp : 0 ≤ Real.pi ^ (1-(α : ℝ)) := by positivity
    have hk := conjugateHolderNormConstant_nonneg hα0
    nlinarith [mul_nonneg (mul_nonneg hk hp) (norm_nonneg f)]

def poissonNormalHolderCLM {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : CircleC2Jet α →L[ℝ] CircleC1Jet α :=
  (poissonNormalHolderLinear hα0 hα1).mkContinuous (poissonNormalHolderConstant α)
    (norm_poissonNormalHolderLinear_le hα0 hα1)

theorem norm_poissonNormalHolderCLM_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖poissonNormalHolderCLM hα0 hα1‖ ≤ poissonNormalHolderConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (conjugateHolderNormConstant_nonneg hα0) (firstHolderProjectionConstant_nonneg α))
  exact norm_poissonNormalHolderLinear_le hα0 hα1

@[simp] theorem poissonNormalHolderCLM_angular_values {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleC2Jet α)
    (θ : AddCircle (2 * Real.pi)) :
    values (poissonNormalHolderCLM hα0 hα1 f).val.2 θ =
      -halfCylinderPoissonJetMixed hα0 f (⟨0, by simp⟩, θ) := by
  change -values (poissonMixedBoundaryHolderCLM hα0 hα1 f) θ = _
  rw [poissonMixedBoundaryHolderCLM_values]


end Steklov.Realization.Analytic.Holder
