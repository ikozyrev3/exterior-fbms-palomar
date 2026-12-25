module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherHessianSources
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonNormalInverse
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonWeightedSource

@[expose] public section

/-! All actual second Poisson fields are exponentially weighted joint
Holder Sources; the cancellation of each boundary datum is proved. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Neck
local instance localInstance_0769c500_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem integral_circleC2Jet_second_zero {α : ℝ≥0} (J : CircleC2Jet α) :
    (∫ θ, values J.val.2.2 θ ∂AddCircle.haarAddCircle)=0 := by
  have h := circleC2Jet_second_mean_zero J
  change angularMoment (2*Real.pi) (values J.val.2.2) false 0=0 at h
  simpa only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,
    fourier_zero,Complex.one_re,one_mul] using! h

theorem integral_poissonMixedBoundary_zero {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (J : CircleC2Jet α) :
    (∫ θ, values (poissonMixedBoundaryHolderCLM hα hα1 J) θ ∂AddCircle.haarAddCircle)=0 := by
  change (∫ θ, -circleConjugatePoissonBoundary hα J.val.2.2 θ ∂AddCircle.haarAddCircle)=0
  rw [integral_neg]
  have h := angularMoment_circleConjugatePoissonBoundary_mean hα J.val.2.2
  simp only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,
    fourier_zero,Complex.one_re,one_mul] at h
  rw [h,neg_zero]

section
variable {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {δ : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (J : CircleC2Jet α)

def weightedPoissonSecondAngularSource : Source (FilledCylinder 0) α :=
  nonexpandingSourcePullback (filledCylinderInclusion 0) (lipschitzWith_filledCylinderInclusion 0)
    (weightedPoissonJointSource hα1 hδ hδ1 J.val.2.2 (integral_circleC2Jet_second_zero J))

def weightedPoissonSecondRadialSource : Source (FilledCylinder 0) α :=
  -weightedPoissonSecondAngularSource hα1 hδ hδ1 J

def weightedPoissonMixedSource : Source (FilledCylinder 0) α :=
  nonexpandingSourcePullback (filledCylinderInclusion 0) (lipschitzWith_filledCylinderInclusion 0)
    (weightedPoissonJointSource hα1 hδ hδ1 (poissonMixedBoundaryHolderCLM hα hα1 J)
      (integral_poissonMixedBoundary_zero hα hα1 J))

theorem weightedPoissonSecondAngularSource_values (p : FilledCylinder 0) :
    values (weightedPoissonSecondAngularSource hα1 hδ hδ1 J) p=
      Real.exp (δ*p.1.val)*halfCylinderPoisson (sourceToContinuousCLM α J.val.2.2) p := by
  rw [weightedPoissonSecondAngularSource,nonexpandingSourcePullback_values,weightedPoissonJointSource_values]
  have he : filledCylinderRetraction 0 (filledCylinderInclusion 0 p)=p := by
    rcases p with ⟨t,θ⟩
    apply Prod.ext
    · apply Subtype.ext
      exact max_eq_right t.property
    · rfl
  rw [he]
  rfl

theorem weightedPoissonSecondRadialSource_values (p : FilledCylinder 0) :
    values (weightedPoissonSecondRadialSource hα1 hδ hδ1 J) p=
      Real.exp (δ*p.1.val)*halfCylinderPoissonJetSecondRadial J p := by
  change -values (weightedPoissonSecondAngularSource hα1 hδ hδ1 J) p=_
  rw [weightedPoissonSecondAngularSource_values]
  change -(_ * _) = _ * (-_)
  ring

theorem weightedPoissonMixedSource_values (p : FilledCylinder 0) :
    values (weightedPoissonMixedSource hα hα1 hδ hδ1 J) p=
      Real.exp (δ*p.1.val)*halfCylinderPoissonJetMixed hα J p := by
  rw [weightedPoissonMixedSource,nonexpandingSourcePullback_values,weightedPoissonJointSource_values]
  have he : filledCylinderRetraction 0 (filledCylinderInclusion 0 p)=p := by
    rcases p with ⟨t,θ⟩
    apply Prod.ext
    · apply Subtype.ext
      exact max_eq_right t.property
    · rfl
  rw [he]
  change Real.exp (δ*p.1.val)*values (poissonMixedJointHolderCLM hα hα1 J) p=_
  rw [poissonMixedJointHolderCLM_values]

theorem norm_weightedPoissonSecondAngularSource_le :
    ‖weightedPoissonSecondAngularSource hα1 hδ hδ1 J‖≤weightedPoissonJointConstant α*‖J‖ := by
  apply (norm_nonexpandingSourcePullback_le _ _ _).trans
  exact (norm_weightedPoissonJointSource_le hα1 hδ hδ1 _ _).trans
    (mul_le_mul_of_nonneg_left (circleC2Jet_second_norm_le J) (weightedPoissonJointConstant_nonneg α))

theorem norm_weightedPoissonSecondRadialSource_le :
    ‖weightedPoissonSecondRadialSource hα1 hδ hδ1 J‖≤weightedPoissonJointConstant α*‖J‖ := by
  rw [weightedPoissonSecondRadialSource,norm_neg]
  exact norm_weightedPoissonSecondAngularSource_le hα1 hδ hδ1 J

theorem norm_weightedPoissonMixedSource_le :
    ‖weightedPoissonMixedSource hα hα1 hδ hδ1 J‖≤
      (weightedPoissonJointConstant α*conjugateHolderNormConstant α)*‖J‖ := by
  apply (norm_nonexpandingSourcePullback_le _ _ _).trans
  apply (norm_weightedPoissonJointSource_le hα1 hδ hδ1 _ _).trans
  have hn := ((poissonMixedBoundaryHolderCLM hα hα1).le_opNorm J).trans
    (mul_le_mul_of_nonneg_right (norm_poissonMixedBoundaryHolderCLM_le hα hα1) (norm_nonneg J))
  exact (mul_le_mul_of_nonneg_left hn (weightedPoissonJointConstant_nonneg α)).trans_eq (by ring)
end
end Steklov.Realization.Analytic.Holder
