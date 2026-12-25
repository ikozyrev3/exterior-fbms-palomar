module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Ext
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonNormalHolder
public import SteklovLean.Realization.Analytic.Holder.CircleSecondPrimitiveUniqueness
public import SteklovLean.Realization.Analytic.Holder.CircleTraceInverseCandidate

@[expose] public section

/-! Bounded invertibility of the genuine outgoing Poisson normal operator on
mean-zero C2/C1 traces. Identification with the neck Fourier principal is a
separate exact adapter. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_66cb42a3_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem poissonNormalHolderCLM_derivative_source {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    (poissonNormalHolderCLM hα0 hα1 f).val.2=
      circleConjugateBoundaryHolderCLM hα0 hα1 f.val.2.2 := by
  change -(-(circleConjugateBoundaryHolderCLM hα0 hα1 f.val.2.2))=_
  exact neg_neg _

theorem poissonNormalHolderCLM_mem_meanZero {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    poissonNormalHolderCLM hα0 hα1 f∈circleMeanZeroC1Submodule α :=
  circleConjugateBoundaryHolderCLM_mean hα0 hα1 (circleC2FirstHolderCLM hα1.le f)

def meanZeroPoissonNormalCLM {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    CircleMeanZeroC2Jet α →L[ℝ] CircleMeanZeroC1Jet α :=
  ((poissonNormalHolderCLM hα0 hα1).comp (circleMeanZeroC2Submodule α).subtypeL).codRestrict
    (circleMeanZeroC1Submodule α) (fun f => poissonNormalHolderCLM_mem_meanZero hα0 hα1 f.val)

theorem poissonNormal_traceAbsInverseCandidate_derivative {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : CircleMeanZeroC1Jet α) :
    (poissonNormalHolderCLM hα0 hα1 (traceAbsInverseCandidateCLM hα0 hα1 g).val).val.2=g.val.val.2 := by
  let H := circleConjugateBoundaryHolderCLM hα0 hα1
  have hs := circleConjugateBoundaryHolderCLM_sq_of_mean_zero hα0 hα1 g.val.val.2
    (circleC1Jet_derivative_mean_zero g.val)
  exact (poissonNormalHolderCLM_derivative_source hα0 hα1 _).trans
    ((congrArg H (traceAbsInverseCandidateCLM_second hα0 hα1 g)).trans
      ((H.map_neg _).trans ((congrArg Neg.neg hs).trans (neg_neg _))))

theorem meanZeroPoissonNormalCLM_candidate_rightInverse {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : CircleMeanZeroC1Jet α) :
    meanZeroPoissonNormalCLM hα0 hα1 (traceAbsInverseCandidateCLM hα0 hα1 g)=g := by
  let v := poissonNormalHolderCLM hα0 hα1 (traceAbsInverseCandidateCLM hα0 hα1 g).val
  have hd := poissonNormal_traceAbsInverseCandidate_derivative hα0 hα1 g
  have hv : sourceToContinuousCLM α v.val.1=sourceToContinuousCLM α g.val.val.1 := by
    apply circle_primitive_unique_of_zero_means _ _ (sourceToContinuousCLM α g.val.val.2)
    · intro x
      exact (circleC1Jet_hasDerivAt v x).congr_deriv
        (congrArg (fun q : Source (AddCircle (2*Real.pi)) α => values q (x : AddCircle (2*Real.pi))) hd)
    · exact circleC1Jet_hasDerivAt g.val
    · exact (mem_circleMeanZeroC1Submodule_iff v).mp (poissonNormalHolderCLM_mem_meanZero hα0 hα1 _)
    · exact (mem_circleMeanZeroC1Submodule_iff g.val).mp g.property
  apply Subtype.ext
  apply circleC1Jet_ext_value
  intro θ
  exact DFunLike.congr_fun hv θ

theorem circleC2Jet_second_mean_zero {α : ℝ≥0} (f : CircleC2Jet α) :
    f.val.2.2∈circleMeanZeroSourceSubmodule α := by
  have h := angularMoment_second_coordinate_derivative f.val.1 f.val.2.1
    (sourceToContinuousCLM α f.val.2.2) (circleC2Jet_first_hasDerivAt f)
    (circleC2Jet_second_hasDerivAt f) false 0
  change angularMoment (2*Real.pi) (sourceToContinuousCLM α f.val.2.2) false 0=0
  simpa only [Int.cast_zero,zero_pow (by norm_num : (2 : ℕ)≠0),neg_zero,zero_mul] using h

theorem meanZeroPoissonNormalCLM_eq_zero_iff {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleMeanZeroC2Jet α) :
    meanZeroPoissonNormalCLM hα0 hα1 f=0 ↔ f=0 := by
  constructor
  · intro hf
    let H := circleConjugateBoundaryHolderCLM hα0 hα1
    have hz := congrArg (fun g : CircleMeanZeroC1Jet α => g.val.val.2) hf
    have he : H f.val.val.2.2=0 := (poissonNormalHolderCLM_derivative_source hα0 hα1 f.val).symm.trans hz
    have hs := circleConjugateBoundaryHolderCLM_sq_of_mean_zero hα0 hα1 f.val.val.2.2
      (circleC2Jet_second_mean_zero f.val)
    have hq : f.val.val.2.2=0 := neg_eq_zero.mp
      (hs.symm.trans ((congrArg H he).trans H.map_zero))
    exact circleMeanZeroC2_eq_zero_of_second_zero f hq
  · intro hf
    rw [hf,map_zero]

theorem traceAbsInverseCandidateCLM_poisson_leftInverse {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleMeanZeroC2Jet α) :
    traceAbsInverseCandidateCLM hα0 hα1 (meanZeroPoissonNormalCLM hα0 hα1 f)=f := by
  let N := meanZeroPoissonNormalCLM hα0 hα1
  let u := traceAbsInverseCandidateCLM hα0 hα1 (N f)
  have he : N (u-f)=0 := (N.map_sub u f).trans
    ((congrArg (fun g : CircleMeanZeroC1Jet α => g-N f)
      (meanZeroPoissonNormalCLM_candidate_rightInverse hα0 hα1 (N f))).trans (sub_self _))
  exact sub_eq_zero.mp ((meanZeroPoissonNormalCLM_eq_zero_iff hα0 hα1 (u-f)).mp he)

def meanZeroPoissonNormalEquiv {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    CircleMeanZeroC2Jet α ≃L[ℝ] CircleMeanZeroC1Jet α where
  toLinearEquiv :=
    { toLinearMap := (meanZeroPoissonNormalCLM hα0 hα1).toLinearMap
      invFun := traceAbsInverseCandidateCLM hα0 hα1
      left_inv := traceAbsInverseCandidateCLM_poisson_leftInverse hα0 hα1
      right_inv := meanZeroPoissonNormalCLM_candidate_rightInverse hα0 hα1 }
  continuous_toFun := (meanZeroPoissonNormalCLM hα0 hα1).continuous
  continuous_invFun := (traceAbsInverseCandidateCLM hα0 hα1).continuous

end Steklov.Realization.Analytic.Holder
