module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonNormalInverse
public import SteklovLean.Realization.Analytic.NeckAbsDerivativeMoments
public import SteklovLean.Realization.Analytic.NeckNonconstantDtNSpectrum

@[expose] public section

/-! Exact equality of the original |frequency| principal operator and the
genuine Poisson normal trace, using actual moments and Fourier uniqueness. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_79f13a04_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem poissonNormalHolderCLM_positive_moment {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (read : Bool) {n : ℕ} (hn : 0<n) :
    continuousAngularMomentCLM read (n : ℤ)
      (sourceToContinuousCLM α (poissonNormalHolderCLM hα0 hα1 f).val.1)=
      (n : ℝ)*angularMoment (2*Real.pi) f.val.1 read (n : ℤ) := by
  let q := circleC2FirstHolderCLM hα1.le f
  have hh := circleConjugateBoundaryHolderCLM_moment hα0 hα1 q read hn
  have he : sourceToContinuousCLM α q=f.val.2.1 := by ext θ; rfl
  rw [he] at hh
  have hd := angularMoment_first_coordinate_derivative f.val.1 f.val.2.1
    (circleC2Jet_first_hasDerivAt f) (!read) (n : ℤ)
  change angularMoment (2*Real.pi) (sourceToContinuousCLM α
    (circleConjugateBoundaryHolderCLM hα0 hα1 q)) read (n : ℤ)=_
  exact hh.trans (by
    rw [hd]
    cases read <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
      Int.cast_natCast,one_mul,neg_one_mul] <;> ring)

theorem nonconstantAbsDerivativeCLM_eq_poissonNormal_apply {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    nonconstantAbsDerivativeCLM hα0 hα1 f=poissonNormalHolderCLM hα0 hα1 f := by
  let A := nonconstantAbsDerivativeCLM hα0 hα1 f
  let N := poissonNormalHolderCLM hα0 hα1 f
  have hz : sourceToContinuousCLM α A.val.1-sourceToContinuousCLM α N.val.1=0 := by
    apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
    intro read n
    change continuousAngularMomentCLM read (n : ℤ)
      (sourceToContinuousCLM α A.val.1-sourceToContinuousCLM α N.val.1)=0
    rw [map_sub]
    cases n with
    | zero =>
      simp only [Nat.cast_zero]
      cases read
      · have hA : circleC1MeanCLM α A=0 := nonconstantAbsDerivativeCLM_mem_meanZero hα0 hα1 f
        have hN : circleC1MeanCLM α N=0 := poissonNormalHolderCLM_mem_meanZero hα0 hα1 f
        exact sub_eq_zero.mpr (hA.trans hN.symm)
      · change angularMoment (2*Real.pi) (sourceToContinuousCLM α A.val.1) true 0-
          angularMoment (2*Real.pi) (sourceToContinuousCLM α N.val.1) true 0=0
        simp only [angularMoment,realAngularMode,ite_true,circleSine,fourier_zero,Complex.one_im,
          zero_mul,MeasureTheory.integral_zero,sub_self]
    | succ n =>
      exact sub_eq_zero.mpr
        ((nonconstantAbsDerivativeCLM_positive_moment hα0 hα1 f read (Nat.succ_pos n)).trans
          (poissonNormalHolderCLM_positive_moment hα0 hα1 f read (Nat.succ_pos n)).symm)
  apply circleC1Jet_ext_value
  intro θ
  have h := DFunLike.congr_fun (sub_eq_zero.mp hz) θ
  exact h


end Steklov.Realization.Analytic.Neck
