module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugateBoundaryHolderCLM
public import SteklovLean.Realization.Analytic.Holder.CircleConjugateBoundaryMoments
public import SteklovLean.Realization.Analytic.Holder.CircleMomentExt

@[expose] public section

/-! The genuine Holder conjugate transform squares to minus the identity on
actual zero-mean data. This is an input for the trace multiplier inverse,
not an assumed isomorphism of C2 and C1 trace spaces. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_aee4d02a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem circleConjugateBoundaryHolderCLM_moment {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source (AddCircle (2*Real.pi)) α) (sine : Bool) {n : ℕ} (hn : 0<n) :
    angularMoment (2*Real.pi) (sourceToContinuousCLM α (circleConjugateBoundaryHolderCLM hα0 hα1 q)) sine (n : ℤ)=
      (if sine then 1 else (-1 : ℝ))*
        angularMoment (2*Real.pi) (sourceToContinuousCLM α q) (!sine) (n : ℤ) := by
  rw [circleConjugateBoundaryHolderCLM_toContinuous]
  exact angularMoment_circleConjugatePoissonBoundary hα0 q sine hn

theorem circleConjugateBoundaryHolderCLM_mean {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source (AddCircle (2*Real.pi)) α) :
    angularMoment (2*Real.pi) (sourceToContinuousCLM α (circleConjugateBoundaryHolderCLM hα0 hα1 q)) false 0=0 := by
  rw [circleConjugateBoundaryHolderCLM_toContinuous]
  exact angularMoment_circleConjugatePoissonBoundary_mean hα0 q

theorem circleConjugateBoundaryHolderCLM_sq_of_mean_zero {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source (AddCircle (2*Real.pi)) α)
    (hq : angularMoment (2*Real.pi) (sourceToContinuousCLM α q) false 0=0) :
    circleConjugateBoundaryHolderCLM hα0 hα1 (circleConjugateBoundaryHolderCLM hα0 hα1 q) = -q := by
  let H := circleConjugateBoundaryHolderCLM hα0 hα1
  have hz : sourceToContinuousCLM α (H (H q)+q)=0 := by
    apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
    intro sine n
    change Neck.continuousAngularMomentCLM sine (n : ℤ)
      (sourceToContinuousCLM α (H (H q)+q))=0
    rw [map_add,map_add]
    change angularMoment (2*Real.pi) (sourceToContinuousCLM α (H (H q))) sine (n : ℤ)+
      angularMoment (2*Real.pi) (sourceToContinuousCLM α q) sine (n : ℤ)=0
    cases n with
    | zero =>
      simp only [Nat.cast_zero]
      cases sine
      · rw [circleConjugateBoundaryHolderCLM_mean hα0 hα1 (H q),hq]
        ring
      · simp only [angularMoment,realAngularMode,ite_true,circleSine,
          fourier_zero,Complex.one_im,zero_mul,MeasureTheory.integral_zero,add_zero]
    | succ n =>
      rw [circleConjugateBoundaryHolderCLM_moment hα0 hα1 (H q) sine (Nat.succ_pos n),
        circleConjugateBoundaryHolderCLM_moment hα0 hα1 q (!sine) (Nat.succ_pos n)]
      cases sine <;> simp
  apply source_ext
  intro θ
  have he := congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F θ) hz
  change values (H (H q)) θ+values q θ=0 at he
  change values (H (H q)) θ= -values q θ
  linarith only [he]

end Steklov.Realization.Analytic.Holder
