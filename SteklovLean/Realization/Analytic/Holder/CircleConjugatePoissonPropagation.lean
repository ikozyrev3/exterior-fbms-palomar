module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugateBoundaryHolderCLM
public import SteklovLean.Realization.Analytic.Holder.CircleConjugateBoundaryMoments
public import SteklovLean.Realization.Analytic.Holder.CircleMomentExt
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularMoments
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonJointHolder

@[expose] public section

/-! Genuine Poisson propagation and full joint Holder norm of arbitrary conjugate boundary data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_03a89819_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circlePoissonFamily_conjugateBoundary {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    circlePoissonFamily r (circleConjugatePoissonBoundary hα0 q) =
      circleConjugatePoissonContinuous hr0.le hr1 (sourceToContinuousCLM α q) := by
  apply sub_eq_zero.mp
  apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
  intro sine n
  change Neck.continuousAngularMomentCLM sine (n : ℤ) (_-_) = 0
  rw [map_sub]
  change angularMoment (2*Real.pi) (circlePoissonFamily r (circleConjugatePoissonBoundary hα0 q)) sine (n : ℤ)-
    angularMoment (2*Real.pi) (circleConjugatePoissonContinuous hr0.le hr1 (sourceToContinuousCLM α q)) sine (n : ℤ) = 0
  rw [angularMoment_circlePoissonFamily hr0.le hr1]
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,pow_zero,one_mul]
    cases sine
    · rw [angularMoment_circleConjugatePoissonBoundary_mean]
      have hz : angularMoment (2*Real.pi) (circleConjugatePoissonContinuous hr0.le hr1 (sourceToContinuousCLM α q)) false 0 = 0 := by
        simp only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,fourier_zero,Complex.one_re,one_mul]
        exact integral_circleConjugatePoissonContinuous _ _ _
      rw [hz,sub_self]
    · simp [angularMoment,realAngularMode,circleSine]
  · rw [angularMoment_circleConjugatePoissonBoundary hα0 q sine (Nat.pos_of_ne_zero hn),
      angularMoment_circleConjugatePoissonContinuous hr0 hr1 _ sine (Nat.pos_of_ne_zero hn)]
    ring

theorem halfCylinderConjugate_boundary {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) :
    (halfCylinderConjugate hα0 q).curry ⟨0,by simp⟩ = circleConjugatePoissonBoundary hα0 q := by
  ext θ
  change circleConjugatePoissonClosed hα0 q (⟨Real.exp (-(0 : ℝ)),_⟩,θ) =
    circleConjugatePoissonClosed hα0 q (⟨1,by norm_num⟩,θ)
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    norm_num
  · rfl

theorem halfCylinderConjugate_eq_poisson {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) :
    halfCylinderPoisson (circleConjugatePoissonBoundary hα0 q) = halfCylinderConjugate hα0 q := by
  ext p
  rcases p with ⟨t,θ⟩
  by_cases ht : t.val=0
  · have ht' : t = ⟨0,by simp⟩ := Subtype.ext ht
    rw [ht',halfCylinderPoisson_boundary]
    exact (congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F θ) (halfCylinderConjugate_boundary hα0 q)).symm
  · have htpos : 0 < t.val := lt_of_le_of_ne t.property (Ne.symm ht)
    have h := congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F θ)
      (circlePoissonFamily_conjugateBoundary hα0 q (Real.exp_pos (-t.val)) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos htpos)))
    have he := congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F θ) (halfCylinderConjugate_slice_eq_integral hα0 q t htpos)
    exact h.trans he.symm

def halfCylinderConjugateHolderCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    Source (AddCircle (2*Real.pi)) α →L[ℝ] Source (Ici (0 : ℝ) × AddCircle (2*Real.pi)) α :=
  (halfCylinderPoissonHolderCLM hα1).comp (circleConjugateBoundaryHolderCLM hα0 hα1)

theorem halfCylinderConjugateHolderCLM_values {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2*Real.pi)) α) (p : Ici (0 : ℝ) × AddCircle (2*Real.pi)) :
    values (halfCylinderConjugateHolderCLM hα0 hα1 q) p = halfCylinderConjugate hα0 q p := by
  have he : sourceToContinuousCLM α (circleConjugateBoundarySource hα0 hα1 q) = circleConjugatePoissonBoundary hα0 q := by
    ext θ
    rfl
  change halfCylinderPoisson (sourceToContinuousCLM α (circleConjugateBoundarySource hα0 hα1 q)) p = _
  rw [he,halfCylinderConjugate_eq_poisson]

theorem norm_halfCylinderConjugateHolderCLM_apply_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2*Real.pi)) α) :
    ‖halfCylinderConjugateHolderCLM hα0 hα1 q‖ ≤ (poissonJointHolderConstant α*conjugateHolderNormConstant α)*‖q‖ := by
  calc
    _ ≤ poissonJointHolderConstant α*‖circleConjugateBoundarySource hα0 hα1 q‖ := norm_halfCylinderPoissonHolderSource_le hα1 _
    _ ≤ poissonJointHolderConstant α*(conjugateHolderNormConstant α*‖q‖) :=
      mul_le_mul_of_nonneg_left (norm_circleConjugateBoundarySource_le hα0 hα1 q) (poissonJointHolderConstant_nonneg α)
    _ = _ := by ring


end Steklov.Realization.Analytic.Holder
