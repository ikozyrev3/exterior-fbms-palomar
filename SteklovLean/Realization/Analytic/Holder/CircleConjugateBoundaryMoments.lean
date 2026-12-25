module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugateMomentResponse
public import SteklovLean.Realization.Analytic.Holder.CircleConvolutionMean
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialConjugate
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! Actual boundary moments of the singular conjugate transform, derived by continuity. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_2ab0405e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem halfCylinderConjugate_slice_eq_integral {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) (t : Ici (0 : ℝ)) (ht : 0 < t.val) :
    (halfCylinderConjugate hα0 q).curry t = circleConjugatePoissonContinuous (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) (sourceToContinuousCLM α q) := by
  ext θ
  exact circleConjugatePoissonClosed_eq_integral hα0 q ⟨Real.exp (-t.val),Real.exp_pos _⟩
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) θ

theorem halfCylinderConjugate_boundary_reading {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) (L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ)
    (g : C(Ici (0 : ℝ),ℝ))
    (hg : ∀ t : Ici (0 : ℝ), 0 < t.val → L ((halfCylinderConjugate hα0 q).curry t) = g t) :
    L (circleConjugatePoissonBoundary hα0 q) = g ⟨0,by simp⟩ := by
  let f : C(Ici (0 : ℝ),ℝ) :=
    ⟨fun t => L ((halfCylinderConjugate hα0 q).curry t),L.continuous.comp (halfCylinderConjugate hα0 q).curry.continuous⟩
  have hb := continuous_halfLine_boundary_eq f g hg
  have hz : (halfCylinderConjugate hα0 q).curry ⟨0,by simp⟩ = circleConjugatePoissonBoundary hα0 q := by
    ext θ
    change circleConjugatePoissonClosed hα0 q (⟨Real.exp (-(0 : ℝ)),_⟩,θ) =
      circleConjugatePoissonClosed hα0 q (⟨1,by norm_num⟩,θ)
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      norm_num
    · rfl
  change L ((halfCylinderConjugate hα0 q).curry ⟨0,by simp⟩) = _ at hb
  rw [hz] at hb
  exact hb

theorem angularMoment_circleConjugatePoissonBoundary {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    angularMoment (2*Real.pi) (circleConjugatePoissonBoundary hα0 q) sine (n : ℤ) =
      (if sine then 1 else (-1 : ℝ))*angularMoment (2*Real.pi) (sourceToContinuousCLM α q) (!sine) (n : ℤ) := by
  let c := (if sine then 1 else (-1 : ℝ))*angularMoment (2*Real.pi) (sourceToContinuousCLM α q) (!sine) (n : ℤ)
  let g : C(Ici (0 : ℝ),ℝ) := ⟨fun t => Real.exp (-((n : ℝ)*t.val))*c,by fun_prop⟩
  have hg (t : Ici (0 : ℝ)) (ht : 0 < t.val) :
      Neck.continuousAngularMomentCLM sine (n : ℤ) ((halfCylinderConjugate hα0 q).curry t) = g t := by
    rw [halfCylinderConjugate_slice_eq_integral hα0 q t ht]
    change angularMoment (2*Real.pi) (circleConjugatePoissonContinuous _ _ (sourceToContinuousCLM α q)) sine (n : ℤ) = _
    rw [angularMoment_circleConjugatePoissonContinuous (Real.exp_pos _) _ _ sine hn,← Real.exp_nat_mul]
    have he : (n : ℝ)*(-t.val) = -((n : ℝ)*t.val) := by ring
    rw [he]
    change (if sine then 1 else (-1 : ℝ))*Real.exp (-((n : ℝ)*t.val))*_ = Real.exp (-((n : ℝ)*t.val))*c
    dsimp only [c]
    ring
  have hb := halfCylinderConjugate_boundary_reading hα0 q (Neck.continuousAngularMomentCLM sine (n : ℤ)) g hg
  change angularMoment (2*Real.pi) (circleConjugatePoissonBoundary hα0 q) sine (n : ℤ) = Real.exp (-((n : ℝ)*0))*c at hb
  simpa only [mul_zero,neg_zero,Real.exp_zero,one_mul,c] using! hb

theorem angularMoment_circleConjugatePoissonBoundary_mean {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) :
    angularMoment (2*Real.pi) (circleConjugatePoissonBoundary hα0 q) false 0 = 0 := by
  apply halfCylinderConjugate_boundary_reading hα0 q (Neck.continuousAngularMomentCLM false 0) (0 : C(Ici (0 : ℝ),ℝ))
  intro t ht
  rw [halfCylinderConjugate_slice_eq_integral hα0 q t ht]
  change angularMoment (2*Real.pi) (circleConjugatePoissonContinuous _ _ (sourceToContinuousCLM α q)) false 0 = 0
  simp only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,fourier_zero,Complex.one_re,one_mul]
  exact integral_circleConjugatePoissonContinuous _ _ _

end Steklov.Realization.Analytic.Holder
