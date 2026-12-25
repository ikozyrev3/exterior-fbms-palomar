module

public import SteklovLean.Realization.Analytic.Holder.CircleHolder
public import SteklovLean.Realization.Analytic.Holder.ProductWeight
public import SteklovLean.Realization.Analytic.NeckHighSource

@[expose] public section

/-! # Higher-source projection in the original complete Hölder carrier
The explicit continuous high source is the value of an actual bounded linear
endomorphism of AngularSource. Its norm is at most fourteen for α≤1. The
bound is uniform in S; no new source regularity or summability is assumed.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def meanAngularLift {S : ℝ} (α : ℝ≥0) : Source (Set.Icc (-S) S) α →L[ℝ] AngularSource S α :=
  productWeightCLM (Y := AddCircle (2 * Real.pi)) (fun _ => 1) continuous_const 0 (by norm_num)
    (fun _ => by norm_num) (fun x y => by simp)

def firstAngularLift {S : ℝ} (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (sine : Bool) :
    Source (Set.Icc (-S) S) α →L[ℝ] AngularSource S α :=
  if sine then productWeightCLM (circleSine (2 * Real.pi) 1) (continuous_circleSine _ _) 2 (by norm_num)
    (abs_circleSine_le_one _ 1) (unitCircleSine_holder α hα)
  else productWeightCLM (circleCosine (2 * Real.pi) 1) (continuous_circleCosine _ _) 2 (by norm_num)
    (abs_circleCosine_le_one _ 1) (unitCircleCosine_holder α hα)

theorem norm_meanAngularLift_le {S : ℝ} (α : ℝ≥0) : ‖meanAngularLift (S := S) α‖ ≤ 1 := by
  simpa only [meanAngularLift, add_zero] using norm_productWeightCLM_le (X := Set.Icc (-S) S)
    (Y := AddCircle (2 * Real.pi)) (α := α) (fun _ => 1) continuous_const 0 (by norm_num)
    (fun _ => by norm_num) (fun x y => by simp)

theorem norm_firstAngularLift_le {S : ℝ} (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (sine : Bool) :
    ‖firstAngularLift (S := S) α hα sine‖ ≤ 3 := by
  cases sine
  · simpa only [firstAngularLift, Bool.false_eq_true, ite_false, show (1 : ℝ) + 2 = 3 by norm_num] using
      norm_productWeightCLM_le (X := Set.Icc (-S) S) (circleCosine (2 * Real.pi) 1) (continuous_circleCosine _ _) 2 (by norm_num)
        (abs_circleCosine_le_one _ 1) (unitCircleCosine_holder α hα)
  · simpa only [firstAngularLift, ite_true, show (1 : ℝ) + 2 = 3 by norm_num] using
      norm_productWeightCLM_le (X := Set.Icc (-S) S) (circleSine (2 * Real.pi) 1) (continuous_circleSine _ _) 2 (by norm_num)
        (abs_circleSine_le_one _ 1) (unitCircleSine_holder α hα)

def angularHighSourceCLM {S : ℝ} (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) : AngularSource S α →L[ℝ] AngularSource S α :=
  ContinuousLinearMap.id ℝ (AngularSource S α) -
    (meanAngularLift α).comp (constantSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α) -
    (firstAngularLift α hα false).comp (cosineSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α 1) -
    (firstAngularLift α hα true).comp (sineSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α 1)

@[simp] theorem angularHighSourceCLM_apply {S : ℝ} (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (p : AngularCylinder S) :
    values (angularHighSourceCLM α hα q) p = angularHighSource q p := by
  change values q p - values (constantSourceCLM (2 * Real.pi) α q) p.1 * 1 -
      values (cosineSourceCLM (2 * Real.pi) α 1 q) p.1 * circleCosine (2 * Real.pi) 1 p.2 -
      values (sineSourceCLM (2 * Real.pi) α 1 q) p.1 * circleSine (2 * Real.pi) 1 p.2 = _
  unfold angularHighSource angularLowSource angularSourceCoefficient
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring_nf


instance angularHighSourceOperatorNorm (S : ℝ) (α : ℝ≥0) : Norm (AngularSource S α →L[ℝ] AngularSource S α) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := AngularSource S α)
    (F := AngularSource S α) (σ₁₂ := RingHom.id ℝ)

theorem norm_angularHighSourceCLM_le {S : ℝ} (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    ‖angularHighSourceCLM (S := S) α hα‖ ≤ 14 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  let a := constantSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α q
  let c := cosineSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α 1 q
  let s := sineSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α 1 q
  have ha : ‖a‖ ≤ ‖q‖ := by
    simpa only [one_mul] using (constantSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α).le_of_opNorm_le
      (norm_constantSourceCLM_le _ α) q
  have hc : ‖c‖ ≤ 2 * ‖q‖ :=
    (cosineSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α 1).le_of_opNorm_le (norm_cosineSourceCLM_le _ α 1) q
  have hs : ‖s‖ ≤ 2 * ‖q‖ :=
    (sineSourceCLM (X := Set.Icc (-S) S) (2 * Real.pi) α 1).le_of_opNorm_le (norm_sineSourceCLM_le _ α 1) q
  have hma : ‖meanAngularLift α a‖ ≤ ‖q‖ := by
    have h := (meanAngularLift (S := S) α).le_of_opNorm_le (norm_meanAngularLift_le α) a
    simp only [one_mul] at h
    exact h.trans ha
  have hcc : ‖firstAngularLift α hα false c‖ ≤ 6 * ‖q‖ := by
    have h := (firstAngularLift (S := S) α hα false).le_of_opNorm_le (norm_firstAngularLift_le α hα false) c
    nlinarith only [h, hc]
  have hss : ‖firstAngularLift α hα true s‖ ≤ 6 * ‖q‖ := by
    have h := (firstAngularLift (S := S) α hα true).le_of_opNorm_le (norm_firstAngularLift_le α hα true) s
    nlinarith only [h, hs]
  change ‖q - meanAngularLift α a - firstAngularLift α hα false c - firstAngularLift α hα true s‖ ≤ _
  have h1 := norm_sub_le q (meanAngularLift α a)
  have h2 := norm_sub_le (q - meanAngularLift α a) (firstAngularLift α hα false c)
  have h3 := norm_sub_le (q - meanAngularLift α a - firstAngularLift α hα false c) (firstAngularLift α hα true s)
  linarith only [h1, h2, h3, hma, hcc, hss]

end Steklov.Realization.Analytic.Neck
