module

public import SteklovLean.Realization.Analytic.NeckDirichletErrorOperator
public import SteklovLean.Realization.Analytic.NeckHomogeneousBoundaryDifferentiation
public import SteklovLean.Realization.Analytic.NeckHomogeneousBoundarySeries

@[expose] public section

/-! # Actual outgoing normal trace of the higher reconstructed height
The trace uses the genuine one-sided radial derivative. The principal part
here is the explicit convergent |frequency| series on the quotient circle;
its full Hölder operator theory is a separate obligation.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def homogeneousHigherRadialSumAll (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) : C(AngularCylinder S, ℝ) :=
  homogeneousHigherRadialSum S f g false + homogeneousHigherRadialSum S f g true

def higherOutgoingNormalTrace {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (f g : CircleC2Jet α)
    (right : Bool) : C(AddCircle (2 * Real.pi), ℝ) :=
  (if right then (1 : ℝ) else -1) • continuousCylinderBoundaryCLM hS right (homogeneousHigherRadialSumAll S f g)

theorem hasDerivWithinAt_homogeneousHigherSumAll_endpoint {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α)
    (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt
      (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherSumAll S f g) x θ)
      (homogeneousHigherRadialSumAll S f g (cylinderEndpoint (show 0 < S by linarith) right, θ))
      (Set.Icc (-S) S) (if right then S else -S) := by
  cases right
  · have h := (hasDerivWithinAt_homogeneousHigherSum_left hS hα0 hα f g false θ).add
      (hasDerivWithinAt_homogeneousHigherSum_left hS hα0 hα f g true θ)
    convert! h using 1
    simp only [homogeneousHigherRadialSumAll, ContinuousMap.add_apply, continuedCylinderMap,
      cylinderEndpoint, Bool.false_eq_true, ite_false, Set.projIcc_of_mem _ (show -S ∈ Set.Icc (-S) S from ⟨le_rfl, by linarith⟩)]
  · have h := (hasDerivWithinAt_homogeneousHigherSum_right hS hα0 hα f g false θ).add
      (hasDerivWithinAt_homogeneousHigherSum_right hS hα0 hα f g true θ)
    convert! h using 1
    simp only [homogeneousHigherRadialSumAll, ContinuousMap.add_apply, continuedCylinderMap,
      cylinderEndpoint, ite_true, Set.projIcc_of_mem _ (show S ∈ Set.Icc (-S) S from ⟨by linarith, le_rfl⟩)]


def higherPrincipalBoundaryFamily {α : ℝ≥0} (f : CircleC2Jet α) (sine : Bool)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * circleC2RealCoefficient f sine (k + 2) *
    realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) θ

theorem summable_higherPrincipalBoundary_terms {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * circleC2RealCoefficient f sine (k + 2) *
      realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) θ) := by
  apply Summable.of_norm_bounded (summable_circleC2RealCoefficient_first_moment hα0 hα f sine)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ ((k + 2 : ℕ) : ℝ) by positivity)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _)
    (mul_nonneg (show 0 ≤ ((k + 2 : ℕ) : ℝ) by positivity) (abs_nonneg _))

theorem higherDirichletErrorC1Term_value {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine right : Bool) (k : ℕ) (θ : AddCircle (2 * Real.pi)) :
    values (higherDirichletErrorC1Term S f.val.1 g.val.1 sine right α hα k).1 θ =
      (if right then (1 : ℝ) else -1) *
        homogeneousHigherRadialTerm S f g sine k (cylinderEndpoint hS right, θ) -
      ((k + 2 : ℕ) : ℝ) * circleC2RealCoefficient (if right then g else f) sine (k + 2) *
        realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) θ := by
  unfold higherDirichletErrorC1Term
  rw [finiteDirichletErrorC1Jet_values]
  simp only [finiteDirichletRadial, Finset.sum_singleton]
  cases right <;> rfl

theorem homogeneousHigherRadialSum_endpoint_error {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α)
    (sine right : Bool) (θ : AddCircle (2 * Real.pi)) :
    (if right then (1 : ℝ) else -1) *
        homogeneousHigherRadialSum S f g sine (cylinderEndpoint (show 0 < S by linarith) right, θ) -
      higherPrincipalBoundaryFamily (if right then g else f) sine θ =
      values (higherDirichletErrorC1Sum S f.val.1 g.val.1 sine right α hα).1 θ := by
  have hS0 : 0 < S := by linarith
  let p : AngularCylinder S := (cylinderEndpoint hS0 right, θ)
  have hr := (ContinuousMap.evalCLM ℝ p).hasSum (hasSum_homogeneousHigherRadialTerm hS hα0 hα f g sine)
  change HasSum (fun k => homogeneousHigherRadialTerm S f g sine k p)
    (homogeneousHigherRadialSum S f g sine p) at hr
  have hp := summable_higherPrincipalBoundary_terms hα0 hα (if right then g else f) sine θ
  have he : values (higherDirichletErrorC1Sum S f.val.1 g.val.1 sine right α hα).1 θ =
      ∑' k, values (higherDirichletErrorC1Term S f.val.1 g.val.1 sine right α hα k).1 θ :=
    (circleHolderPairEvalCLM α false θ).map_tsum (summable_higherDirichletErrorC1Term_jets hS α hα f g sine right)
  rw [he]
  simp_rw [higherDirichletErrorC1Term_value hS0 hα]
  rw [(hr.summable.mul_left (if right then (1 : ℝ) else -1)).tsum_sub hp,
    hr.summable.tsum_mul_left, hr.tsum_eq]
  rfl

theorem higherOutgoingNormalTrace_error_eq_operator {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α)
    (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    higherOutgoingNormalTrace (show 0 < S by linarith) f g right θ -
      (higherPrincipalBoundaryFamily (if right then g else f) false θ +
        higherPrincipalBoundaryFamily (if right then g else f) true θ) =
      values (higherDirichletErrorCLM hS α hα right (f, g)).val.1 θ := by
  have hf := homogeneousHigherRadialSum_endpoint_error hS hα0 hα f g false right θ
  have hg := homogeneousHigherRadialSum_endpoint_error hS hα0 hα f g true right θ
  change (if right then (1 : ℝ) else -1) *
      (homogeneousHigherRadialSum S f g false (cylinderEndpoint (show 0 < S by linarith) right, θ) +
        homogeneousHigherRadialSum S f g true (cylinderEndpoint (show 0 < S by linarith) right, θ)) -
      (higherPrincipalBoundaryFamily (if right then g else f) false θ +
        higherPrincipalBoundaryFamily (if right then g else f) true θ) =
      values (higherDirichletErrorC1Sum S f.val.1 g.val.1 false right α hα).1 θ +
        values (higherDirichletErrorC1Sum S f.val.1 g.val.1 true right α hα).1 θ
  linarith


end Steklov.Realization.Analytic.Neck
