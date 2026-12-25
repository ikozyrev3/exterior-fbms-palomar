module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonOperator

@[expose] public section

/-! # Genuine bounded linear conjugate Poisson operators on Hölder data -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_fb1ba877_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem conjugateCenteredIntegrand_add {α : ℝ≥0}
    (q q' : Source (AddCircle (2 * Real.pi)) α)
    (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (x : ℝ) :
    conjugateCenteredIntegrand (q+q') p x =
      conjugateCenteredIntegrand q p x + conjugateCenteredIntegrand q' p x := by
  change circleConjugatePoissonKernel p.1.val (x : AddCircle (2 * Real.pi)) *
    ((values q (p.2-(x : AddCircle (2 * Real.pi))) + values q' (p.2-(x : AddCircle (2 * Real.pi)))) -
      (values q p.2 + values q' p.2)) = _
  unfold conjugateCenteredIntegrand
  ring

theorem conjugateCenteredIntegrand_smul {α : ℝ≥0}
    (c : ℝ) (q : Source (AddCircle (2 * Real.pi)) α)
    (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (x : ℝ) :
    conjugateCenteredIntegrand (c • q) p x = c * conjugateCenteredIntegrand q p x := by
  change circleConjugatePoissonKernel p.1.val (x : AddCircle (2 * Real.pi)) *
    (c * values q (p.2-(x : AddCircle (2 * Real.pi))) - c * values q p.2) = _
  unfold conjugateCenteredIntegrand
  ring

theorem circleConjugatePoissonClosed_add {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q q' : Source (AddCircle (2 * Real.pi)) α) :
    circleConjugatePoissonClosed hα (q+q') = circleConjugatePoissonClosed hα q + circleConjugatePoissonClosed hα q' := by
  ext p
  change (2 * Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand (q+q') p x) =
    (2 * Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand q p x) +
    (2 * Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand q' p x)
  simp_rw [conjugateCenteredIntegrand_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_conjugateCenteredIntegrand hα q p)
    (intervalIntegrable_conjugateCenteredIntegrand hα q' p), mul_add]

theorem circleConjugatePoissonClosed_smul {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (c : ℝ) (q : Source (AddCircle (2 * Real.pi)) α) :
    circleConjugatePoissonClosed hα (c • q) = c • circleConjugatePoissonClosed hα q := by
  ext p
  change (2 * Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand (c • q) p x) =
    c * ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand q p x)
  simp_rw [conjugateCenteredIntegrand_smul]
  rw [intervalIntegral.integral_const_mul]
  ring

def circleConjugatePoissonRadiusLinear {α : ℝ≥0} (hα : 0 < (α : ℝ)) (r : Ioi (0 : ℝ)) :
    Source (AddCircle (2 * Real.pi)) α →ₗ[ℝ] C(AddCircle (2 * Real.pi), ℝ) where
  toFun q := (circleConjugatePoissonClosed hα q).curry r
  map_add' q q' := by
    ext θ
    change circleConjugatePoissonClosed hα (q+q') (r, θ) =
      circleConjugatePoissonClosed hα q (r, θ) + circleConjugatePoissonClosed hα q' (r, θ)
    rw [circleConjugatePoissonClosed_add]
    rfl
  map_smul' c q := by
    ext θ
    change circleConjugatePoissonClosed hα (c • q) (r, θ) = c * circleConjugatePoissonClosed hα q (r, θ)
    rw [circleConjugatePoissonClosed_smul]
    rfl

theorem norm_circleConjugatePoissonRadiusLinear_apply_le {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (r : Ioi (0 : ℝ)) (q : Source (AddCircle (2 * Real.pi)) α) :
    ‖circleConjugatePoissonRadiusLinear hα r q‖ ≤ conjugateHolderSupConstant α * ‖q‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (conjugateHolderSupConstant_nonneg hα) (norm_nonneg q))).mpr
  intro θ
  exact abs_circleConjugatePoissonClosed_le hα q (r, θ)

def circleConjugatePoissonRadiusCLM {α : ℝ≥0} (hα : 0 < (α : ℝ)) (r : Ioi (0 : ℝ)) :
    Source (AddCircle (2 * Real.pi)) α →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  (circleConjugatePoissonRadiusLinear hα r).mkContinuous (conjugateHolderSupConstant α)
    (norm_circleConjugatePoissonRadiusLinear_apply_le hα r)


/-- The actual boundary singular transform as a bounded linear map into
the continuous circle norm, with the same radius-uniform constant. -/
def circleConjugateBoundaryCLM {α : ℝ≥0} (hα : 0 < (α : ℝ)) :
    Source (AddCircle (2 * Real.pi)) α →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  circleConjugatePoissonRadiusCLM hα ⟨1, by norm_num⟩

@[simp] theorem circleConjugateBoundaryCLM_apply {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) :
    circleConjugateBoundaryCLM hα q = circleConjugatePoissonBoundary hα q := rfl


end Steklov.Realization.Analytic.Holder
