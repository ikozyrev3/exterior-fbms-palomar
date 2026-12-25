module

public import SteklovLean.Realization.Analytic.NeckFirstCoefficientOperator

@[expose] public section

/-! # Joint linearity of the first-mode source and gauge construction
Addition of left tails uses the proved weighted integrability. The nested
primitive and gauge then give linearity of the actual height formula.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

theorem firstPrimitive_add {q r : ℝ → ℝ} (hq : Continuous q) (hr : Continuous r)
    (hiq : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hir : MeasureTheory.Integrable (fun t => firstField t * r t)) (σ : ℝ) :
    firstPrimitive (fun t => q t + r t) σ = firstPrimitive q σ + firstPrimitive r σ := by
  have heq : (fun t => firstField t * (q t + r t)) =
      fun t => firstField t * q t + firstField t * r t := by funext t; ring
  have hc : Continuous firstField := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_firstField t).continuousAt
  have hqi : IntervalIntegrable (fun t => firstField t * q t) MeasureTheory.volume 0 σ :=
    (hc.mul hq).intervalIntegrable 0 σ
  have hri : IntervalIntegrable (fun t => firstField t * r t) MeasureTheory.volume 0 σ :=
    (hc.mul hr).intervalIntegrable 0 σ
  unfold firstPrimitive firstLeftTail
  rw [heq, MeasureTheory.integral_add hiq.integrableOn hir.integrableOn,
    intervalIntegral.integral_add hqi hri]
  ring

theorem firstPrimitive_const_mul (q : ℝ → ℝ) (c σ : ℝ) :
    firstPrimitive (fun t => c * q t) σ = c * firstPrimitive q σ := by
  have heq : (fun t => firstField t * (c * q t)) = fun t => c * (firstField t * q t) := by
    funext t
    ring
  unfold firstPrimitive firstLeftTail
  rw [heq, MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem firstPotential_add {q r : ℝ → ℝ} (hq : Continuous q) (hr : Continuous r)
    (hiq : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hir : MeasureTheory.Integrable (fun t => firstField t * r t)) (σ : ℝ) :
    firstPotential (fun t => q t + r t) σ = firstPotential q σ + firstPotential r σ := by
  have hcq : Continuous (fun t => Real.cosh t ^ 2 * firstPrimitive q t) :=
    (Real.continuous_cosh.pow 2).mul (continuous_iff_continuousAt.mpr
      fun t => (hasDerivAt_firstPrimitive hq t).continuousAt)
  have hcr : Continuous (fun t => Real.cosh t ^ 2 * firstPrimitive r t) :=
    (Real.continuous_cosh.pow 2).mul (continuous_iff_continuousAt.mpr
      fun t => (hasDerivAt_firstPrimitive hr t).continuousAt)
  have heq : (fun t => Real.cosh t ^ 2 * firstPrimitive (fun x => q x + r x) t) =
      fun t => Real.cosh t ^ 2 * firstPrimitive q t + Real.cosh t ^ 2 * firstPrimitive r t := by
    funext t
    rw [firstPrimitive_add hq hr hiq hir]
    ring
  unfold firstPotential firstOuterPrimitive
  rw [heq, intervalIntegral.integral_add (hcq.intervalIntegrable 0 σ) (hcr.intervalIntegrable 0 σ)]
  ring

theorem firstPotential_const_mul (q : ℝ → ℝ) (c σ : ℝ) :
    firstPotential (fun t => c * q t) σ = c * firstPotential q σ := by
  have heq : (fun t => Real.cosh t ^ 2 * firstPrimitive (fun x => c * q x) t) =
      fun t => c * (Real.cosh t ^ 2 * firstPrimitive q t) := by
    funext t
    rw [firstPrimitive_const_mul]
    ring
  unfold firstPotential firstOuterPrimitive
  rw [heq, intervalIntegral.integral_const_mul]
  ring

theorem finiteFirstSolution_add (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    {q r : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hr : Continuous r) (g h σ : ℝ) :
    finiteFirstSolution χ hS (fun t => q t + r t) (g + h) σ =
      finiteFirstSolution χ hS q g σ + finiteFirstSolution χ hS r h σ := by
  have heq : finiteFirstCorrected χ hS (fun t => q t + r t) =
      fun t => finiteFirstCorrected χ hS q t + finiteFirstCorrected χ hS r t :=
    funext (finiteFirstCorrected_add χ hS hq hr)
  unfold finiteFirstSolution gaugedFirstPotential
  rw [heq, firstPotential_add (continuous_finiteFirstCorrected χ hS hq)
    (continuous_finiteFirstCorrected χ hS hr) (integrable_firstField_finiteFirstCorrected χ hS hq)
    (integrable_firstField_finiteFirstCorrected χ hS hr)]
  ring

theorem finiteFirstSolution_const_mul (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) (c g σ : ℝ) :
    finiteFirstSolution χ hS (fun t => c * q t) (c * g) σ = c * finiteFirstSolution χ hS q g σ := by
  have heq : finiteFirstCorrected χ hS (fun t => c * q t) =
      fun t => c * finiteFirstCorrected χ hS q t := funext (finiteFirstCorrected_const_mul χ hS q c)
  unfold finiteFirstSolution gaugedFirstPotential
  rw [heq, firstPotential_const_mul]
  ring

end Steklov.Realization.Analytic.Neck
