module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SteklovLean.Realization.Analytic.NeckZeroODE

@[expose] public section

/-! # Classical scalar zero-mode solution
For a continuous source on the real cylinder, the kernel potential solves the
inhomogeneous zero-mode Jacobi equation with zero Cauchy data at the waist.
This does not supply the full Hölder or trace estimates of `lem:neckpart`.
-/

open scoped ContDiff

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem continuous_zeroField : Continuous zeroField :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_zeroField x).continuousAt

theorem continuous_sharpField : Continuous sharpField :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_sharpField x).continuousAt

/-- Separation of the kernel integral into two scalar primitives. -/
theorem zeroPotential_eq_primitives {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    zeroPotential q σ =
      sharpField σ * (∫ t in (0 : ℝ)..σ, zeroField t * q t) -
      zeroField σ * (∫ t in (0 : ℝ)..σ, sharpField t * q t) := by
  have hZ : IntervalIntegrable (fun t => zeroField t * q t) MeasureTheory.volume 0 σ :=
    (continuous_zeroField.mul hq).intervalIntegrable (0 : ℝ) σ
  have hW : IntervalIntegrable (fun t => sharpField t * q t) MeasureTheory.volume 0 σ :=
    (continuous_sharpField.mul hq).intervalIntegrable (0 : ℝ) σ
  unfold zeroPotential zeroKernel
  simp_rw [sub_mul, mul_assoc]
  rw [intervalIntegral.integral_sub (hZ.const_mul _) (hW.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Explicit derivative of the kernel potential. -/
def zeroPotentialDerivative (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  sharpDerivative σ * (∫ t in (0 : ℝ)..σ, zeroField t * q t) -
  neckPotential σ * (∫ t in (0 : ℝ)..σ, sharpField t * q t)

theorem primitive_derivative {f : ℝ → ℝ} (hf : Continuous f) (σ : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f σ) σ :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem hasDerivAt_zeroPotential {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (zeroPotential q) (zeroPotentialDerivative q σ) σ := by
  have hZ := primitive_derivative (continuous_zeroField.mul hq) σ
  have hW := primitive_derivative (continuous_sharpField.mul hq) σ
  have heq : zeroPotential q = fun x =>
      sharpField x * (∫ t in (0 : ℝ)..x, zeroField t * q t) -
      zeroField x * (∫ t in (0 : ℝ)..x, sharpField t * q t) :=
    funext (zeroPotential_eq_primitives hq)
  rw [heq]
  apply (((hasDerivAt_sharpField σ).mul hZ).sub
    ((hasDerivAt_zeroField σ).mul hW)).congr_deriv
  dsimp [zeroPotentialDerivative]
  ring

theorem hasDerivAt_zeroPotentialDerivative {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (zeroPotentialDerivative q)
      (q σ - 2 * neckPotential σ * zeroPotential q σ) σ := by
  have hZ := primitive_derivative (continuous_zeroField.mul hq) σ
  have hW := primitive_derivative (continuous_sharpField.mul hq) σ
  apply (((hasDerivAt_sharpDerivative σ).mul hZ).sub
    ((hasDerivAt_neckPotential σ).mul hW)).congr_deriv
  rw [zeroPotential_eq_primitives hq]
  have hw := zero_wronskian σ
  dsimp [zeroPotentialDerivative]
  nlinarith [congrArg (fun x : ℝ => x * q σ) hw]

/-- Classical inhomogeneous equation on the entire real coordinate line. -/
theorem zeroJacobi_zeroPotential {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    zeroJacobi (zeroPotential q) σ = q σ := by
  have hd : deriv (zeroPotential q) = zeroPotentialDerivative q :=
    funext fun x => (hasDerivAt_zeroPotential hq x).deriv
  simp only [zeroJacobi, hd, (hasDerivAt_zeroPotentialDerivative hq σ).deriv]
  ring

/-- A continuous source gives a genuinely C² classical scalar solution. -/
theorem contDiff_two_zeroPotential {q : ℝ → ℝ} (hq : Continuous q) :
    ContDiff ℝ 2 (zeroPotential q) := by
  have hd : deriv (zeroPotential q) = zeroPotentialDerivative q :=
    funext fun x => (hasDerivAt_zeroPotential hq x).deriv
  have hdd : deriv (zeroPotentialDerivative q) = fun x =>
      q x - 2 * neckPotential x * zeroPotential q x :=
    funext fun x => (hasDerivAt_zeroPotentialDerivative hq x).deriv
  have hu : Continuous (zeroPotential q) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_zeroPotential hq x).continuousAt
  have hv : Continuous neckPotential :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_neckPotential x).continuousAt
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_zeroPotential hq x).differentiableAt, by simp, ?_⟩
  rw [hd, contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_zeroPotentialDerivative hq x).differentiableAt, ?_⟩
  rw [hdd]
  exact hq.sub ((continuous_const.mul hv).mul hu)

@[simp] theorem zeroPotentialDerivative_waist (q : ℝ → ℝ) :
    zeroPotentialDerivative q 0 = 0 := by
  simp [zeroPotentialDerivative]

end Steklov.Realization.Analytic.Neck
