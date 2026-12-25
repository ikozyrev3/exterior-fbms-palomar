module

public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-!
# Local Hölder estimate for the second derivative of the zero neck mode

For points at coordinate distance at most one, the Hölder constant of u″ is
bounded by the source constant plus a numerical multiple of (1+S)² sup|q|.
The source is on the actual closed finite interval; there is no assumed
elliptic estimate. Angular modes and their summation remain separate work.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

/-- The lower-order term in the scalar Jacobi equation. -/
def zeroCorrection {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) (σ : ℝ) : ℝ :=
  2 * (neckPotential σ * finiteZeroSolution hS q σ)

theorem hasDerivAt_zeroCorrection {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (zeroCorrection hS q)
      (2 * ((-2 * zeroField σ * neckPotential σ) * finiteZeroSolution hS q σ +
        neckPotential σ * zeroPotentialDerivative (extendNeckSource hS q) σ)) σ := by
  apply (((hasDerivAt_neckPotential σ).mul
    (hasDerivAt_zeroPotential (continuous_extendNeckSource hS hq) σ)).const_mul 2).congr_deriv
  dsimp [finiteZeroSolution]

theorem abs_deriv_zeroCorrection_le {S Q : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (σ : Set.Icc (-S) S) :
    |deriv (zeroCorrection hS q) σ| ≤ 6 * ((2 * S + 2) * Q * S) := by
  rw [(hasDerivAt_zeroCorrection hS hq σ).deriv]
  have h0 := abs_finiteZeroSolution_le hS hQ hbound σ
  have h1 := abs_zeroPotentialDerivative_le hS hQ σ.property
    (fun t _ => abs_extendNeckSource_le hS hbound t)
  have hZ := abs_zeroField_le (σ : ℝ)
  have hV := abs_neckPotential_le (σ : ℝ)
  have hp : |zeroField σ| * |neckPotential σ| ≤ 1 := by
    nlinarith [mul_le_mul hZ hV (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  have hm0 := mul_le_mul hp h0 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hm1 := mul_le_mul hV h1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have ht := abs_add_le
    ((-2 * zeroField σ * neckPotential σ) * finiteZeroSolution hS q σ)
    (neckPotential σ * zeroPotentialDerivative (extendNeckSource hS q) σ)
  simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at *
  nlinarith

/-- The Jacobi correction is Lipschitz with a quadratic length loss. -/
theorem zeroCorrection_sub_le {S Q : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (x y : Set.Icc (-S) S) :
    |zeroCorrection hS q x - zeroCorrection hS q y| ≤
      6 * ((2 * S + 2) * Q * S) * |(x : ℝ) - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun σ (_ : σ ∈ Set.Icc (-S) S) => (hasDerivAt_zeroCorrection hS hq σ).differentiableAt)
    (fun σ hσ => abs_deriv_zeroCorrection_le hS hQ hq hbound ⟨σ, hσ⟩)
    (convex_Icc (-S) S) y.property x.property
  simpa only [Real.norm_eq_abs] using h

/-- Explicit local Hölder inequality, with exponent and source constant exposed.
The distance restriction is the fixed-size patch used in the article's norms. -/
theorem second_deriv_holder_local {S Q H α : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    (hα : α ≤ 1) {q : Set.Icc (-S) S → ℝ} (hq : Continuous q)
    (hbound : ∀ t, |q t| ≤ Q)
    (hholder : ∀ x y : Set.Icc (-S) S, |q x - q y| ≤ H * |(x : ℝ) - y| ^ α)
    (x y : Set.Icc (-S) S) (hxy : |(x : ℝ) - y| ≤ 1) :
    |deriv (deriv (finiteZeroSolution hS q)) x -
      deriv (deriv (finiteZeroSolution hS q)) y| ≤
      (H + 6 * ((2 * S + 2) * Q * S)) * |(x : ℝ) - y| ^ α := by
  have hx : deriv (deriv (finiteZeroSolution hS q)) x + zeroCorrection hS q x = q x := by
    simpa only [zeroJacobi, zeroCorrection, mul_assoc] using finiteZeroSolution_equation hS hq x
  have hy : deriv (deriv (finiteZeroSolution hS q)) y + zeroCorrection hS q y = q y := by
    simpa only [zeroJacobi, zeroCorrection, mul_assoc] using finiteZeroSolution_equation hS hq y
  have heq : deriv (deriv (finiteZeroSolution hS q)) x -
      deriv (deriv (finiteZeroSolution hS q)) y =
      (q x - q y) - (zeroCorrection hS q x - zeroCorrection hS q y) := by linarith
  rw [heq]
  have hr : |(x : ℝ) - y| ≤ |(x : ℝ) - y| ^ α :=
    Real.self_le_rpow_of_le_one (abs_nonneg _) hxy hα
  have hl := zeroCorrection_sub_le hS hQ hq hbound x y
  have hm := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 6 * ((2 * S + 2) * Q * S) by positivity)
  have ht := abs_sub (q x - q y) (zeroCorrection hS q x - zeroCorrection hS q y)
  nlinarith [hholder x y]

/-- Global Hölder control of the second derivative, including distant pairs,
with no loss beyond the quadratic neck-length factor. -/
theorem second_deriv_holder {S Q H α : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    (hH : 0 ≤ H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (hholder : ∀ x y : Set.Icc (-S) S, |q x - q y| ≤ H * |(x : ℝ) - y| ^ α)
    (x y : Set.Icc (-S) S) :
    |deriv (deriv (finiteZeroSolution hS q)) x -
      deriv (deriv (finiteZeroSolution hS q)) y| ≤
      (H + 16 * (1 + S) ^ 2 * Q) * |(x : ℝ) - y| ^ α := by
  have hSQ : 0 ≤ S * Q := mul_nonneg hS hQ
  have hc : 6 * ((2 * S + 2) * Q * S) ≤ 16 * (1 + S) ^ 2 * Q := by
    nlinarith [mul_nonneg (sq_nonneg S) hQ]
  rcases le_total |(x : ℝ) - y| 1 with hnear | hfar
  · exact (second_deriv_holder_local hS hQ hα1 hq hbound hholder x y hnear).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
  · have hp : 1 ≤ |(x : ℝ) - y| ^ α := Real.one_le_rpow hfar hα0
    have hx := abs_second_deriv_finiteZeroSolution_le hS hQ hq hbound x
    have hy := abs_second_deriv_finiteZeroSolution_le hS hQ hq hbound y
    have ht := abs_sub (deriv (deriv (finiteZeroSolution hS q)) (x : ℝ))
      (deriv (deriv (finiteZeroSolution hS q)) (y : ℝ))
    have hb : 2 * (Q + 2 * ((2 * S + 2) * Q * S)) ≤ 16 * (1 + S) ^ 2 * Q := by
      nlinarith [mul_nonneg (sq_nonneg S) hQ]
    have hm := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ H + 16 * (1 + S) ^ 2 * Q by positivity)
    nlinarith

end Steklov.Realization.Analytic.Neck
