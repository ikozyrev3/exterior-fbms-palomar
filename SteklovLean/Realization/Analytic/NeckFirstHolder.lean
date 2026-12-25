module

public import SteklovLean.Realization.Analytic.NeckCoreLipschitz
public import SteklovLean.Realization.Analytic.NeckFirstFinite

@[expose] public section

/-! # Hölder estimate from the first-mode equation on the finite neck
The source regularity is required only on the neck, not on its continuation.
The core derivative bound and solution sup bounds are proved in preceding
modules; the equation transports them to the second-derivative seminorm.
-/

open scoped ContDiff
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

/-- The lower-order term of the first-mode Jacobi equation. -/
def firstCorrection (u : ℝ → ℝ) (t : ℝ) : ℝ := (2 * neckPotential t - 1) * u t

theorem hasDerivAt_firstCorrection {u : ℝ → ℝ} (hu : Differentiable ℝ u) (t : ℝ) :
    HasDerivAt (firstCorrection u)
      ((-4 * zeroField t * neckPotential t) * u t +
        (2 * neckPotential t - 1) * deriv u t) t := by
  apply ((((hasDerivAt_neckPotential t).const_mul 2).sub_const 1).mul
    (hu t).hasDerivAt).congr_deriv
  ring

theorem abs_deriv_firstCorrection_le {S M : ℝ} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u)
    (hbound : ∀ t : Set.Icc (-S) S, |u t| + |deriv u t| + |deriv (deriv u) t| ≤ M)
    (t : Set.Icc (-S) S) : |deriv (firstCorrection u) t| ≤ 5 * M := by
  rw [(hasDerivAt_firstCorrection hu t).deriv]
  have h0 : |u t| ≤ M := by
    linarith [hbound t, abs_nonneg (deriv u (t : ℝ)),
      abs_nonneg (deriv (deriv u) (t : ℝ))]
  have h1 : |deriv u t| ≤ M := by
    linarith [hbound t, abs_nonneg (u (t : ℝ)),
      abs_nonneg (deriv (deriv u) (t : ℝ))]
  have hp : |zeroField t| * |neckPotential t| ≤ 1 := by
    simpa using mul_le_mul (abs_zeroField_le t) (abs_neckPotential_le t)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hm0 := mul_le_mul hp h0 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hm1 := mul_le_mul (abs_firstJacobiCoefficient_le t) h1 (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1)
  have ht := abs_add_le ((-4 * zeroField t * neckPotential t) * u t)
    ((2 * neckPotential t - 1) * deriv u t)
  simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at *
  nlinarith

theorem firstCorrection_sub_le {S M : ℝ} {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hbound : ∀ t : Set.Icc (-S) S, |u t| + |deriv u t| + |deriv (deriv u) t| ≤ M)
    (x y : Set.Icc (-S) S) :
    |firstCorrection u x - firstCorrection u y| ≤ 5 * M * |(x : ℝ) - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ : t ∈ Set.Icc (-S) S) => (hasDerivAt_firstCorrection hu t).differentiableAt)
    (fun t ht => abs_deriv_firstCorrection_le hu hbound ⟨t, ht⟩)
    (convex_Icc (-S) S) y.property x.property
  simpa only [Real.norm_eq_abs] using h

/-- A global finite-neck Hölder inequality for any scalar solution of the
full-core equation. All analytic assumptions are explicit and subsequently
instantiated by the constructed solution. -/
theorem second_deriv_first_holder (χ : ForceProfileCutoff)
    {S M D H α z : ℝ} {q : Set.Icc (-S) S → ℝ} {u : ℝ → ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hH : 0 ≤ H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hu : Differentiable ℝ u)
    (hbound : ∀ t : Set.Icc (-S) S, |u t| + |deriv u t| + |deriv (deriv u) t| ≤ M)
    (hp : ∀ t, |deriv (fullCoreSource χ) t| ≤ D)
    (heq : ∀ t : Set.Icc (-S) S, firstJacobi u t - z * fullCoreSource χ t = q t)
    (hq : ∀ x y : Set.Icc (-S) S, |q x - q y| ≤ H * |(x : ℝ) - y| ^ α)
    (x y : Set.Icc (-S) S) :
    |deriv (deriv u) x - deriv (deriv u) y| ≤
      (H + |z| * D + 5 * M) * |(x : ℝ) - y| ^ α := by
  rcases le_total |(x : ℝ) - y| 1 with hnear | hfar
  · have hr := Real.self_le_rpow_of_le_one (abs_nonneg ((x : ℝ) - y)) hnear hα1
    have hx := heq x
    have hy := heq y
    have hidentity : deriv (deriv u) x - deriv (deriv u) y =
        (q x - q y) + z * (fullCoreSource χ x - fullCoreSource χ y) -
        (firstCorrection u x - firstCorrection u y) := by
      dsimp [firstJacobi, firstCorrection] at *
      linarith
    rw [hidentity]
    have ht := abs_sub ((q x - q y) + z * (fullCoreSource χ x - fullCoreSource χ y))
      (firstCorrection u x - firstCorrection u y)
    have ht' := abs_add_le (q x - q y) (z * (fullCoreSource χ x - fullCoreSource χ y))
    rw [abs_mul] at ht'
    have hcore := fullCoreSource_sub_le χ hp (x : ℝ) (y : ℝ)
    have hcor := firstCorrection_sub_le hu hbound x y
    have hm := mul_le_mul_of_nonneg_left hcore (abs_nonneg z)
    have hm' := mul_le_mul_of_nonneg_left hr (show 0 ≤ |z| * D + 5 * M by positivity)
    nlinarith [hq x y]
  · have hr := Real.one_le_rpow hfar hα0
    have hx : |deriv (deriv u) x| ≤ M := by
      linarith [hbound x, abs_nonneg (u (x : ℝ)), abs_nonneg (deriv u (x : ℝ))]
    have hy : |deriv (deriv u) y| ≤ M := by
      linarith [hbound y, abs_nonneg (u (y : ℝ)), abs_nonneg (deriv u (y : ℝ))]
    have ht := abs_sub (deriv (deriv u) (x : ℝ)) (deriv (deriv u) (y : ℝ))
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ H + |z| * D + 5 * M by positivity)
    nlinarith [mul_nonneg (abs_nonneg z) hD]

/-- Instantiate the Hölder estimate with the actual finite-neck construction;
all constants depend only on the fixed cutoff and the exposed source bounds. -/
theorem finiteFirstSolution_second_deriv_holder (χ : ForceProfileCutoff)
    {P D S Q H α : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D) (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    (hH : 0 ≤ H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp : ∀ t, |fullCoreSource χ t| ≤ P)
    (hdp : ∀ t, |deriv (fullCoreSource χ) t| ≤ D)
    {q : Set.Icc (-S) S → ℝ} (hcont : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (hq : ∀ x y : Set.Icc (-S) S, |q x - q y| ≤ H * |(x : ℝ) - y| ^ α)
    (g : ℝ) (x y : Set.Icc (-S) S) :
    |deriv (deriv (finiteFirstSolution χ hS q g)) x -
      deriv (deriv (finiteFirstSolution χ hS q g)) y| ≤
      (H + 4 * Real.pi * Q * D +
        30 * (1 + S) * ((1 + 4 * Real.pi * P) * Q + |g|)) * |(x : ℝ) - y| ^ α := by
  have hu : Differentiable ℝ (finiteFirstSolution χ hS q g) :=
    (contDiff_two_finiteFirstSolution χ hS hcont g).differentiable (by norm_num)
  have h := second_deriv_first_holder χ
    (S := S) (M := 6 * (1 + S) * ((1 + 4 * Real.pi * P) * Q + |g|))
    (D := D) (H := H) (α := α) (z := finiteFirstCoefficient χ hS q)
    (q := q) (u := finiteFirstSolution χ hS q g)
    (by positivity) hD hH hα0 hα1 hu
    (finiteFirstSolution_c2_bound χ hP hp hS hQ hcont hbound g)
    hdp (finiteFirstSolution_equation χ hS hcont g) hq x y
  have hz := mul_le_mul_of_nonneg_right
    (abs_finiteFirstCoefficient_le χ hS hQ hcont hbound) hD
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
  nlinarith

end Steklov.Realization.Analytic.Neck
