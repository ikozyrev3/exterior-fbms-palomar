module

public import SteklovLean.Realization.Analytic.NeckFirstTailBounds
public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-! # Uniform first-mode derivative and gauge bounds
A global bounded source with zero sech pairing yields polynomial, rather than
exponential, neck-length losses. All source assumptions remain explicit.
The concrete source correction, collar extension and angular Hölder norms are
not supplied by these scalar estimates.
-/

open scoped ContDiff

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem abs_firstField_le (σ : ℝ) : |firstField σ| ≤ 1 := by
  rw [abs_of_pos (firstField_pos σ), firstField, ← one_div]
  apply (div_le_iff₀ (Real.cosh_pos σ)).2
  simp [Real.one_le_cosh σ]

theorem abs_firstDerivative_le (σ : ℝ) : |firstDerivative σ| ≤ 1 := by
  rw [firstDerivative, abs_mul, abs_neg]
  simpa using mul_le_mul (abs_zeroField_le σ) (abs_firstField_le σ)
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem abs_firstPotentialDerivative_le {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hzero : firstPairing q = 0) (σ : ℝ) :
    |firstPotentialDerivative q σ| ≤ 2 * Q * |σ| + 2 * Q := by
  have heq : firstPotentialDerivative q σ =
      -zeroField σ * firstPotential q σ + Real.cosh σ * firstPrimitive q σ := by
    dsimp [firstPotentialDerivative, firstDerivative, firstPotential]
    ring
  have h0 := abs_firstPotential_le hQ hq hi hzero σ
  have hp := abs_firstPrimitive_le_exp_abs hQ hq hi hzero σ
  have hc := cosh_mul_exp_neg_abs_le σ
  have hm0 := mul_le_mul (abs_zeroField_le σ) h0 (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1)
  have hm1 := mul_le_mul_of_nonneg_left hp (Real.cosh_pos σ).le
  have hm2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * Q by positivity)
  rw [heq]
  have ht := abs_add_le (-zeroField σ * firstPotential q σ)
    (Real.cosh σ * firstPrimitive q σ)
  simp only [abs_mul, abs_neg, abs_of_pos (Real.cosh_pos σ)] at ht
  nlinarith

theorem abs_gaugedFirstPotential_le {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hzero : firstPairing q = 0) (g σ : ℝ) :
    |gaugedFirstPotential q g σ| ≤ 2 * Q * |σ| + |g| := by
  have ht := abs_add_le (firstPotential q σ) (g * firstField σ)
  have hm := mul_le_mul_of_nonneg_left (abs_firstField_le σ) (abs_nonneg g)
  rw [abs_mul] at ht
  dsimp [gaugedFirstPotential]
  linarith [abs_firstPotential_le hQ hq hi hzero σ]

theorem abs_deriv_gaugedFirstPotential_le {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hcont : Continuous q) (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hzero : firstPairing q = 0) (g σ : ℝ) :
    |deriv (gaugedFirstPotential q g) σ| ≤ 2 * Q * |σ| + 2 * Q + |g| := by
  rw [(hasDerivAt_gaugedFirstPotential hcont g σ).deriv]
  have ht := abs_add_le (firstPotentialDerivative q σ) (g * firstDerivative σ)
  rw [abs_mul] at ht
  have hm := mul_le_mul_of_nonneg_left (abs_firstDerivative_le σ) (abs_nonneg g)
  linarith [abs_firstPotentialDerivative_le hQ hq hi hzero σ]

theorem abs_firstJacobiCoefficient_le (σ : ℝ) : |2 * neckPotential σ - 1| ≤ 1 := by
  have h0 := neckPotential_nonneg σ
  have h1 := abs_neckPotential_le σ
  rw [abs_of_nonneg h0] at h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_second_deriv_gaugedFirstPotential_le {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hcont : Continuous q) (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hzero : firstPairing q = 0) (g σ : ℝ) :
    |deriv (deriv (gaugedFirstPotential q g)) σ| ≤ Q + 2 * Q * |σ| + |g| := by
  have heq := firstJacobi_gaugedFirstPotential hcont g σ
  unfold firstJacobi at heq
  have hd : deriv (deriv (gaugedFirstPotential q g)) σ =
      q σ - (2 * neckPotential σ - 1) * gaugedFirstPotential q g σ := by linarith
  rw [hd]
  have ht := abs_sub (q σ) ((2 * neckPotential σ - 1) * gaugedFirstPotential q g σ)
  rw [abs_mul] at ht
  have hm := mul_le_mul (abs_firstJacobiCoefficient_le σ)
    (abs_gaugedFirstPotential_le hQ hq hi hzero g σ) (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1)
  linarith [hq σ]

/-- A scalar C² sup estimate with linear length loss, hence also admissible
for the article's quadratic bound. Ordinary endpoint traces are included. -/
theorem gaugedFirstPotential_c2_bound {q : ℝ → ℝ} {Q S : ℝ} (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (hcont : Continuous q) (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hzero : firstPairing q = 0) (g : ℝ) {σ : ℝ} (hσ : σ ∈ Set.Icc (-S) S) :
    |gaugedFirstPotential q g σ| + |deriv (gaugedFirstPotential q g) σ| +
      |deriv (deriv (gaugedFirstPotential q g)) σ| ≤ 6 * (1 + S) * (Q + |g|) := by
  have h0 := abs_gaugedFirstPotential_le hQ hq hi hzero g σ
  have h1 := abs_deriv_gaugedFirstPotential_le hQ hcont hq hi hzero g σ
  have h2 := abs_second_deriv_gaugedFirstPotential_le hQ hcont hq hi hzero g σ
  have hdist := abs_le.mpr hσ
  have hm := mul_le_mul_of_nonneg_left hdist hQ
  nlinarith [mul_nonneg hS (abs_nonneg g), abs_nonneg g]

/-- Continuity of the source gives full classical C² regularity. -/
theorem contDiff_two_gaugedFirstPotential {q : ℝ → ℝ} (hq : Continuous q) (g : ℝ) :
    ContDiff ℝ 2 (gaugedFirstPotential q g) := by
  let u := gaugedFirstPotential q g
  let v := fun x => firstPotentialDerivative q x + g * firstDerivative x
  have hd : deriv u = v := funext fun x => (hasDerivAt_gaugedFirstPotential hq g x).deriv
  have hv : ∀ x, HasDerivAt v (q x + (1 - 2 * neckPotential x) * u x) x := by
    intro x
    apply ((hasDerivAt_firstPotentialDerivative hq x).add
      ((hasDerivAt_firstDerivative x).const_mul g)).congr_deriv
    dsimp [u, gaugedFirstPotential]
    ring
  have hdd : deriv v = fun x => q x + (1 - 2 * neckPotential x) * u x :=
    funext fun x => (hv x).deriv
  have hu : Continuous u := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_gaugedFirstPotential hq g x).continuousAt
  have hn : Continuous neckPotential := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_neckPotential x).continuousAt
  change ContDiff ℝ 2 u
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_gaugedFirstPotential hq g x).differentiableAt, by simp, ?_⟩
  rw [hd, contDiff_one_iff_deriv]
  refine ⟨fun x => (hv x).differentiableAt, ?_⟩
  rw [hdd]
  exact hq.add ((continuous_const.sub (continuous_const.mul hn)).mul hu)

end Steklov.Realization.Analytic.Neck
