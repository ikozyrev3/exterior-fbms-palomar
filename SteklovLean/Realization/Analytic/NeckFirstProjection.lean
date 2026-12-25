module

public import SteklovLean.Realization.Analytic.NeckFirstODE

@[expose] public section

/-!
# First-mode source correction

The precise scalar projection step in the proof of lem:neckpart, lines
1640–1642. The measure is Lebesgue measure on ℝ and the weight is sech σ.
Integrability and nonvanishing of the source pairing are explicit. Establishing
these for the article's collar extension and normalized core sources remains
an obligation; this module does not assume a bounded inverse.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

/-- Pairing against the decaying first-mode Jacobi field. -/
def firstPairing (q : ℝ → ℝ) : ℝ := ∫ σ : ℝ, firstField σ * q σ

/-- The source coefficient with the sign used in the article. -/
def firstSourceCoefficient (q p : ℝ → ℝ) : ℝ := -firstPairing q / firstPairing p

/-- q′ in the proof; thus L u = q′ means L u − z p = q. -/
def correctedFirstSource (q p : ℝ → ℝ) (σ : ℝ) : ℝ :=
  q σ + firstSourceCoefficient q p * p σ

theorem integrable_correctedFirstSource {q p : ℝ → ℝ}
    (hq : MeasureTheory.Integrable (fun σ => firstField σ * q σ))
    (hp : MeasureTheory.Integrable (fun σ => firstField σ * p σ)) :
    MeasureTheory.Integrable (fun σ => firstField σ * correctedFirstSource q p σ) := by
  have h := hq.add (hp.const_mul (firstSourceCoefficient q p))
  have heq : (fun σ => firstField σ * correctedFirstSource q p σ) =
      (fun σ => firstField σ * q σ) +
        (fun σ => firstSourceCoefficient q p * (firstField σ * p σ)) := by
    funext σ
    dsimp [correctedFirstSource]
    ring
  rw [heq]
  exact h

/-- Exact compatibility with the decaying homogeneous field. -/
theorem firstPairing_corrected_eq_zero {q p : ℝ → ℝ}
    (hq : MeasureTheory.Integrable (fun σ => firstField σ * q σ))
    (hp : MeasureTheory.Integrable (fun σ => firstField σ * p σ))
    (hpair : firstPairing p ≠ 0) :
    firstPairing (correctedFirstSource q p) = 0 := by
  have heq : (fun σ => firstField σ * correctedFirstSource q p σ) =
      (fun σ => firstField σ * q σ +
        firstSourceCoefficient q p * (firstField σ * p σ)) := by
    funext σ
    dsimp [correctedFirstSource]
    ring
  unfold firstPairing
  rw [heq, MeasureTheory.integral_add hq (hp.const_mul _),
    MeasureTheory.integral_const_mul]
  change firstPairing q + firstSourceCoefficient q p * firstPairing p = 0
  dsimp [firstSourceCoefficient]
  field_simp
  ring

theorem correctedFirstSource_sub (q p : ℝ → ℝ) (σ : ℝ) :
    correctedFirstSource q p σ - firstSourceCoefficient q p * p σ = q σ := by
  dsimp [correctedFirstSource]
  ring


end Steklov.Realization.Analytic.Neck
