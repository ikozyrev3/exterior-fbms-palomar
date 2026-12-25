module

public import SteklovLean.Realization.Analytic.NeckZeroODE

@[expose] public section

/-!
# Exact higher-mode neck Jacobi fields

For real frequency k the fields in the proof of lem:neckDN, lines 1667–1668,
solve u″+(2 sech²−k²)u=0. The growing/decaying pair is independent for k≥2.
This does not yet prove a Dirichlet inverse or trace operator norm bound.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

def modeGrowing (k t : ℝ) : ℝ := Real.exp (k * t) * (k - zeroField t)

def modeGrowingDerivative (k t : ℝ) : ℝ :=
  Real.exp (k * t) * (k * (k - zeroField t) - neckPotential t)

/-- The negative-frequency growing field with the sign that gives k+tanh. -/
def modeDecaying (k t : ℝ) : ℝ := -modeGrowing (-k) t

def modeDecayingDerivative (k t : ℝ) : ℝ := -modeGrowingDerivative (-k) t

theorem modeDecaying_eq (k t : ℝ) :
    modeDecaying k t = Real.exp (-(k * t)) * (k + zeroField t) := by
  dsimp [modeDecaying, modeGrowing]
  rw [neg_mul]
  ring

theorem hasDerivAt_modeGrowing (k t : ℝ) :
    HasDerivAt (modeGrowing k) (modeGrowingDerivative k t) t := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (k * x)) (Real.exp (k * t) * k) t :=
    by simpa using ((hasDerivAt_id t).const_mul k).exp
  apply (he.mul ((hasDerivAt_const t k).sub (hasDerivAt_zeroField t))).congr_deriv
  dsimp [modeGrowingDerivative]
  ring

theorem hasDerivAt_modeGrowingDerivative (k t : ℝ) :
    HasDerivAt (modeGrowingDerivative k) ((k ^ 2 - 2 * neckPotential t) * modeGrowing k t) t := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (k * x)) (Real.exp (k * t) * k) t :=
    by simpa using ((hasDerivAt_id t).const_mul k).exp
  apply (he.mul ((((hasDerivAt_const t k).sub (hasDerivAt_zeroField t)).const_mul k).sub
    (hasDerivAt_neckPotential t))).congr_deriv
  dsimp [modeGrowing, neckPotential]
  ring

theorem hasDerivAt_modeDecaying (k t : ℝ) :
    HasDerivAt (modeDecaying k) (modeDecayingDerivative k t) t :=
  (hasDerivAt_modeGrowing (-k) t).neg

theorem hasDerivAt_modeDecayingDerivative (k t : ℝ) :
    HasDerivAt (modeDecayingDerivative k) ((k ^ 2 - 2 * neckPotential t) * modeDecaying k t) t := by
  apply (hasDerivAt_modeGrowingDerivative (-k) t).neg.congr_deriv
  dsimp [modeDecaying]
  ring

def modeJacobi (k : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv u) t + (2 * neckPotential t - k ^ 2) * u t


/-- Positive-order Wronskian; it degenerates at k=0 and k=±1. -/
theorem mode_wronskian (k t : ℝ) :
    modeGrowingDerivative k t * modeDecaying k t -
      modeGrowing k t * modeDecayingDerivative k t = 2 * k * (k ^ 2 - 1) := by
  calc
    _ = 2 * k * (k ^ 2 - 1) * (Real.exp (k * t) * Real.exp (-(k * t))) := by
      dsimp [modeGrowingDerivative, modeGrowing, modeDecaying, modeDecayingDerivative,
        neckPotential]
      rw [neg_mul]
      ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem mode_wronskian_pos {k : ℝ} (hk : 2 ≤ k) (t : ℝ) :
    0 < modeGrowingDerivative k t * modeDecaying k t -
      modeGrowing k t * modeDecayingDerivative k t := by
  rw [mode_wronskian]
  have h : 0 < k ^ 2 - 1 := by nlinarith
  positivity

end Steklov.Realization.Analytic.Neck
