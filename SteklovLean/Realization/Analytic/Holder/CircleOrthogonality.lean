module

public import SteklovLean.Realization.Analytic.Holder.CircleMoments
public import SteklovLean.Realization.Analytic.Holder.CircleSynthesis

@[expose] public section

/-! # Exact real circle orthogonality and finite square integrals
All identities use normalized Haar and the actual circle Fourier convention.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
variable (T : ℝ) [Fact (0 < T)]

def realCirclePair (n : ℕ) (a b : ℝ) (θ : AddCircle T) : ℝ :=
  a * circleCosine T (n : ℤ) θ + b * circleSine T (n : ℤ) θ

omit [Fact (0 < T)] in
theorem continuous_realCirclePair (n : ℕ) (a b : ℝ) : Continuous (realCirclePair T n a b) :=
  ((continuous_circleCosine T (n : ℤ)).const_mul a).add ((continuous_circleSine T (n : ℤ)).const_mul b)

theorem realCirclePair_moment (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (a b : ℝ) (sine : Bool) :
    angularMoment T (realCirclePair T n a b) sine (m : ℤ) =
      if m = n then (if sine then b / 2 else a / 2) else 0 := by
  rw [angularMoment_fourierCoeff T (continuous_realCirclePair T n a b)]
  unfold realCirclePair
  rw [fourierCoeff_real_mode_pair_positive T n m hn hm a b]
  by_cases hmn : m = n
  · simp only [hmn, ite_true]
    cases sine
    · simp
    · simp
      ring
  · simp only [hmn, ite_false]
    cases sine <;> simp


end Steklov.Realization.Analytic.Holder
