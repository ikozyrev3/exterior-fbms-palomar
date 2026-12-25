module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderSource

@[expose] public section

/-! A fixed smooth radial cutoff, translated along any closed filled end.
All derivative bounds depend only on the fixed profile, not on the endpoint
or the translation parameter. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Set Holder

def filledRadialCutoffProfile : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def filledRadialCutoffDerivative (n : ℕ) : ℝ → ℝ :=
  iteratedDeriv n filledRadialCutoffProfile

theorem filledRadialCutoffDerivative_continuous (n : ℕ) :
    Continuous (filledRadialCutoffDerivative n) :=
  (filledRadialCutoffProfile.contDiff : ContDiff ℝ ∞ _).continuous_iteratedDeriv n (by simp)

theorem filledRadialCutoffDerivative_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (filledRadialCutoffDerivative n)
      (filledRadialCutoffDerivative (n+1) x) x := by
  unfold filledRadialCutoffDerivative
  rw [iteratedDeriv_succ]
  exact ((filledRadialCutoffProfile.contDiff : ContDiff ℝ (n+1) _).differentiable_iteratedDeriv' n x).hasDerivAt

theorem filledRadialCutoffDerivative_compact (n : ℕ) :
    HasCompactSupport (filledRadialCutoffDerivative n) := by
  induction n with
  | zero => simpa [filledRadialCutoffDerivative] using filledRadialCutoffProfile.hasCompactSupport
  | succ n ih => simpa [filledRadialCutoffDerivative, iteratedDeriv_succ] using ih.deriv

theorem filledRadialCutoffDerivative_bounded (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |filledRadialCutoffDerivative n x| ≤ M := by
  obtain ⟨M,hM⟩ := (filledRadialCutoffDerivative_compact n).exists_bound_of_continuous
    (filledRadialCutoffDerivative_continuous n)
  refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
  exact (show |filledRadialCutoffDerivative n x| ≤ M by
    simpa only [Real.norm_eq_abs] using hM x).trans (le_max_right _ _)

def filledRadialCutoffBound (n : ℕ) : ℝ :=
  (filledRadialCutoffDerivative_bounded n).choose

theorem filledRadialCutoffBound_nonneg (n : ℕ) : 0 ≤ filledRadialCutoffBound n :=
  (filledRadialCutoffDerivative_bounded n).choose_spec.1

theorem abs_filledRadialCutoffDerivative_le (n : ℕ) (x : ℝ) :
    |filledRadialCutoffDerivative n x| ≤ filledRadialCutoffBound n :=
  (filledRadialCutoffDerivative_bounded n).choose_spec.2 x

theorem filledRadialCutoffDerivative_lipschitz (n : ℕ) {a : ℝ} (s : ℝ)
    (p q : FilledCylinder a) :
    |filledRadialCutoffDerivative n (p.1.val-s)-filledRadialCutoffDerivative n (q.1.val-s)| ≤
      filledRadialCutoffBound (n+1) * dist p q := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ (univ : Set ℝ)) => (filledRadialCutoffDerivative_hasDerivAt n x).hasDerivWithinAt)
    (fun x _ => (show ‖filledRadialCutoffDerivative (n+1) x‖ ≤ filledRadialCutoffBound (n+1) by
      simpa only [Real.norm_eq_abs] using abs_filledRadialCutoffDerivative_le (n+1) x))
    convex_univ (mem_univ (q.1.val-s)) (mem_univ (p.1.val-s))
  have h' : |filledRadialCutoffDerivative n (p.1.val-s)-filledRadialCutoffDerivative n (q.1.val-s)| ≤
      filledRadialCutoffBound (n+1) * |p.1.val-q.1.val| := by
    simpa only [Real.norm_eq_abs, sub_sub_sub_cancel_right] using h
  exact h'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (filledRadialCutoffBound_nonneg _))


end Steklov.Realization.Analytic
