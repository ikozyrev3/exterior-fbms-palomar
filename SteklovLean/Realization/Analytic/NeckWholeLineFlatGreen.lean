module

public import SteklovLean.Realization.Analytic.NeckExponentialTails

@[expose] public section

/-! Classical whole-line Green solution of u''-k²u=q for every bounded continuous source. -/
noncomputable section
open scoped BoundedContinuousFunction ContDiff
namespace Steklov.Realization.Analytic.Neck

def wholeLineFlatGreen (k : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  -(expRightTail k q s + expLeftTail k q s) / (2*k)

def wholeLineFlatGreenFirst (k : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  (expLeftTail k q s - expRightTail k q s) / 2

theorem hasDerivAt_wholeLineFlatGreen {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    HasDerivAt (wholeLineFlatGreen k q) (wholeLineFlatGreenFirst k q s) s := by
  apply ((((hasDerivAt_expRightTail hk q s).add (hasDerivAt_expLeftTail hk q s)).neg).div_const (2*k)).congr_deriv
  dsimp [wholeLineFlatGreenFirst]
  field_simp
  ring

theorem hasDerivAt_wholeLineFlatGreenFirst {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    HasDerivAt (wholeLineFlatGreenFirst k q) (q s + k^2 * wholeLineFlatGreen k q s) s := by
  apply (((hasDerivAt_expLeftTail hk q s).sub (hasDerivAt_expRightTail hk q s)).div_const 2).congr_deriv
  dsimp [wholeLineFlatGreen]
  field_simp
  ring

theorem wholeLineFlatGreen_equation {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    deriv (deriv (wholeLineFlatGreen k q)) s - k^2 * wholeLineFlatGreen k q s = q s := by
  have he : deriv (wholeLineFlatGreen k q) = wholeLineFlatGreenFirst k q :=
    funext fun t => (hasDerivAt_wholeLineFlatGreen hk q t).deriv
  rw [he,(hasDerivAt_wholeLineFlatGreenFirst hk q s).deriv]
  ring

theorem contDiff_two_wholeLineFlatGreen {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) :
    ContDiff ℝ 2 (wholeLineFlatGreen k q) := by
  have he : deriv (wholeLineFlatGreen k q) = wholeLineFlatGreenFirst k q :=
    funext fun t => (hasDerivAt_wholeLineFlatGreen hk q t).deriv
  have he' : deriv (wholeLineFlatGreenFirst k q) = fun s => q s + k^2 * wholeLineFlatGreen k q s :=
    funext fun t => (hasDerivAt_wholeLineFlatGreenFirst hk q t).deriv
  have hc : Continuous (wholeLineFlatGreen k q) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_wholeLineFlatGreen hk q t).continuousAt
  rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_wholeLineFlatGreen hk q t).differentiableAt,by simp,?_⟩
  rw [he,contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_wholeLineFlatGreenFirst hk q t).differentiableAt,?_⟩
  rw [he']
  exact q.continuous.add (continuous_const.mul hc)

end Steklov.Realization.Analytic.Neck
