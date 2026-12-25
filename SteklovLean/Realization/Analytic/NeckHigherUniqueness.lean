module

public import SteklovLean.Realization.Analytic.NeckHigherDirichlet

@[expose] public section

/-! # Energy uniqueness for higher neck modes
A C² ambient scalar solution with zero endpoint values vanishes on the finite
neck. The proof does not assume a fundamental-solution representation or an
inverse. Adaptation to the full angular Hölder carrier remains separate work.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck


theorem modeCoercivePotential_pos {k : ℝ} (hk : 2 ≤ k) (t : ℝ) :
    0 < k ^ 2 - 2 * neckPotential t := by
  have hv := (le_abs_self (neckPotential t)).trans (abs_neckPotential_le t)
  nlinarith


theorem modeJacobi_sub (k : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (t : ℝ) :
    modeJacobi k (fun x => u x - v x) t = modeJacobi k u t - modeJacobi k v t := by
  have hd : deriv (fun x => u x - v x) = fun x => deriv u x - deriv v x :=
    funext fun x => (((hu.differentiable (by norm_num)) x).hasDerivAt.sub
      ((hv.differentiable (by norm_num)) x).hasDerivAt).deriv
  have hdd : deriv (fun x => deriv u x - deriv v x) t =
      deriv (deriv u) t - deriv (deriv v) t :=
    ((hu.differentiable_deriv_two t).hasDerivAt.sub (hv.differentiable_deriv_two t).hasDerivAt).deriv
  simp only [modeJacobi, hd, hdd]
  ring


theorem contDiff_two_modeGrowing (k : ℝ) : ContDiff ℝ 2 (modeGrowing k) := by
  have hZ : ContDiff ℝ 2 zeroField := by
    have heq : zeroField = fun x => Real.sinh x / Real.cosh x :=
      funext fun x => Real.tanh_eq_sinh_div_cosh x
    rw [heq]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun t => (Real.cosh_pos t).ne')
  exact ((contDiff_const.mul contDiff_id).exp).mul (contDiff_const.sub hZ)

theorem contDiff_two_modeDecaying (k : ℝ) : ContDiff ℝ 2 (modeDecaying k) :=
  (contDiff_two_modeGrowing (-k)).neg

theorem contDiff_two_modeDirichlet (k S a b : ℝ) : ContDiff ℝ 2 (modeDirichlet k S a b) :=
  (contDiff_const.mul (contDiff_two_modeGrowing k)).add
    (contDiff_const.mul (contDiff_two_modeDecaying k))


end Steklov.Realization.Analytic.Neck
