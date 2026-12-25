module

public import SteklovLean.Realization.Finite.RobinGreenModes

@[expose] public section

/-! Constancy of the actual Wronskian for two solutions of the same
separated Jacobi equation. No Wronskian conclusion is an assumed field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

theorem fourierJacobi_wronskian_constant (a : ℝ) (f g : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Differentiable ℝ (deriv f)) (hdg : Differentiable ℝ (deriv g))
    (hfEq : ∀ t, fourierJacobi a f t = 0) (hgEq : ∀ t, fourierJacobi a g t = 0)
    (t s : ℝ) :
    f t * deriv g t - deriv f t * g t = f s * deriv g s - deriv f s * g s := by
  have hzero (x : ℝ) :
      HasDerivAt (fun z => f z * deriv g z - deriv f z * g z) 0 x := by
    have h : HasDerivAt (fun z => f z * deriv g z - deriv f z * g z)
        ((deriv f x * deriv g x + f x * deriv (deriv g) x) -
          (deriv (deriv f) x * g x + deriv f x * deriv g x)) x :=
      (((hf x).hasDerivAt.mul (hdg x).hasDerivAt).sub
        ((hdf x).hasDerivAt.mul (hg x).hasDerivAt))
    apply h.congr_deriv
    have hfe := hfEq x
    have hge := hgEq x
    dsimp only [fourierJacobi, radialJacobi] at hfe hge
    linear_combination f x * hge - g x * hfe
  exact is_const_of_deriv_eq_zero (fun x => (hzero x).differentiableAt)
    (fun x => (hzero x).deriv) t s

end SteklovLean.Realization.Finite


