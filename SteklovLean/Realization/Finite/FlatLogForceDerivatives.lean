module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import SteklovLean.Realization.Finite.InteriorFlatLogTarget

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual real derivative of the complex logarithmic norm along a nonzero
complex path, with the original real evaluation parameter retained. -/
theorem complexPath_hasDerivAt_log_norm {f : ℝ → ℂ} {v : ℂ} {x : ℝ}
    (hf : HasDerivAt f v x) (hne : f x ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖f t‖) (v/f x).re x := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hn : HasDerivAt (fun t : ℝ => Complex.normSq (f t))
      (2*(f x).re*v.re+2*(f x).im*v.im) x := by
    convert! (hr.pow 2).add (hi.pow 2) using 1
    · funext t
      simp [Complex.normSq_apply,pow_two]
    · simp
  have hn0 : Complex.normSq (f x) ≠ 0 := fun hz => hne (Complex.normSq_eq_zero.mp hz)
  have hh := (hn.log hn0).div_const 2
  have he : (fun t : ℝ => Real.log (Complex.normSq (f t))/2) =
      (fun t : ℝ => Real.log ‖f t‖) := by
    funext t
    rw [Complex.normSq_eq_norm_sq,Real.log_pow]
    ring
  rw [he] at hh
  convert! hh using 1
  rw [Complex.div_re]
  ring

/-- Genuine radial derivative of the ORIGINAL two-point logarithm. -/
theorem interiorFlatLogTarget_hasDerivAt_radial (x xp theta thetap : ℝ)
    (hne : Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I) ≠
      Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) :
    HasDerivAt (fun u : ℝ => interiorFlatLogTarget u xp theta thetap)
      (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)/
        (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)-
          Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I))).re x := by
  have hpath := (((hasDerivAt_id x).ofReal_comp).add_const ((theta : ℂ)*Complex.I)).cexp
  have hd : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ)+(theta : ℂ)*Complex.I)-
      Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I))
      (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)) x := by
    convert! hpath.sub_const (Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) using 1 <;> simp
  exact (complexPath_hasDerivAt_log_norm hd (sub_ne_zero.mpr hne)).sub_const _

/-- Genuine angular derivative, with the ORIGINAL minus-imaginary sign. -/
theorem interiorFlatLogTarget_hasDerivAt_angular (x xp theta thetap : ℝ)
    (hne : Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I) ≠
      Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) :
    HasDerivAt (fun alpha : ℝ => interiorFlatLogTarget x xp alpha thetap)
      (-(Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)/
        (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)-
          Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I))).im) theta := by
  have hpath := ((hasDerivAt_const theta (x : ℂ)).add
    (((hasDerivAt_id theta).ofReal_comp).mul_const Complex.I)).cexp
  have hd : HasDerivAt (fun alpha : ℝ => Complex.exp ((x : ℂ)+(alpha : ℂ)*Complex.I)-
      Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I))
      (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)*Complex.I) theta := by
    convert! hpath.sub_const (Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) using 1 <;> simp
  have hh := (complexPath_hasDerivAt_log_norm hd (sub_ne_zero.mpr hne)).sub_const
    (Real.log ‖Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)‖)
  have he : Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)*Complex.I/
      (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)-Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)) =
      (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)/
        (Complex.exp ((x : ℂ)+(theta : ℂ)*Complex.I)-Complex.exp ((xp : ℂ)+(thetap : ℂ)*Complex.I)))*Complex.I := by ring
  rw [he,Complex.mul_I_re] at hh
  exact hh


end SteklovLean.Realization.Finite


