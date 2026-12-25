module

public import SteklovLean.Realization.Analytic.HalfCylinderHarmonicSeries

@[expose] public section

/-! Actual pure coordinate second derivatives and the pointwise Laplace
equation for a holomorphic real part in half-cylinder coordinates. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

def complexRealCoordinate (a t x : ℝ) : ℂ := (t : ℂ)+Complex.I*(x : ℂ)-(a : ℂ)

theorem hasDerivAt_complexRealCoordinate_radial (a t x : ℝ) :
    HasDerivAt (fun s => complexRealCoordinate a s x) (1 : ℂ) t := by
  simpa [complexRealCoordinate] using!
    ((Complex.ofRealCLM.hasDerivAt (x := t)).add_const (Complex.I*(x : ℂ))).sub_const (a : ℂ)

theorem hasDerivAt_complexRealCoordinate_angular (a t x : ℝ) :
    HasDerivAt (fun y => complexRealCoordinate a t y) Complex.I x := by
  simpa [complexRealCoordinate] using!
    (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).const_add (t : ℂ)).sub_const (a : ℂ)

theorem hasDerivAt_complexRealPart_radial {f : ℂ → ℂ} {f' : ℂ} (a t x : ℝ)
    (hf : HasDerivAt f f' (complexRealCoordinate a t x)) :
    HasDerivAt (fun s => (f (complexRealCoordinate a s x)).re) f'.re t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hf.complexToReal_fderiv.comp_hasDerivAt t (hasDerivAt_complexRealCoordinate_radial a t x))
  simpa using! h

theorem hasDerivAt_complexRealPart_angular {f : ℂ → ℂ} {f' : ℂ} (a t x : ℝ)
    (hf : HasDerivAt f f' (complexRealCoordinate a t x)) :
    HasDerivAt (fun y => (f (complexRealCoordinate a t y)).re) (-f'.im) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hf.complexToReal_fderiv.comp_hasDerivAt x (hasDerivAt_complexRealCoordinate_angular a t x))
  simpa [Complex.mul_re] using! h

theorem complexRealPart_second_radial {a t x : ℝ} {f : ℂ → ℂ}
    (hf : ∀ s, a<s → AnalyticAt ℂ f (complexRealCoordinate a s x)) (ht : a<t) :
    deriv (deriv (fun s => (f (complexRealCoordinate a s x)).re)) t =
      (deriv (deriv f) (complexRealCoordinate a t x)).re := by
  have he : deriv (fun s => (f (complexRealCoordinate a s x)).re) =ᶠ[nhds t]
      fun s => (deriv f (complexRealCoordinate a s x)).re := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_complexRealPart_radial a s x (hf s hs).differentiableAt.hasDerivAt).deriv
  rw [Filter.EventuallyEq.deriv_eq he]
  exact (hasDerivAt_complexRealPart_radial a t x (hf t ht).deriv.differentiableAt.hasDerivAt).deriv

theorem complexRealPart_second_angular {a t x : ℝ} {f : ℂ → ℂ}
    (hf : ∀ y, AnalyticAt ℂ f (complexRealCoordinate a t y)) :
    deriv (deriv (fun y => (f (complexRealCoordinate a t y)).re)) x =
      -(deriv (deriv f) (complexRealCoordinate a t x)).re := by
  have he : deriv (fun y => (f (complexRealCoordinate a t y)).re)=
      fun y => -(deriv f (complexRealCoordinate a t y)).im :=
    funext (fun y => (hasDerivAt_complexRealPart_angular a t y (hf y).differentiableAt.hasDerivAt).deriv)
  rw [he]
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
    ((hf x).deriv.differentiableAt.hasDerivAt.complexToReal_fderiv.comp_hasDerivAt x
      (hasDerivAt_complexRealCoordinate_angular a t x))
  simpa [Complex.mul_im] using! hd.neg.deriv

theorem halfCylinderHarmonicLift_pointwise_Laplace (a : ℝ) (A B : ℕ → ℝ)
    (hAB : Summable (fun k => |A k|+|B k|)) {t : ℝ} (ht : a<t) (x : ℝ) :
    deriv (deriv (fun s => halfCylinderHarmonicLift a A B (s,x))) t +
      deriv (deriv (fun y => halfCylinderHarmonicLift a A B (t,y))) x=0 := by
  have hf (s y : ℝ) (hs : a<s) : AnalyticAt ℂ (halfCylinderComplexSum A B)
      (complexRealCoordinate a s y) := by
    apply (differentiableOn_halfCylinderComplexSum A B hAB).analyticAt
    apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    change 0<(complexRealCoordinate a s y).re
    simp only [complexRealCoordinate,Complex.sub_re,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact sub_pos.mpr hs
  have he (s y : ℝ) : halfCylinderHarmonicLift a A B (s,y)=
      (halfCylinderComplexSum A B (complexRealCoordinate a s y)).re := by
    simp [halfCylinderHarmonicLift,halfCylinderComplexCoordinate,complexRealCoordinate,
      Complex.equivRealProdCLM_symm_apply,mul_comm]
  simp_rw [he]
  rw [complexRealPart_second_radial (fun s hs => hf s x hs) ht,
    complexRealPart_second_angular (fun y => hf t y ht)]
  exact add_neg_cancel _

end Steklov.Realization.Analytic
