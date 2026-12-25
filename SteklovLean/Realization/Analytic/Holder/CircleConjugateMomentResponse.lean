module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary
public import SteklovLean.Realization.Analytic.Holder.CircleFirstMomentDerivative
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialModeResponse
public import SteklovLean.Realization.Analytic.Holder.CircleSmoothSynthesis

@[expose] public section

/-! Genuine angular differentiation and positive-frequency response of the actual conjugate Poisson integral. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_c0a9ff5f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circlePoissonRadialAction {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => r*circlePoissonRadialValue r F θ,
    (((continuous_circlePoissonRadialValue F).comp
      (show Continuous (fun θ : AddCircle (2*Real.pi) => ((⟨r,hr0,hr1⟩ : Ioo (0 : ℝ) 1),θ)) by fun_prop)).const_mul r)⟩

theorem hasDerivAt_circleConjugatePoissonContinuous_angle {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleConjugatePoissonContinuous hr0.le hr1 F (x : AddCircle (2*Real.pi)))
      (circlePoissonRadialAction hr0 hr1 F (t : AddCircle (2*Real.pi))) t := by
  have hR : Continuous (circlePoissonRadialKernel r) :=
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun θ => ⟨⟨hr0,hr1⟩,mem_univ θ⟩)
  have h := hasDerivAt_circleKernelConvolution_kernel
    ⟨circleConjugatePoissonKernel r,continuous_circleConjugatePoissonKernel hr0.le hr1⟩
    ⟨fun θ => r*circlePoissonRadialKernel r θ,hR.const_mul r⟩ F
    (hasDerivAt_circleConjugatePoissonKernel_angle hr0.le hr1) t
  simpa only [circleConjugatePoissonContinuous,circlePoissonRadialAction,circleKernelConvolutionMap,
    ContinuousMap.coe_mk,mul_assoc,integral_const_mul] using! h

theorem angularMoment_circlePoissonRadialAction {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    angularMoment (2*Real.pi) (circlePoissonRadialAction hr0 hr1 F) sine (n : ℤ) =
      ((n : ℝ)*r^n)*angularMoment (2*Real.pi) F sine (n : ℤ) := by
  have hp : r*r^(n-1) = r^n := by rw [← pow_succ',Nat.sub_add_cancel hn]
  change (∫ θ, realAngularMode (2*Real.pi) sine (n : ℤ) θ*(r*circlePoissonRadialValue r F θ) ∂AddCircle.haarAddCircle) = _
  simp_rw [show ∀ θ, realAngularMode (2*Real.pi) sine (n : ℤ) θ*(r*circlePoissonRadialValue r F θ) =
    r*(realAngularMode (2*Real.pi) sine (n : ℤ) θ*circlePoissonRadialValue r F θ) by intro θ; ring]
  rw [integral_const_mul]
  change r*angularMoment (2*Real.pi) (fun θ => circlePoissonRadialValue r F θ) sine (n : ℤ) = _
  rw [angularMoment_circlePoissonRadialValue hr0 hr1 F n sine]
  calc
    _ = ((n : ℝ)*(r*r^(n-1)))*angularMoment (2*Real.pi) F sine (n : ℤ) := by ring
    _ = _ := by rw [hp]

theorem angularMoment_circleConjugatePoissonContinuous {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    angularMoment (2*Real.pi) (circleConjugatePoissonContinuous hr0.le hr1 F) sine (n : ℤ) =
      (if sine then 1 else (-1 : ℝ))*r^n*angularMoment (2*Real.pi) F (!sine) (n : ℤ) := by
  have h := angularMoment_coordinate_derivative (circleConjugatePoissonContinuous hr0.le hr1 F)
    (circlePoissonRadialAction hr0 hr1 F) (hasDerivAt_circleConjugatePoissonContinuous_angle hr0 hr1 F) (!sine) (n : ℤ)
  rw [angularMoment_circlePoissonRadialAction hr0 hr1 F (!sine) hn] at h
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hn)
  apply mul_left_cancel₀ hn0
  cases sine <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,Int.cast_natCast,one_mul,neg_one_mul] at h ⊢
  · linear_combination h
  · linear_combination -h

end Steklov.Realization.Analytic.Holder
