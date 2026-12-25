module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularKernel

@[expose] public section

/-! The genuine angular derivative of the radial Poisson kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_ca0d95fe_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circlePoissonRadialAngularKernel (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  (-2*circleSine (2*Real.pi) 1 θ*(1+r^2))/(circlePoissonDenominator r θ)^2-
    circlePoissonRadialKernel r θ*(4*r*circleSine (2*Real.pi) 1 θ/circlePoissonDenominator r θ)

theorem hasDerivAt_circlePoissonRadialKernel_angle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circlePoissonRadialKernel r (x : AddCircle (2*Real.pi)))
      (circlePoissonRadialAngularKernel r (t : AddCircle (2*Real.pi))) t := by
  have hc : HasDerivAt (fun x : ℝ => circleCosine (2*Real.pi) 1 (x : AddCircle (2*Real.pi)))
      (-circleSine (2*Real.pi) 1 (t : AddCircle (2*Real.pi))) t := by
    simpa only [Int.cast_one,neg_one_mul] using Neck.hasDerivAt_unitCircleCosine 1 t
  have hn := ((hc.const_mul 2).mul_const (1+r^2)).sub_const (4*r)
  have hd := (hasDerivAt_circlePoissonDenominator_angle r t).pow 2
  simp_rw [circlePoissonRadialKernel_simplified]
  convert! hn.div hd (pow_ne_zero 2 (ne_of_gt (circlePoissonDenominator_pos hr0 hr1 _))) using 1
  dsimp only [circlePoissonRadialAngularKernel,Pi.pow_apply]
  rw [circlePoissonRadialKernel_simplified]
  field_simp [ne_of_gt (circlePoissonDenominator_pos hr0 hr1 (t : AddCircle (2*Real.pi)))]
  ring

theorem continuous_circlePoissonRadialAngularKernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous (circlePoissonRadialAngularKernel r) := by
  have hs := continuous_circleSine (2*Real.pi) 1
  have hD : Continuous (circlePoissonDenominator r) :=
    continuous_circlePoissonDenominator.comp (continuous_const.prodMk continuous_id)
  have hR : Continuous (circlePoissonRadialKernel r) :=
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun θ => ⟨⟨hr0,hr1⟩,Set.mem_univ θ⟩)
  unfold circlePoissonRadialAngularKernel
  exact (((hs.const_mul (-2)).mul_const (1+r^2)).div (hD.pow 2)
    (fun θ => pow_ne_zero 2 (ne_of_gt (circlePoissonDenominator_pos hr0.le hr1 θ)))).sub
      (hR.mul ((hs.const_mul (4*r)).div hD (fun θ => ne_of_gt (circlePoissonDenominator_pos hr0.le hr1 θ))))

end Steklov.Realization.Analytic.Holder
