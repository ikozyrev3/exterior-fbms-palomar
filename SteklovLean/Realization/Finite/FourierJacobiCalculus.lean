module

public import SteklovLean.Realization.Finite.RobinGreenReflection

@[expose] public section

/-! Locality and linearity of the actual separated differential operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite


theorem fourierJacobi_const_mul (a k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fourierJacobi a (fun x => k * f x) t = k * fourierJacobi a f t := by
  dsimp only [fourierJacobi, radialJacobi]
  rw [deriv_const_mul_field', deriv_const_mul_field]
  ring

theorem fourierJacobi_add_const_mul (a k : ℝ) (f g : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Differentiable ℝ (deriv f)) (hdg : Differentiable ℝ (deriv g)) (t : ℝ) :
    fourierJacobi a (fun x => f x + k * g x) t =
      fourierJacobi a f t + k * fourierJacobi a g t := by
  have he : deriv (fun x => f x + k * g x) = fun x => deriv f x + k * deriv g x := by
    funext x
    exact ((hf x).hasDerivAt.add ((hg x).hasDerivAt.const_mul k)).deriv
  dsimp only [fourierJacobi, radialJacobi]
  have hs : deriv (fun x => deriv f x + k * deriv g x) t =
      deriv (deriv f) t + k * deriv (deriv g) t :=
    ((hdf t).hasDerivAt.add ((hdg t).hasDerivAt.const_mul k)).deriv
  rw [he, hs]
  ring

theorem greenDecayingMode_deriv_differentiable (c : ℝ) (n : ℕ) :
    Differentiable ℝ (deriv (greenDecayingMode c n)) := by
  have he : deriv (greenDecayingMode c n) =
      fun t => -deriv (jacobiExponentialMode (-(n : ℝ)) (Real.artanh c)) t := by
    funext t
    change deriv (-jacobiExponentialMode (-(n : ℝ)) (Real.artanh c)) t = _
    exact deriv.neg
  rw [he]
  intro t
  exact (jacobiExponentialMode_derivative2 (-(n : ℝ)) (Real.artanh c) t).differentiableAt.neg

theorem greenRobinSolution_equation (c : ℝ) (n : ℕ) (t : ℝ) :
    fourierJacobi (n : ℝ) (greenRobinSolution c n) t = 0 := by
  change fourierJacobi (n : ℝ) (fun x => jacobiExponentialMode (n : ℝ) (Real.artanh c) x +
    greenModeReflection c n * greenDecayingMode c n x) t = 0
  rw [fourierJacobi_add_const_mul _ _ _ _
    (fun x => (jacobiExponentialMode_derivative (n : ℝ) _ x).differentiableAt)
    (fun x => (greenDecayingMode_derivative c n x).differentiableAt)
    (fun x => (jacobiExponentialMode_derivative2 (n : ℝ) _ x).differentiableAt)
    (greenDecayingMode_deriv_differentiable c n),
    jacobiExponentialMode_equation, greenDecayingMode_equation, mul_zero, add_zero]

end SteklovLean.Realization.Finite


