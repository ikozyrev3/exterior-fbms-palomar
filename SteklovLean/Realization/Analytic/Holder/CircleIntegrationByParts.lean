module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! # Exact Fourier differentiation on the quotient circle
The coordinate derivative is an actual derivative of the lifted circle
function. The boundary cancellation is derived from quotient periodicity.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Complex
variable (T : ℝ) [Fact (0 < T)]

/-- Fourier differentiation, with the normalized Haar convention and exact
period factor. No derivative coefficient identity is assumed. -/
theorem fourierCoeff_coordinate_derivative {f g : AddCircle T → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle T)) (g (x : AddCircle T)) x)
    (n : ℤ) :
    fourierCoeff g n = (2 * (Real.pi : ℂ) * I * (n : ℂ) / (T : ℂ)) * fourierCoeff f n := by
  let c : ℂ := -2 * (Real.pi : ℂ) * I * (n : ℂ) / (T : ℂ)
  let F : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle T) * f (x : AddCircle T)
  let G : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle T) * g (x : AddCircle T)
  have hF : Continuous F := by fun_prop
  have hG : Continuous G := by fun_prop
  have hder (x : ℝ) : HasDerivAt F (c * F x + G x) x := by
    apply ((hasDerivAt_fourier_neg T n x).mul (hd x)).congr_deriv
    dsimp [F, G, c]
    ring
  have hperiod : F T = F 0 := by
    simp only [F, AddCircle.coe_period, AddCircle.coe_zero]
  have hzero : (∫ x in (0 : ℝ)..T, c * F x + G x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
      (((continuous_const.mul hF).add hG).intervalIntegrable _ _), hperiod, sub_self]
  have hsplit := intervalIntegral.integral_add
    (f := fun x => c * F x) (g := G)
    ((continuous_const.mul hF).intervalIntegrable (μ := volume) 0 T)
    (hG.intervalIntegrable (μ := volume) 0 T)
  rw [hsplit, intervalIntegral.integral_const_mul] at hzero
  rw [fourierCoeff_eq_intervalIntegral g n 0, fourierCoeff_eq_intervalIntegral f n 0]
  simp only [zero_add, smul_eq_mul]
  change (1 / T : ℝ) • (∫ x in (0 : ℝ)..T, G x) = _
  rw [show (∫ x in (0 : ℝ)..T, G x) = -c * (∫ x in (0 : ℝ)..T, F x) by
    linear_combination hzero]
  dsimp [F, c]
  push_cast
  ring

theorem fourierCoeff_coordinate_second_derivative {f g h : AddCircle T → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle T)) (g (x : AddCircle T)) x)
    (he : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g (y : AddCircle T)) (h (x : AddCircle T)) x)
    (n : ℤ) :
    fourierCoeff h n = -(2 * (Real.pi : ℂ) * (n : ℂ) / (T : ℂ)) ^ 2 * fourierCoeff f n := by
  rw [fourierCoeff_coordinate_derivative T hg hh he,
    fourierCoeff_coordinate_derivative T hf hg hd]
  ring_nf
  simp only [I_sq]
  ring


end Steklov.Realization.Analytic.Holder
