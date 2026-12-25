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
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialKernel

@[expose] public section

/-! Boundary-scale domination of the actual differentiated Poisson kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_a59ed5f2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_radius_sub_circleCosine_mul_boundary_le {r : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) (θ : AddCircle (2 * Real.pi)) :
    |r - circleCosine (2 * Real.pi) 1 θ| * (1-r) ≤ circlePoissonDenominator r θ := by
  have hc := (abs_le.mp (abs_circleCosine_le_one (2 * Real.pi) 1 θ)).2
  have ht : |r - circleCosine (2 * Real.pi) 1 θ| ≤ (1-r) + (1-circleCosine (2 * Real.pi) 1 θ) := by
    apply abs_le.mpr
    constructor <;> linarith
  have h := mul_le_mul_of_nonneg_right ht (sub_pos.mpr hr1).le
  unfold circlePoissonDenominator
  nlinarith [mul_nonneg (show 0 ≤ 3*r-1 by linarith) (show 0 ≤ 1-circleCosine (2 * Real.pi) 1 θ by linarith)]

theorem abs_circlePoissonRadialKernel_le_poisson {r : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) (θ : AddCircle (2 * Real.pi)) :
    |circlePoissonRadialKernel r θ| ≤ (4/(1-r)) * circlePoissonKernel r θ := by
  have hr : 0 ≤ r := by linarith
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  have hD := circlePoissonDenominator_pos hr hr1 θ
  have hN : 0 ≤ 1-r^2 := by nlinarith
  have he : -2 * circleCosine (2 * Real.pi) 1 θ + 2*r = 2 * (r-circleCosine (2 * Real.pi) 1 θ) := by ring
  have ht := abs_sub ((-2*r) * circlePoissonDenominator r θ)
    ((1-r^2) * (-2 * circleCosine (2 * Real.pi) 1 θ + 2*r))
  rw [he] at ht
  simp only [abs_mul,abs_of_nonneg hr,abs_of_pos hD,abs_of_nonneg hN,abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  have hb := abs_radius_sub_circleCosine_mul_boundary_le hr0 hr1 θ
  have hnum : |(-2*r) * circlePoissonDenominator r θ -
      (1-r^2) * (-2 * circleCosine (2 * Real.pi) 1 θ + 2*r)| ≤
      4 * (1-r^2) * circlePoissonDenominator r θ / (1-r) := by
    apply (le_div_iff₀ hδ).mpr
    rw [he]
    have h0 := mul_le_mul_of_nonneg_right ht hδ.le
    have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(1-r^2) by positivity)
    have h2 := mul_nonneg (show 0 ≤ (1-r^2)-r*(1-r) by nlinarith)
      hD.le
    nlinarith only [h0,h1,h2]
  calc
    |circlePoissonRadialKernel r θ| = |(-2*r) * circlePoissonDenominator r θ -
        (1-r^2) * (-2 * circleCosine (2 * Real.pi) 1 θ + 2*r)| / (circlePoissonDenominator r θ)^2 := by
      rw [circlePoissonRadialKernel,abs_div,abs_of_pos (sq_pos_of_pos hD)]
    _ ≤ (4 * (1-r^2) * circlePoissonDenominator r θ / (1-r)) / (circlePoissonDenominator r θ)^2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = (4/(1-r)) * circlePoissonKernel r θ := by
      rw [circlePoissonKernel_rational]
      field_simp [ne_of_gt hD,ne_of_gt hδ]


end Steklov.Realization.Analytic.Holder
