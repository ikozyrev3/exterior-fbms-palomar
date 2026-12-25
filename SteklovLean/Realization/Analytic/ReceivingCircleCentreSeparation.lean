module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.PhysicalPeriodizationExteriorBound

@[expose] public section

/-! Genuine centre-distance separation implies exterior of EVERY periodic
source hole for the ENTIRE receiving circle, without forcing seed vanishing. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_cf5ab59e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem physicalCentre_circle_all_translates_exterior {k0 k1 S b : ℝ}
    (hk0 : 0≤k0) (hk1 : 0<k1) (hS : 0≤S) (base0 base1 : ℝ×ℝ)
    (hsep : b+(k0/k1)*S≤k0*dist (base1.1,(base1.2 : AddCircle (2*Real.pi)))
      (base0.1,(base0.2 : AddCircle (2*Real.pi))))
    (θ : AddCircle (2*Real.pi)) (n : ℤ) :
    b≤‖Complex.equivRealProdCLM.symm (k0 • (base1-base0))+holePolarPoint ((k0/k1)*S) 1 θ+
      (((n : ℝ)*(2*Real.pi*k0) : ℝ) : ℂ)*Complex.I‖ := by
  let z := Complex.equivRealProdCLM.symm (k0 • (base1-base0))+
    (((n : ℝ)*(2*Real.pi*k0) : ℝ) : ℂ)*Complex.I
  let w := holePolarPoint ((k0/k1)*S) 1 θ
  have hc := physicalCentre_shift_norm_ge_quotient_dist hk0 base0 base1 n
  change k0*dist (base1.1,(base1.2 : AddCircle (2*Real.pi)))
    (base0.1,(base0.2 : AddCircle (2*Real.pi)))≤‖z‖ at hc
  have hw : ‖w‖=(k0/k1)*S := by
    simpa only [mul_one] using holePolarPoint_norm (mul_nonneg (div_nonneg hk0 hk1.le) hS)
      (by norm_num : (0 : ℝ)≤1) θ
  have ht : ‖z‖≤‖z+w‖+‖w‖ := by
    calc
      ‖z‖=‖(z+w)-w‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have he : Complex.equivRealProdCLM.symm (k0 • (base1-base0))+holePolarPoint ((k0/k1)*S) 1 θ+
      (((n : ℝ)*(2*Real.pi*k0) : ℝ) : ℂ)*Complex.I=z+w := by dsimp only [z,w]; abel
  rw [he]
  rw [hw] at ht
  linarith only [hc,hsep,ht]

theorem filledReceivingCircle_all_translates_exterior {d k1 S b : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (hk1 : 0<k1) (hS : 0≤S)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (base1 : ℝ×ℝ)
    (hsep : b+(filledDoublingScale d t0.val/k1)*S≤filledDoublingScale d t0.val*
      dist (base1.1,(base1.2 : AddCircle (2*Real.pi))) (t0.val,(θ0 : AddCircle (2*Real.pi)))) :
    ∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
    b≤‖Complex.equivRealProdCLM.symm (filledDoublingScale d t0.val • (base1-(t0.val,θ0)))+
      holePolarPoint ((filledDoublingScale d t0.val/k1)*S) 1 θ+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖ :=
  physicalCentre_circle_all_translates_exterior (filledDoublingScale_pos hd0 hd t0.property).le hk1 hS
    (t0.val,θ0) base1 hsep

end Steklov.Realization.Analytic
