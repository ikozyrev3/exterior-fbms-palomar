module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDifferenceDecomposition

@[expose] public section

/-! The actual shifted-interval defect difference has the original Holder exponent. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_e0952faf_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_integral_globalPoissonRadialDefect_shift_sub_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) {h b : ℝ} (hh : 0 < h) (hb : h ≤ b)
    (hb1 : b+h ≤ 1) (hr : (1 : ℝ)/2 ≤ Real.exp (-(b+h))) (θ : AddCircle (2*Real.pi)) :
    |(∫ d in h..b, globalPoissonRadialDefect q (s+h) d θ)-
        (∫ d in (h+h)..(b+h), globalPoissonRadialDefect q s d θ)| ≤
      (24/(1-(α : ℝ))+2)*‖q‖*h^(α : ℝ) := by
  have hh2 : 0 < h+h := by linarith
  have hb2 : h+h ≤ b+h := by linarith
  have hp := abs_integral_globalSourceIncrement_radial_le q s (s+h) hh2 hb2 θ
  rw [integral_exp_circlePoissonRadialValue hh2 hb2] at hp
  simp only [show s+h-s = h by ring,abs_of_pos hh] at hp
  have hs : |∫ d in h..b, globalPoissonRadialKernelShift q (s+h) h d θ| ≤
      24*‖q‖*h^(α : ℝ)/(1-(α : ℝ)) :=
    (intervalIntegral.abs_integral_le_integral_abs hb).trans
      (integral_abs_globalPoissonRadialKernelShift_le hα1 q (s+h) hh hb hb1 hr θ)
  rw [integral_globalPoissonRadialDefect_shift_decomposition q s hh hb θ]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  exact (add_le_add hs hp).trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
