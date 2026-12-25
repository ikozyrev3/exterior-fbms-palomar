module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.ImmersionCoordinates
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! A concrete global smooth radial auxiliary factor with the article plateaux. The article fixes one function `Ω`; this is the function used for the surfaces of
sections 5 and 6 (`articleAuxiliaryRadialOmegaProfile`), also in the transition `2 < r < 3`, where the article leaves the choice open. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Set SteklovLean.ImmersionCoordinates

def articleOmegaRadial (r : ℝ) : ℝ := SteklovLean.Realization.Finite.articleAuxiliaryRadialOmegaProfile r

theorem articleOmegaRadial_eq (r : ℝ) : articleOmegaRadial r=Real.exp ((Real.smoothTransition (r-2)-1)*Real.log r) := rfl

theorem articleOmegaRadial_collar {r : ℝ} (hr : 0<r) (hr2 : r≤2) :
    articleOmegaRadial r=1/r := by
  rw [articleOmegaRadial_eq,Real.smoothTransition.zero_of_nonpos (by linarith),zero_sub,neg_one_mul,
    Real.exp_neg,Real.exp_log hr,one_div]

theorem articleOmegaRadial_far {r : ℝ} (hr : 3≤r) : articleOmegaRadial r=1 := by
  rw [articleOmegaRadial_eq,Real.smoothTransition.one_of_one_le (by linarith),sub_self,zero_mul,Real.exp_zero]

theorem articleOmegaRadial_pos {r : ℝ} (_hr : 0<r) : 0<articleOmegaRadial r := Real.exp_pos _

theorem articleOmegaRadial_bounds {r : ℝ} (hr : 1≤r) : 1/r≤articleOmegaRadial r ∧ articleOmegaRadial r≤1 := by
  have hp : 0<r := by linarith
  have hl := Real.log_nonneg hr
  have h0 := Real.smoothTransition.nonneg (r-2)
  have h1 := Real.smoothTransition.le_one (r-2)
  have e : 1/r=Real.exp (-Real.log r) := by rw [Real.exp_neg,Real.exp_log hp,one_div]
  rw [articleOmegaRadial_eq,e]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith),Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hl)⟩

theorem articleOmegaRadial_uniform_bounds {r : ℝ} (hr : 1≤r) :
    1/3≤articleOmegaRadial r ∧ articleOmegaRadial r≤1 := by
  refine ⟨?_,(articleOmegaRadial_bounds hr).2⟩
  by_cases h3 : 3≤r
  · rw [articleOmegaRadial_far h3]; norm_num
  · have hi : 1/3≤1/r := (div_le_div_iff₀ (by norm_num : (0:ℝ)<3) (by linarith : 0<r)).mpr (by linarith)
    exact hi.trans (articleOmegaRadial_bounds hr).1

theorem contDiffAt_articleOmegaRadial {r : ℝ} (hr : r≠0) :
    ContDiffAt ℝ ∞ articleOmegaRadial r :=
  SteklovLean.Realization.Finite.articleAuxiliaryRadialOmegaProfile_contDiffAt hr

def articleOmega (x : Ambient3) : ℝ := articleOmegaRadial ‖x‖

theorem articleOmega_collar {x : Ambient3} (h0 : x≠0) (hx : ‖x‖≤2) : articleOmega x=1/‖x‖ :=
  articleOmegaRadial_collar (norm_pos_iff.mpr h0) hx

/-- The factor is the one of the surfaces. -/
theorem articleOmega_eq_auxiliary (x : Ambient3) : articleOmega x=SteklovLean.Realization.Finite.articleAuxiliaryRadialOmegaAmbient x := rfl

theorem articleOmega_far {x : Ambient3} (hx : 3≤‖x‖) : articleOmega x=1 :=
  articleOmegaRadial_far hx

theorem articleOmega_uniform_bounds {x : Ambient3} (hx : 1≤‖x‖) :
    1/3≤articleOmega x ∧ articleOmega x≤1 := articleOmegaRadial_uniform_bounds hx

theorem articleOmega_pos {x : Ambient3} (hx : x≠0) : 0<articleOmega x :=
  articleOmegaRadial_pos (norm_pos_iff.mpr hx)

theorem contDiffAt_articleOmega {x : Ambient3} (hx : x≠0) : ContDiffAt ℝ ∞ articleOmega x :=
  (contDiffAt_articleOmegaRadial (norm_ne_zero_iff.mpr hx)).comp x (contDiffAt_norm ℝ hx)


end Steklov.Realization.Analytic


