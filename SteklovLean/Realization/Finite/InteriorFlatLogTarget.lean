module

public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.LogarithmicFourierSeries

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The original target logarithm, with both original complex points and
its source-radius subtraction retained explicitly. -/
def interiorFlatLogTarget (x xp theta thetap : ℝ) : ℝ :=
  Real.log ‖Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) -
    Complex.exp ((xp : ℂ) + (thetap : ℂ) * Complex.I)‖ -
      Real.log ‖Complex.exp ((xp : ℂ) + (thetap : ℂ) * Complex.I)‖

/-- Exact exponential factorization of the off-diagonal target logarithm. -/
theorem log_norm_exp_sub_exp {z zp : ℂ} (hne : Complex.exp z ≠ Complex.exp zp) :
    Real.log ‖Complex.exp z - Complex.exp zp‖ - Real.log ‖Complex.exp zp‖ =
      Real.log ‖Complex.exp (z - zp) - 1‖ := by
  have he : Complex.exp z - Complex.exp zp = Complex.exp zp * (Complex.exp (z - zp) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, show zp + (z - zp) = z by ring]
  have hn : Complex.exp (z - zp) - 1 ≠ 0 := by
    intro hh
    apply hne
    have hzero : Complex.exp z - Complex.exp zp = 0 := by rw [he, hh, mul_zero]
    exact sub_eq_zero.mp hzero
  rw [he, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)) (norm_ne_zero_iff.mpr hn)]
  ring

/-- Exact reflection identity; its nonzero hypothesis is exactly the
original off-pole condition, not an assumed logarithmic equality. -/
theorem log_norm_exp_sub_one_reflection {z : ℂ} (hne : Complex.exp z ≠ 1) :
    Real.log ‖Complex.exp z - 1‖ = z.re + Real.log ‖1 - Complex.exp (-z)‖ := by
  have he : Complex.exp z - 1 = Complex.exp z * (1 - Complex.exp (-z)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hn : 1 - Complex.exp (-z) ≠ 0 := by
    intro hh
    apply hne
    have hzero : Complex.exp z - 1 = 0 := by rw [he, hh, mul_zero]
    exact sub_eq_zero.mp hzero
  rw [he, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)) (norm_ne_zero_iff.mpr hn),
    Complex.norm_exp, Real.log_exp]

/-- Original damped logarithm written using its literal complex exponential. -/
theorem dampedLogKernel_eq_complex_exp (h phi : ℝ) :
    dampedLogKernel h phi = Real.log ‖1 - Complex.exp ((-h : ℝ) + (phi : ℂ) * Complex.I)‖ := by
  unfold dampedLogKernel
  rw [Complex.exp_add, ← Complex.ofReal_exp]

/-- Conjugation proves that either angular sign gives the same actual
norm, including zero damping away from the pole. -/
theorem log_norm_phase_even (h phi : ℝ) :
    Real.log ‖1 - Complex.exp ((h : ℂ) - (phi : ℂ) * Complex.I)‖ =
      Real.log ‖1 - Complex.exp ((h : ℂ) + (phi : ℂ) * Complex.I)‖ := by
  have he : (h : ℂ) - (phi : ℂ) * Complex.I = star ((h : ℂ) + (phi : ℂ) * Complex.I) := by simp [sub_eq_add_neg]
  rw [he]
  have hs : (1 : ℂ) - Complex.exp (star ((h : ℂ) + (phi : ℂ) * Complex.I)) =
      star (1 - Complex.exp ((h : ℂ) + (phi : ℂ) * Complex.I)) := by
    simp only [star_sub, star_one]
    congr 1
    exact Complex.exp_conj _
  rw [hs, norm_star]

/-- The unfolded radial/angle expression agrees EXACTLY with the original
logarithmic target on BOTH radial branches, including equal heights. -/
theorem log_norm_exp_displacement_eq {h phi : ℝ}
    (hne : Complex.exp ((h : ℂ) + (phi : ℂ) * Complex.I) ≠ 1) :
    Real.log ‖Complex.exp ((h : ℂ) + (phi : ℂ) * Complex.I) - 1‖ =
      max h 0 + dampedLogKernel |h| phi := by
  by_cases hh : h ≤ 0
  · rw [max_eq_right hh, zero_add, abs_of_nonpos hh, dampedLogKernel_eq_complex_exp, neg_neg, norm_sub_rev]
  · have hh0 : 0 ≤ h := le_of_not_ge hh
    rw [max_eq_left hh0, abs_of_nonneg hh0, log_norm_exp_sub_one_reflection hne,
      dampedLogKernel_eq_complex_exp]
    have he : -((h : ℂ) + (phi : ℂ) * Complex.I) = ((-h : ℝ) : ℂ) - (phi : ℂ) * Complex.I := by push_cast; ring
    rw [he, log_norm_phase_even]
    simp


/-- Exact source target identity, including equal heights off the angular
diagonal. No assumption of unequal radial coordinates is introduced. -/
theorem interiorFlatLogTarget_eq (x xp theta thetap : ℝ)
    (hne : Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) ≠
      Complex.exp ((xp : ℂ) + (thetap : ℂ) * Complex.I)) :
    interiorFlatLogTarget x xp theta thetap =
      max (x - xp) 0 + dampedLogKernel |x - xp| (theta - thetap) := by
  have he : ((x - xp : ℝ) : ℂ) + ((theta - thetap : ℝ) : ℂ) * Complex.I =
      ((x : ℂ) + (theta : ℂ) * Complex.I) - ((xp : ℂ) + (thetap : ℂ) * Complex.I) := by
    push_cast
    ring
  have hn : Complex.exp (((x - xp : ℝ) : ℂ) + ((theta - thetap : ℝ) : ℂ) * Complex.I) ≠ 1 := by
    rw [he]
    intro hh
    apply hne
    calc
      _ = Complex.exp ((xp : ℂ) + (thetap : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (theta : ℂ) * Complex.I) - ((xp : ℂ) + (thetap : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      _ = _ := by rw [hh, mul_one]
  unfold interiorFlatLogTarget
  rw [log_norm_exp_sub_exp hne, ← he, log_norm_exp_displacement_eq hn]

/-- Simultaneous translation of both original radial coordinates cancels
from the original target, derived from the exact source formula. -/
theorem interiorFlatLogTarget_translate (a x xp theta thetap : ℝ)
    (hne0 : Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) ≠
      Complex.exp ((xp : ℂ) + (thetap : ℂ) * Complex.I)) :
    interiorFlatLogTarget (a + x) (a + xp) theta thetap = interiorFlatLogTarget x xp theta thetap := by
  have he (y angle : ℝ) : Complex.exp (((a + y : ℝ) : ℂ) + (angle : ℂ) * Complex.I) =
      Complex.exp (a : ℂ) * Complex.exp ((y : ℂ) + (angle : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hne : Complex.exp (((a + x : ℝ) : ℂ) + (theta : ℂ) * Complex.I) ≠
      Complex.exp (((a + xp : ℝ) : ℂ) + (thetap : ℂ) * Complex.I) := by
    intro hh
    rw [he, he] at hh
    exact hne0 (mul_left_cancel₀ (Complex.exp_ne_zero _) hh)
  rw [interiorFlatLogTarget_eq _ _ _ _ hne, interiorFlatLogTarget_eq _ _ _ _ hne0,
    show a + x - (a + xp) = x - xp by ring]


/-- Joint genuine C-infinity regularity of the ORIGINAL logarithmic
limit in ALL FOUR source/evaluation coordinates off its true diagonal.
In particular this includes equal radial coordinates at distinct angles. -/
theorem interiorFlatLogTarget_contDiffAt (z : (ℝ × ℝ) × (ℝ × ℝ))
    (hne : Complex.exp ((z.1.1 : ℂ) + (z.1.2 : ℂ) * Complex.I) ≠
      Complex.exp ((z.2.1 : ℂ) + (z.2.2 : ℂ) * Complex.I)) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
      interiorFlatLogTarget y.1.1 y.2.1 y.1.2 y.2.2) z := by
  have hC : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (y.1 : ℂ) + (y.2 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hF : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
      Complex.exp ((y.1.1 : ℂ) + (y.1.2 : ℂ) * Complex.I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (hC.comp contDiff_fst)
  have hSecond : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
      Complex.exp ((y.2.1 : ℂ) + (y.2.2 : ℂ) * Complex.I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (hC.comp contDiff_snd)
  have hD : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
      Complex.exp ((y.1.1 : ℂ) + (y.1.2 : ℂ) * Complex.I) -
        Complex.exp ((y.2.1 : ℂ) + (y.2.2 : ℂ) * Complex.I)) := hF.sub hSecond
  have hS : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
      Complex.exp ((y.2.1 : ℂ) + (y.2.2 : ℂ) * Complex.I)) := hSecond
  exact ((hD.contDiffAt.norm ℝ (sub_ne_zero.mpr hne)).log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).sub
      ((hS.contDiffAt.norm ℝ (Complex.exp_ne_zero _)).log
        (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)))


end SteklovLean.Realization.Finite


