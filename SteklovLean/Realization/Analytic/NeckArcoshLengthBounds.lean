module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Tactic

@[expose] public section

/-! Exact logarithmic comparison for the genuine catenoid cut length
arcosh(R/a), used to derive the source's length asymptotics. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem log_le_arcosh {x : ℝ} (hx : 1≤x) : Real.log x≤Real.arcosh x := by
  have hp : 0<x := lt_of_lt_of_le zero_lt_one hx
  unfold Real.arcosh
  exact Real.log_le_log hp (by linarith [Real.sqrt_nonneg (x^2-1)])

theorem arcosh_le_log_add_log_two {x : ℝ} (hx : 1≤x) :
    Real.arcosh x≤Real.log x+Real.log 2 := by
  have hp : 0<x := lt_of_lt_of_le zero_lt_one hx
  have hs : Real.sqrt (x^2-1)≤x := by
    apply (Real.sqrt_le_left hp.le).mpr
    linarith
  have hl : Real.arcosh x≤Real.log (2*x) := by
    unfold Real.arcosh
    exact Real.log_le_log (by positivity) (by linarith)
  exact hl.trans_eq (by rw [Real.log_mul (by norm_num) hp.ne']; ring)

theorem arcosh_exp_bounds {u : ℝ} (hu : 0≤u) :
    u≤Real.arcosh (Real.exp u) ∧ Real.arcosh (Real.exp u)≤u+Real.log 2 := by
  have hx : 1≤Real.exp u := Real.one_le_exp_iff.mpr hu
  simpa only [Real.log_exp] using
    And.intro (log_le_arcosh hx) (arcosh_le_log_add_log_two hx)

theorem catenoidLength_offset_bound {s b B : ℝ} (hb : |b|≤B) (hs : 2*B≤s) :
    |Real.arcosh (Real.exp (s/2+b))-s/2|≤B+Real.log 2 := by
  have hb0 : 0≤B := (abs_nonneg b).trans hb
  have hlo : -B≤b := (abs_le.mp hb).1
  have hhi : b≤B := (abs_le.mp hb).2
  have hu : 0≤s/2+b := by linarith
  have h := arcosh_exp_bounds hu
  have hl : 0≤Real.log 2 := (Real.log_pos (by norm_num)).le
  apply abs_le.mpr
  constructor <;> linarith

end Steklov.Realization.Analytic.Neck
