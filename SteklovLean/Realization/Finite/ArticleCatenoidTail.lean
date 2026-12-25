module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The exact vertical height of the catenoid tail in the article's radial
chart. The condition `a < r` is imposed in the derivative lemmas below. -/
def articleCatenoidTail (a r : ℝ) : ℝ := a * Real.arcosh (r / a)

/-- The logarithmic approximation to the exact catenoidal tail used in the
sharp-tail remark of the article. -/
def articleCatenoidLogTail (a r : ℝ) : ℝ := a * Real.log (2 / a * r)


/-- Exact height error of replacing the actual `arcosh` tail by its logarithmic
asymptote. The square-root form exposes the cubic-waist radial scale. -/
theorem articleCatenoidTail_logDifference_exact {a r : ℝ}
    (ha : 0 < a) (har : a ≤ r) :
    articleCatenoidLogTail a r - articleCatenoidTail a r =
      a * Real.log (2 / (1 + Real.sqrt (1 - (a / r) ^ 2))) := by
  have hr : 0 < r := lt_of_lt_of_le ha har
  have haratio : 1 ≤ r / a := by
    apply (le_div_iff₀ ha).2
    simpa using har
  have hratioPos : 0 < r / a := div_pos hr ha
  have hratioSq : 0 ≤ 1 - (a / r) ^ 2 := by
    have hlt : a / r ≤ 1 := by simpa using (div_le_one hr).2 har
    have hq : 0 ≤ a / r := by positivity
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hlt)]
  have hradicand : (r / a) ^ 2 - 1 =
      (r / a) ^ 2 * (1 - (a / r) ^ 2) := by
    field_simp [ha.ne', hr.ne']
  have hroot : Real.sqrt ((r / a) ^ 2 - 1) =
      (r / a) * Real.sqrt (1 - (a / r) ^ 2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hratioPos.le
      (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [haratio])),
      mul_pow, Real.sq_sqrt hratioSq]
    rw [hradicand]
  have harg : 2 / a * r = (r / a) * 2 := by field_simp [ha.ne']
  have hden : r / a + Real.sqrt ((r / a) ^ 2 - 1) =
      (r / a) * (1 + Real.sqrt (1 - (a / r) ^ 2)) := by
    rw [hroot]
    ring
  have hargPos : 0 < 2 / a * r := by positivity
  have hdenPos : 0 < r / a + Real.sqrt ((r / a) ^ 2 - 1) := by positivity
  rw [articleCatenoidLogTail, articleCatenoidTail, Real.arcosh]
  calc
    a * Real.log (2 / a * r) - a * Real.log
        (r / a + Real.sqrt ((r / a) ^ 2 - 1)) =
      a * (Real.log (2 / a * r) - Real.log
        (r / a + Real.sqrt ((r / a) ^ 2 - 1))) := by ring
    _ = a * Real.log ((2 / a * r) /
        (r / a + Real.sqrt ((r / a) ^ 2 - 1)) ) := by
      rw [Real.log_div hargPos.ne' hdenPos.ne']
    _ = a * Real.log (2 / (1 + Real.sqrt (1 - (a / r) ^ 2))) := by
      rw [hden]
      rw [harg]
      field_simp [hratioPos.ne']


end SteklovLean.Realization.Finite


