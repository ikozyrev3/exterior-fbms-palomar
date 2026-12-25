module

public import SteklovLean.Realization.Analytic.LogPoleClippedRadius

@[expose] public section

/-! Actual joint Cartesian Holder sources for all radial factors of the
logarithmic residual, continued only inside the later hole radius. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder

theorem filledRadialCutoffDerivative_norm_lipschitz (n : ℕ) (z w : ℂ) :
    |filledRadialCutoffDerivative n ‖z‖-filledRadialCutoffDerivative n ‖w‖| ≤
      filledRadialCutoffBound (n+1)*dist z w := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ (univ : Set ℝ)) =>
      (filledRadialCutoffDerivative_hasDerivAt n t).hasDerivWithinAt)
    (fun t _ => (show ‖filledRadialCutoffDerivative (n+1) t‖ ≤ filledRadialCutoffBound (n+1) by
      simpa only [Real.norm_eq_abs] using abs_filledRadialCutoffDerivative_le (n+1) t))
    convex_univ (mem_univ ‖w‖) (mem_univ ‖z‖)
  exact (show |filledRadialCutoffDerivative n ‖z‖-filledRadialCutoffDerivative n ‖w‖| ≤
    filledRadialCutoffBound (n+1)*|‖z‖-‖w‖| by simpa only [Real.norm_eq_abs] using h).trans
    (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using abs_norm_sub_norm_le z w) (filledRadialCutoffBound_nonneg _))

def logPoleJointCutoffSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (n : ℕ) : Source ℂ α :=
  boundedLipschitzHolderSource hα1
    ⟨fun z => filledRadialCutoffDerivative n ‖z‖,
      (filledRadialCutoffDerivative_continuous n).comp continuous_norm⟩
    (filledRadialCutoffBound n) (filledRadialCutoffBound (n+1))
    (fun z => abs_filledRadialCutoffDerivative_le n ‖z‖)
    (filledRadialCutoffBound_nonneg _) (filledRadialCutoffDerivative_norm_lipschitz n)

@[simp] theorem logPoleJointCutoffSource_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (n : ℕ) (z : ℂ) : values (logPoleJointCutoffSource hα1 n) z =
      filledRadialCutoffDerivative n ‖z‖ := rfl

def logPoleJointValueSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) : Source ℂ α :=
  sourceProduct (logPoleJointCutoffSource hα1 0) (logPoleClippedLogSource hα1 hR hR1)

def logPoleJointFirstSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) : Source ℂ α :=
  sourceProduct (logPoleJointCutoffSource hα1 1) (logPoleClippedLogSource hα1 hR hR1) +
    sourceProduct (logPoleJointCutoffSource hα1 0) (logPoleClippedInverseSource hα1 hR)

def logPoleJointFlatResidualSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) : Source ℂ α :=
  sourceProduct
    (logPoleJointCutoffSource hα1 2 +
      sourceProduct (logPoleJointCutoffSource hα1 1) (logPoleClippedInverseSource hα1 hR))
    (logPoleClippedLogSource hα1 hR hR1) +
    (2 : ℝ) • sourceProduct (logPoleJointCutoffSource hα1 1) (logPoleClippedInverseSource hα1 hR)

theorem logPoleJointRadialSources_reading {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) (z : ℂ) :
    values (logPoleJointValueSource hα1 hR hR1) z =
      filledRadialCutoffDerivative 0 ‖z‖ * Real.log (logPoleClippedRadius R z) ∧
    values (logPoleJointFirstSource hα1 hR hR1) z =
      filledRadialCutoffDerivative 1 ‖z‖ * Real.log (logPoleClippedRadius R z) +
        filledRadialCutoffDerivative 0 ‖z‖ / logPoleClippedRadius R z ∧
    values (logPoleJointFlatResidualSource hα1 hR hR1) z =
      (filledRadialCutoffDerivative 2 ‖z‖ +
        filledRadialCutoffDerivative 1 ‖z‖ / logPoleClippedRadius R z) *
          Real.log (logPoleClippedRadius R z) +
        2 * filledRadialCutoffDerivative 1 ‖z‖ / logPoleClippedRadius R z := by
  refine ⟨?_,?_,?_⟩
  · rfl
  · change filledRadialCutoffDerivative 1 ‖z‖ * Real.log (logPoleClippedRadius R z) +
      filledRadialCutoffDerivative 0 ‖z‖ * (1 / logPoleClippedRadius R z) = _
    ring
  · change (filledRadialCutoffDerivative 2 ‖z‖ +
      filledRadialCutoffDerivative 1 ‖z‖ * (1 / logPoleClippedRadius R z)) *
      Real.log (logPoleClippedRadius R z) +
      2 * (filledRadialCutoffDerivative 1 ‖z‖ * (1 / logPoleClippedRadius R z)) = _
    ring

theorem logPoleJointRadialSources_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) {z : ℂ} (hz : R ≤ ‖z‖) :
    values (logPoleJointValueSource hα1 hR hR1) z = logPoleRadialSeed ‖z‖ ∧
    values (logPoleJointFirstSource hα1 hR hR1) z = logPoleRadialFirst ‖z‖ ∧
    values (logPoleJointFlatResidualSource hα1 hR hR1) z = logPoleRadialFlatResidual ‖z‖ := by
  rcases logPoleJointRadialSources_reading hα1 hR hR1 z with ⟨h0,h1,h2⟩
  rw [h0,h1,h2]
  by_cases hout : 2 ≤ ‖z‖
  · have hc (n : ℕ) := filledRadialCutoffDerivative_zero_closed_exterior hout n
    have ho := logPoleRadialSeed_zero_outer hout
    simp only [hc,ho.1,ho.2.1,ho.2.2,zero_mul,mul_zero,zero_div,zero_add,and_self]
  · have he := logPoleClippedRadius_eq hz (le_of_lt (lt_of_not_ge hout))
    simp only [logPoleRadialSeed,logPoleRadialFirst,logPoleRadialFlatResidual,he,and_self]

theorem logPoleJointRadialSources_zero_outer {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    values (logPoleJointValueSource hα1 hR hR1) z = 0 ∧
    values (logPoleJointFirstSource hα1 hR hR1) z = 0 ∧
    values (logPoleJointFlatResidualSource hα1 hR hR1) z = 0 := by
  have h := logPoleJointRadialSources_values hα1 hR hR1 (hR1.trans ((by norm_num : (1:ℝ) ≤ 2).trans hz))
  have ho := logPoleRadialSeed_zero_outer hz
  exact ⟨h.1.trans ho.1,h.2.1.trans ho.2.1,h.2.2.trans ho.2.2⟩

end Steklov.Realization.Analytic
