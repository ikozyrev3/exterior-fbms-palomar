module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! # Bounded linear integration of a continuous function on a closed interval
Constant continuation is used only to express interval integrals on ℝ. The
functional has norm bound |y−x| and depends on no differentiation assumption.
-/

open scoped BoundedContinuousFunction
noncomputable section
namespace Steklov.Realization.Analytic.Holder

abbrev Interval (a b : ℝ) := Set.Icc a b

def intervalExtension {a b : ℝ} (hab : a ≤ b) (f : Interval a b →ᵇ ℝ) (t : ℝ) : ℝ :=
  f (Set.projIcc a b hab t)

theorem continuous_intervalExtension {a b : ℝ} (hab : a ≤ b) (f : Interval a b →ᵇ ℝ) :
    Continuous (intervalExtension hab f) := f.continuous.comp continuous_projIcc

@[simp] theorem intervalExtension_on_interval {a b : ℝ} (hab : a ≤ b)
    (f : Interval a b →ᵇ ℝ) (t : Interval a b) : intervalExtension hab f t = f t := by
  simp only [intervalExtension, Set.projIcc_of_mem hab t.property]

def intervalIntegralLinear {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    (Interval a b →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ t in x..y, intervalExtension hab f t
  map_add' f g := by
    exact intervalIntegral.integral_add
      ((continuous_intervalExtension hab f).intervalIntegrable x y)
      ((continuous_intervalExtension hab g).intervalIntegrable x y)
  map_smul' c f := by
    change (∫ t in x..y, c * intervalExtension hab f t) = c * (∫ t in x..y, intervalExtension hab f t)
    exact intervalIntegral.integral_const_mul _ _

theorem norm_intervalIntegralLinear_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ)
    (f : Interval a b →ᵇ ℝ) : ‖intervalIntegralLinear hab x y f‖ ≤ |y - x| * ‖f‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t (_ : t ∈ Set.uIoc x y) => f.norm_coe_le_norm (Set.projIcc a b hab t))
  change ‖∫ t in x..y, intervalExtension hab f t‖ ≤ _
  simpa only [intervalExtension, mul_comm] using h

/-- Integration as a continuous linear functional on the interval carrier. -/
def intervalIntegralCLM {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    (Interval a b →ᵇ ℝ) →L[ℝ] ℝ :=
  (intervalIntegralLinear hab x y).mkContinuous |y - x| (norm_intervalIntegralLinear_le hab x y)

end Steklov.Realization.Analytic.Holder
