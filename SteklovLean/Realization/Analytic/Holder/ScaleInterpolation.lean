module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound

@[expose] public section

/-! A tunable distance split for lower-order Holder interpolation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

theorem bounded_lipschitz_holder_at_scale {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : X → ℝ) {M L r : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 < r)
    (hv : ∀ x, |F x| ≤ M) (hlip : ∀ x y, |F x-F y| ≤ L*dist x y) (x y : X) :
    |F x-F y| ≤ (2*M/r^(α : ℝ)+L*r^(1-(α : ℝ)))*dist x y^(α : ℝ) := by
  by_cases he : x=y
  · subst y
    simp only [sub_self,abs_zero]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr he
  have hrp : 0 < r^(α : ℝ) := Real.rpow_pos_of_pos hr _
  by_cases hnear : dist x y ≤ r
  · have hp : dist x y^(1-(α : ℝ)) ≤ r^(1-(α : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg hnear (sub_nonneg.mpr hα1)
    have hid : dist x y = dist x y^(α : ℝ)*dist x y^(1-(α : ℝ)) := by
      rw [← Real.rpow_add hd, add_sub_cancel, Real.rpow_one]
    calc
      |F x-F y| ≤ L*dist x y := hlip x y
      _ = L*(dist x y^(α : ℝ)*dist x y^(1-(α : ℝ))) := by rw [← hid]
      _ ≤ L*(dist x y^(α : ℝ)*r^(1-(α : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) hL
      _ ≤ (2*M/r^(α : ℝ)+L*r^(1-(α : ℝ)))*dist x y^(α : ℝ) := by
        nlinarith only [show 0 ≤ (2*M/r^(α : ℝ))*dist x y^(α : ℝ) by positivity]
  · have hp : r^(α : ℝ) ≤ dist x y^(α : ℝ) :=
      Real.rpow_le_rpow hr.le (le_of_lt (lt_of_not_ge hnear)) α.property
    calc
      |F x-F y| ≤ 2*M := (abs_sub _ _).trans (by linarith [hv x,hv y])
      _ = (2*M/r^(α : ℝ))*r^(α : ℝ) := by field_simp
      _ ≤ (2*M/r^(α : ℝ))*dist x y^(α : ℝ) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ (2*M/r^(α : ℝ)+L*r^(1-(α : ℝ)))*dist x y^(α : ℝ) := by
        nlinarith only [show 0 ≤ (L*r^(1-(α : ℝ)))*dist x y^(α : ℝ) by positivity]

/-! A scale split for changing Holder exponents while retaining the same
pointwise source function. -/


theorem norm_source_le_of_lipschitz_scale_bounds {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : Source X α) {M L r : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 < r)
    (hv : ∀ x, |values F x| ≤ M)
    (hlip : ∀ x y, |values F x-values F y| ≤ L*dist x y) :
    ‖F‖ ≤ max M (2*M/r^(α : ℝ)+L*r^(1-(α : ℝ))) :=
  norm_source_le_of_value_holder_bounds F hM (by positivity) hv
    (bounded_lipschitz_holder_at_scale hα1 _ hM hL hr hv hlip)

theorem exists_pos_scale_rpow_lt {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r^p < ε := by
  have ht := (Filter.tendsto_id : Filter.Tendsto (fun x : ℝ => x) (nhds 0) (nhds 0)).rpow_const_nhds_zero hp
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (Iio_mem_nhds hε))
  refine ⟨δ/2, by positivity, hd ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < δ/2)]
  linarith

end Steklov.Realization.Analytic.Holder
