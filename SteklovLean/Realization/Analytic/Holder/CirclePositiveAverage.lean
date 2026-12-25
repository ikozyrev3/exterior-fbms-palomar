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
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! # Positive normalized convolution preserves the genuine circle Hölder norm
Translation uses the quotient-circle metric. Positivity and mass one, not a
pointwise kernel bound by one, control the average.
-/
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_e88754d1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_circle_positive_average_le (K F : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1)
    (M : ℝ) (hF : ∀ y, ‖F y‖ ≤ M) :
    ‖∫ y, K y * F y ∂AddCircle.haarAddCircle‖ ≤ M := by
  have hi := (K.continuous.mul F.continuous).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hj := (K.continuous.mul continuous_const).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace (fun y => K y * M))
  calc
    _ ≤ ∫ y, ‖K y * F y‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
    _ ≤ ∫ y, K y * M ∂AddCircle.haarAddCircle := integral_mono hi.norm hj (fun y => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK y)]
      exact mul_le_mul_of_nonneg_left (hF y) (hK y))
    _ = M := by rw [integral_mul_const, hmass, one_mul]

def circleKernelAverageValue (K : C(AddCircle (2 * Real.pi), ℝ)) {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (x : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ y, K y * values q (x - y) ∂AddCircle.haarAddCircle

theorem continuous_circleKernelAverageValue (K : C(AddCircle (2 * Real.pi), ℝ)) {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) : Continuous (circleKernelAverageValue K q) := by
  have hc : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) => K p.2 * values q (p.1 - p.2)) :=
    (K.continuous.comp continuous_snd).mul ((values q).continuous.comp (continuous_fst.sub continuous_snd))
  simpa only [circleKernelAverageValue, Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))) hc isCompact_univ

theorem integrable_circleKernelAverageValue (K : C(AddCircle (2 * Real.pi), ℝ)) {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (x : AddCircle (2 * Real.pi)) :
    Integrable (fun y => K y * values q (x - y)) AddCircle.haarAddCircle :=
  (K.continuous.mul ((values q).continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem abs_circleKernelAverageValue_le (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (x : AddCircle (2 * Real.pi)) :
    |circleKernelAverageValue K q x| ≤ ‖q‖ := by
  have h := norm_circle_positive_average_le K
    ⟨fun y => values q (x - y), (values q).continuous.comp (continuous_const.sub continuous_id)⟩ hK hmass ‖q‖
    (fun y => by simpa only [Real.norm_eq_abs] using! abs_values_le_norm q (x - y))
  exact h

theorem circleKernelAverageValue_holder (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (x x' : AddCircle (2 * Real.pi)) :
    |circleKernelAverageValue K q x - circleKernelAverageValue K q x'| ≤ ‖q‖ * dist x x' ^ (α : ℝ) := by
  have he : circleKernelAverageValue K q x - circleKernelAverageValue K q x' =
      ∫ y, K y * (values q (x - y) - values q (x' - y)) ∂AddCircle.haarAddCircle := by
    unfold circleKernelAverageValue
    rw [← integral_sub (integrable_circleKernelAverageValue K q x) (integrable_circleKernelAverageValue K q x')]
    congr 1
    funext y
    ring
  rw [he]
  apply norm_circle_positive_average_le K
    ⟨fun y => values q (x - y) - values q (x' - y),
      ((values q).continuous.comp (continuous_const.sub continuous_id)).sub
        ((values q).continuous.comp (continuous_const.sub continuous_id))⟩ hK hmass
  intro y
  simpa only [Real.norm_eq_abs, dist_sub_right] using! values_holder_bound q (x - y) (x' - y)

def circleKernelAverageSource (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) : Source (AddCircle (2 * Real.pi)) α :=
  ofBounded (BoundedContinuousFunction.mkOfCompact
    ⟨circleKernelAverageValue K q, continuous_circleKernelAverageValue K q⟩) ‖q‖
    (circleKernelAverageValue_holder K hK hmass q)

theorem norm_circleKernelAverageSource_le (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) : ‖circleKernelAverageSource K hK hmass q‖ ≤ ‖q‖ := by
  apply (norm_ofBounded_le _ (norm_nonneg q) _).trans
  apply max_le _ le_rfl
  exact (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr (abs_circleKernelAverageValue_le K hK hmass q)

theorem circleKernelAverageSource_add (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) {α : ℝ≥0}
    (q r : Source (AddCircle (2 * Real.pi)) α) :
    circleKernelAverageSource K hK hmass (q + r) =
      circleKernelAverageSource K hK hmass q + circleKernelAverageSource K hK hmass r := by
  apply source_ext
  intro x
  change (∫ y, K y * (values q (x - y) + values r (x - y)) ∂AddCircle.haarAddCircle) = _
  simp_rw [mul_add]
  exact integral_add (integrable_circleKernelAverageValue K q x) (integrable_circleKernelAverageValue K r x)

theorem circleKernelAverageSource_smul (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) {α : ℝ≥0}
    (c : ℝ) (q : Source (AddCircle (2 * Real.pi)) α) :
    circleKernelAverageSource K hK hmass (c • q) = c • circleKernelAverageSource K hK hmass q := by
  apply source_ext
  intro x
  change (∫ y, K y * (c * values q (x - y)) ∂AddCircle.haarAddCircle) =
    c * ∫ y, K y * values q (x - y) ∂AddCircle.haarAddCircle
  simp_rw [show ∀ y, K y * (c * values q (x - y)) = c * (K y * values q (x - y)) by intro y; ring]
  exact integral_const_mul _ _

def circleKernelAverageLinear (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) (α : ℝ≥0) :
    Source (AddCircle (2 * Real.pi)) α →ₗ[ℝ] Source (AddCircle (2 * Real.pi)) α where
  toFun := circleKernelAverageSource K hK hmass
  map_add' := circleKernelAverageSource_add K hK hmass
  map_smul' := circleKernelAverageSource_smul K hK hmass

def circleKernelAverageCLM (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) (α : ℝ≥0) :
    Source (AddCircle (2 * Real.pi)) α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  (circleKernelAverageLinear K hK hmass α).mkContinuous 1
    (fun q => by simpa only [one_mul] using! norm_circleKernelAverageSource_le K hK hmass q)

theorem norm_circleKernelAverageCLM_le (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) (α : ℝ≥0) :
    ‖circleKernelAverageCLM K hK hmass α‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  simpa only [one_mul] using! norm_circleKernelAverageSource_le K hK hmass q

end Steklov.Realization.Analytic.Holder
